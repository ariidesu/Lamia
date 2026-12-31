--!strict
--!native

local Vm = require("./Vm")
local Constants = require("./Constants")

local tonumber = tonumber
local bit32_band = bit32.band
local bit32_extract = bit32.extract
local bit32_rshift = bit32.rshift
local math_abs = math.abs
local math_huge = math.huge
local math_max = math.max
local math_min = math.min
local string_byte = string.byte
local string_char = string.char
local string_find = string.find
local string_format = string.format
local string_gmatch = string.gmatch
local string_gsub = string.gsub
local string_match = string.match
local string_rep = string.rep
local string_sub = string.sub
local table_clear = table.clear
local table_concat = table.concat
local table_insert = table.insert
local table_remove = table.remove
local table_sort = table.sort
local table_unpack = table.unpack

local OP_NAME = Constants.OP_NAME

export type ProtoMeta = {
	isNative: boolean?,
	paramTypeStrs: { string? }?,
	returnTypeStr: string?,
	localTypeStrs: { [number]: string }?,
}

export type EmitMeta = {
	nativeModule: boolean?,
	protos: { [number]: ProtoMeta }?,
}

local Emit = {}

local MAX_LOCAL_REGISTERS = 180

local function literal(value: Vm.Constant): string
	local kind = type(value)
	if value == nil then
		return "nil"
	elseif kind == "boolean" then
		return if value then "true" else "false"
	elseif kind == "number" then
		local num = value :: number
		if num ~= num then return "(0/0)" end
		if num == math_huge then return "(1/0)" end
		if num == -math_huge then return "(-1/0)" end
		if num == 0 and 1 / num < 0 then return "(-0)" end
		local text = if num % 1 == 0 and math_abs(num) < 2 ^ 53
			then string_format("%d", num)
			else string_format("%.17g", num)
		return if num < 0 then `({text})` else text
	elseif kind == "string" then
		local quoted = string_gsub(string_format("%q", value :: string), "\\\n", "\\n")
		return (string_gsub(quoted, "\1", "\\001"))
	end
	error(`Lamia emit: unsupported constant of type {kind}`)
end

local BRANCH_OPS: { [string]: string } = {
	jumpifnoteq = "==", jumpifnotne = "~=", jumpifnotlt = "<", jumpifnotle = "<=", jumpifnotgt = ">", jumpifnotge = ">=",
	jumpnumifnoteq = "==", jumpnumifnotne = "~=", jumpnumifnotlt = "<", jumpnumifnotle = "<=",
	jumpnumifnotgt = ">", jumpnumifnotge = ">=",
}
local BRANCH_K_OPS: { [string]: string } = {
	jumpifnoteqk = "==", jumpifnotnek = "~=", jumpifnotltk = "<", jumpifnotlek = "<=", jumpifnotgtk = ">", jumpifnotgek = ">=",
	jumpnumifnoteqk = "==", jumpnumifnotnek = "~=", jumpnumifnotltk = "<", jumpnumifnotlek = "<=",
	jumpnumifnotgtk = ">", jumpnumifnotgek = ">=",
}
local BINARY: { [string]: string } = {
	add = "+", sub = "-", mul = "*", div = "/", idiv = "//", mod = "%", pow = "^",
	addnum = "+", subnum = "-", mulnum = "*", divnum = "/", idivnum = "//", modnum = "%", pownum = "^",
	eq = "==", ne = "~=", lt = "<", le = "<=", gt = ">", ge = ">=",
	eqnum = "==", nenum = "~=", ltnum = "<", lenum = "<=", gtnum = ">", genum = ">=",
}
local BINARY_K: { [string]: string } = {
	addk = "+", subk = "-", mulk = "*", divk = "/", idivk = "//", modk = "%", powk = "^",
	addnumk = "+", subnumk = "-", mulnumk = "*", divnumk = "/", idivnumk = "//", modnumk = "%", pownumk = "^",
}
local JUMPS: { [string]: boolean } = {
	jump = true, jumpif = true, jumpifnot = true,
	forprep = true, forloop = true, forprep1 = true, forloop1 = true,
	forgprep = true, forgloop = true, forgloop1 = true, forgloop2 = true,
	gettable_jlt = true, gettable_jeqk = true, addk_jump = true,
}
for name in BRANCH_OPS do JUMPS[name] = true end
for name in BRANCH_K_OPS do JUMPS[name] = true end
local TERMINATORS: { [string]: boolean } = { ["return"] = true, tailcall = true, tailself = true }

local KEYWORDS: { [string]: boolean } = {}
for _, word in {
	"and", "break", "do", "else", "elseif", "end", "false", "for", "function", "if", "in",
	"local", "nil", "not", "or", "repeat", "return", "then", "true", "until", "while", "continue",
} do KEYWORDS[word] = true end
local INTERNAL_NAMES: { [string]: boolean } = { MT = true, S = true, O = true, T = true, I = true, L = true }

local function isIdentifier(name: Vm.Constant): boolean
	return type(name) == "string" and string_match(name, "^[%a_][%w_]*$") ~= nil and not KEYWORDS[name]
end
local function isInternal(name: string): boolean
	return INTERNAL_NAMES[name] == true or string_match(name, "^[RCA]%d+_%d+$") ~= nil
		or string_match(name, "^RS%d+$") ~= nil or string_match(name, "^[BFKV]%d+$") ~= nil
		or string_sub(name, 1, 2) == "L_"
end
local GLOBAL_MARK = "\1"
local globalNames: { [string]: boolean } = {}
local collided = false
local function globalExpr(name: Vm.Constant): string
	if not isIdentifier(name) then
		error(`Lamia emit: global name {literal(name)} is not an identifier`)
	end
	local ident = name :: string
	globalNames[ident] = true
	if isInternal(ident) then
		collided = true
		return GLOBAL_MARK .. ident
	end
	return ident
end

local function renameInternals(code: string): string
	local prefix = "_"
	local function used(candidate: string): boolean
		for name in globalNames do
			if string_sub(name, 1, #candidate) == candidate then return true end
		end
		return false
	end
	while used(prefix) do prefix ..= "_" end
	local out = {}
	local i, n = 1, #code
	while i <= n do
		local ch = string_sub(code, i, i)
		if ch == '"' or ch == "`" then
			local j = i + 1
			while j <= n do
				local c = string_sub(code, j, j)
				if c == "\\" then j += 2 elseif c == ch then break else j += 1 end
			end
			out[#out + 1] = string_sub(code, i, j)
			i = j + 1
		elseif ch == GLOBAL_MARK then
			local first, last = string_find(code, "^[%a_][%w_]*", i + 1)
			out[#out + 1] = string_sub(code, first :: number, last :: number)
			i = (last :: number) + 1
		elseif string_match(ch, "[%a_]") then
			local first, last = string_find(code, "^[%a_][%w_]*", i)
			local word = string_sub(code, first :: number, last :: number)
			local before = if i > 1 then string_sub(code, i - 1, i - 1) else ""
			out[#out + 1] = if isInternal(word) and before ~= "." and before ~= ":" then prefix .. word else word
			i = (last :: number) + 1
		else
			out[#out + 1] = ch
			i += 1
		end
	end
	return table_concat(out)
end
local function tableLiteral(value: { [string]: Vm.ScalarConstant }): string
	local fields: { string } = {}
	for key, field in value do
		fields[#fields + 1] = if isIdentifier(key) then `{key} = {literal(field)}` else `[{literal(key)}] = {literal(field)}`
	end
	table_sort(fields)
	return if #fields == 0 then "{}" else `\{ {table.concat(fields, ", ")} \}`
end
local function fieldExpr(object: string, key: Vm.Constant): string
	return if isIdentifier(key) then `{object}.{key :: string}` else `{object}[{literal(key)}]`
end

local PURE_READS: { [string]: string } = {
	move = "b", loadk = "", loadn = "", loadnil = "", loadbool = "", getupval = "", newtable = "", duptable = "", closure = "",
	["not"] = "b", addnum = "bc", subnum = "bc", mulnum = "bc", divnum = "bc", idivnum = "bc", modnum = "bc", pownum = "bc",
	addnumk = "b", subnumk = "b", mulnumk = "b", divnumk = "b", idivnumk = "b", modnumk = "b", pownumk = "b",
	eqnum = "bc", nenum = "bc", ltnum = "bc", lenum = "bc", gtnum = "bc", genum = "bc",
}
local FOLDABLE_CALL: { [string]: boolean } = {
	call = true, callinternal = true, callnative0 = true, callnative1 = true, callnative2 = true, callnative3 = true,
	tailcall = true,
}

local PURE_INLINE_OPS: { [string]: boolean } = {
	move = true, loadn = true, loadk = true, loadbool = true, loadnil = true, ["not"] = true, getupval = true,
	addnum = true, subnum = true, mulnum = true, divnum = true, idivnum = true, modnum = true, pownum = true,
	addnumk = true, subnumk = true, mulnumk = true, divnumk = true, idivnumk = true, modnumk = true, pownumk = true,
	eqnum = true, nenum = true, ltnum = true, lenum = true, gtnum = true, genum = true,
}
local ADJACENT_INLINE_OPS: { [string]: boolean } = {
	add = true, sub = true, mul = true, div = true, idiv = true, mod = true, pow = true,
	addk = true, subk = true, mulk = true, divk = true, idivk = true, modk = true, powk = true,
	subrk = true, divrk = true, neg = true, len = true,
	eq = true, ne = true, lt = true, le = true, gt = true, ge = true,
	gettable = true, gettablek = true, gettablen = true,
}
local INLINE_USE_OPS: { [string]: boolean } = {
	move = true, setglobal = true, setupval = true,
	gettable = true, settable = true, gettablek = true, settablek = true, gettablen = true, settablen = true,
	neg = true, ["not"] = true, len = true,
	add = true, sub = true, mul = true, div = true, idiv = true, mod = true, pow = true,
	addk = true, subk = true, mulk = true, divk = true, idivk = true, modk = true, powk = true,
	addnum = true, subnum = true, mulnum = true, divnum = true, idivnum = true, modnum = true, pownum = true,
	addnumk = true, subnumk = true, mulnumk = true, divnumk = true, idivnumk = true, modnumk = true, pownumk = true,
	subrk = true, divrk = true,
	eq = true, ne = true, lt = true, le = true, gt = true, ge = true,
	eqnum = true, nenum = true, ltnum = true, lenum = true, gtnum = true, genum = true,
	jumpif = true, jumpifnot = true,
	call = true, callinternal = true, callself = true, callnative0 = true, callnative1 = true, callnative2 = true, callnative3 = true,
	tailcall = true, tailself = true, ["return"] = true, setlist = true, forprep1 = true, forprep = true,
}
for name in BRANCH_OPS do INLINE_USE_OPS[name] = true end
for name in BRANCH_K_OPS do INLINE_USE_OPS[name] = true end
local A_READ_OPS: { [string]: boolean } = {
	setglobal = true, setglobalx = true, setupval = true, settable = true,
	settablek = true, settablekx = true, settablen = true,
	jumpif = true, jumpifnot = true, muladdnumk = true,
	gettable_settable = true, add_settablek = true, gettable_jlt = true, gettable_jeqk = true,
	add_gettable2 = true, mulsub_settable = true, mul_settable = true, sub_settable = true,
	fastcall_void2 = true, fastcall_void3 = true,
	for_sum_table = true, for_fill_const = true, for_fill_reg = true, for_copy_table = true,
	for_vec_dot = true, for_mulsub_settable = true, for_mul_settable = true,
	for_sub_settable = true, for_matmul_dot = true,
}
local NON_WRITING: { [string]: boolean } = {
	nop = true, setglobal = true, setglobalx = true, setupval = true, settable = true,
	settablek = true, settablekx = true, settablen = true, setlist = true,
	jump = true, jumpif = true, jumpifnot = true, ["return"] = true, tailcall = true, tailself = true, closeupvals = true,
	gettable_settable = true, add_settablek = true, gettable_jlt = true, gettable_jeqk = true,
	mulsub_settable = true, mul_settable = true, sub_settable = true,
	fastcall_void2 = true, fastcall_void3 = true,
	for_fill_const = true, for_fill_reg = true, for_copy_table = true,
	for_mulsub_settable = true, for_mul_settable = true, for_sub_settable = true,
}
for name in BRANCH_OPS do NON_WRITING[name] = true end
for name in BRANCH_K_OPS do NON_WRITING[name] = true end
local A_UNUSED: { [string]: boolean } = { nop = true, jump = true }
for name in BRANCH_OPS do A_UNUSED[name] = true end
for name in BRANCH_K_OPS do A_UNUSED[name] = true end
local B_REGISTER: { [string]: boolean } = {}
local C_REGISTER: { [string]: boolean } = {}
local AUX_REGISTER: { [string]: boolean } = {}
for _, name in {
	"move", "getglobalreuse", "gettable", "settable", "gettablek", "gettablekx", "settablek", "settablekx",
	"gettablen", "settablen", "setlist", "self", "selfx", "neg", "not", "len", "concat",
	"add", "sub", "mul", "div", "idiv", "mod", "pow",
	"addk", "subk", "mulk", "divk", "idivk", "modk", "powk",
	"addnum", "subnum", "mulnum", "divnum", "idivnum", "modnum", "pownum",
	"addnumk", "subnumk", "mulnumk", "divnumk", "idivnumk", "modnumk", "pownumk",
	"muladdnumk", "eq", "ne", "lt", "le", "gt", "ge",
	"eqnum", "nenum", "ltnum", "lenum", "gtnum", "genum",
	"jumpifnoteq", "jumpifnotne", "jumpifnotlt", "jumpifnotle", "jumpifnotgt", "jumpifnotge",
	"jumpnumifnoteq", "jumpnumifnotne", "jumpnumifnotlt", "jumpnumifnotle", "jumpnumifnotgt", "jumpnumifnotge",
	"jumpifnoteqk", "jumpifnotnek", "jumpifnotltk", "jumpifnotlek", "jumpifnotgtk", "jumpifnotgek",
	"jumpnumifnoteqk", "jumpnumifnotnek", "jumpnumifnotltk", "jumpnumifnotlek", "jumpnumifnotgtk", "jumpnumifnotgek",
	"muladd", "mulsub", "gettable2", "gettablek2", "gettablen2",
	"addk_gettable", "gettable_settable",
	"add_gettable", "mul_gettable",
	"add_gettablek", "sub_gettablek", "mul_gettablek", "gettablek_mul",
	"move2", "add_settablek", "gettable_jlt", "gettable_jeqk",
	"add_gettable2", "mul_gettablek2", "sub_gettablek2", "add_gettablek2",
	"mulsub_settable", "move3", "subk_move", "subk_callself1",
	"muladdk", "mulk_addk", "add3", "mul3", "addk_jump",
	"mul_settable", "sub_settable", "gettablek_pair",
	"fastcall1", "fastcall2", "fastcall2k", "fastcall3", "fastcall_void2",
	"for_sum_table", "for_fill_const", "for_fill_reg", "for_copy_table",
	"for_vec_dot", "for_mulsub_settable", "for_mul_settable", "for_sub_settable", "for_matmul_dot",
} do B_REGISTER[name] = true end
for _, name in {
	"gettable", "settable", "concat",
	"add", "sub", "mul", "div", "idiv", "mod", "pow",
	"addnum", "subnum", "mulnum", "divnum", "idivnum", "modnum", "pownum",
	"subrk", "divrk", "eq", "ne", "lt", "le", "gt", "ge",
	"eqnum", "nenum", "ltnum", "lenum", "gtnum", "genum",
	"jumpifnoteq", "jumpifnotne", "jumpifnotlt", "jumpifnotle", "jumpifnotgt", "jumpifnotge",
	"jumpnumifnoteq", "jumpnumifnotne", "jumpnumifnotlt", "jumpnumifnotle", "jumpnumifnotgt", "jumpnumifnotge",
	"muladd", "mulsub", "muladdk", "gettable2", "addk_gettable", "gettable_settable",
	"add_gettable", "mul_gettable",
	"add_gettablek", "sub_gettablek", "mul_gettablek", "gettablek_mul",
	"getimport_call1", "add_settablek", "gettable_jlt",
	"add_gettable2", "mul_gettablek2", "sub_gettablek2", "add_gettablek2",
	"mulsub_settable", "getupval_move2", "getupval_move_load", "move3", "subk_move",
	"add3", "mul3", "mul_settable", "sub_settable",
	"fastcall2",
	"for_sum_table", "for_fill_reg", "for_copy_table",
	"for_vec_dot", "for_mulsub_settable", "for_mul_settable", "for_sub_settable",
} do C_REGISTER[name] = true end
for _, name in {
	"muladd", "mulsub", "gettable2", "gettable_settable",
	"getupval_move", "getupval_move2", "add_gettable", "mul_gettable", "add_gettable2",
	"mulsub_settable", "move2", "move3", "add3", "mul3",
	"mul_settable", "sub_settable",
	"for_vec_dot", "for_mulsub_settable",
} do AUX_REGISTER[name] = true end
local RANGE_FROM_A: { [string]: boolean } = {
	call = true, callinternal = true, callself = true, callnative0 = true, callnative1 = true, callnative2 = true,
	callnative3 = true, tailcall = true, tailself = true, ["return"] = true, newvararg = true, self = true,
	forprep = true, forloop = true, forprep1 = true, forloop1 = true, forgprep = true, forgloop = true,
	forgloop1 = true, forgloop2 = true, closeupvals = true,
}

local PRELUDE_PARTS: { { string } } = {
	{ "L_tonumber", "local L_tonumber = tonumber" },
	{ "L_error", "local L_error = error" },
	{ "L_unpack", "local L_unpack = table.unpack" },
	{ "L_pack", "local L_pack = table.pack" },
	{ "L_create", "local L_create = table.create" },
}
local FORGPREP_HELPER = [[
local function L_forgprep(iterand, state, control)
	if type(iterand) ~= "function" then
		local mt = getmetatable(iterand)
		if mt and mt.__iter then
			return mt.__iter(iterand)
		elseif mt and mt.__call then
			return iterand, state, control
		elseif type(iterand) == "table" then
			return next, iterand, nil
		else
			error(`attempt to iterate over a {type(iterand)} value`, 0)
		end
	end
	return iterand, state, control
end]]

local nameCounter = 0
local function fresh(prefix: string): string
	nameCounter += 1
	return prefix .. nameCounter
end

local function computeMutatedUpvals(module: Vm.Module): { [number]: { [number]: boolean } }
	local mut: { [number]: { [number]: boolean } } = {}
	for p, proto in module.protos do
		local m: { [number]: boolean } = {}
		local ops, insB = proto.ops, proto.insB
		for pc = 1, proto.count do
			if OP_NAME[ops[pc]] == "setupval" then
				m[insB[pc]] = true
			end
		end
		mut[p] = m
	end
	local changed = true
	while changed do
		changed = false
		for p, proto in module.protos do
			local m = mut[p]
			local ops, insC = proto.ops, proto.insC
			for pc = 1, proto.count do
				if OP_NAME[ops[pc]] == "closure" then
					local cm = mut[insC[pc]]
					local child = module.protos[insC[pc]]
					for i, desc in child.upvals do
						if desc.kind ~= 0 and cm[i] and not m[desc.index + 1] then
							m[desc.index + 1] = true
							changed = true
						end
					end
				end
			end
		end
	end
	return mut
end

local BUILTIN_RET: { [string]: { [string]: string } } = {
	math = {
		abs = "number", acos = "number", asin = "number", atan = "number", atan2 = "number",
		ceil = "number", clamp = "number", cos = "number", cosh = "number", deg = "number",
		exp = "number", floor = "number", fmod = "number", frexp = "number", ldexp = "number",
		lerp = "number", log = "number", log10 = "number", max = "number", min = "number",
		modf = "number", noise = "number", pow = "number", rad = "number", random = "number",
		round = "number", sign = "number", sin = "number", sinh = "number", sqrt = "number",
		tan = "number", tanh = "number", isnan = "boolean", isinf = "boolean", isfinite = "boolean",
	},
	bit32 = {
		arshift = "number", band = "number", bnot = "number", bor = "number", bxor = "number",
		byteswap = "number", countlz = "number", countrz = "number", extract = "number",
		lrotate = "number", lshift = "number", replace = "number", rrotate = "number", rshift = "number",
		btest = "boolean",
	},
	buffer = {
		readi8 = "number", readu8 = "number", readi16 = "number", readu16 = "number",
		readi32 = "number", readu32 = "number", readf32 = "number", readf64 = "number", len = "number",
		create = "buffer", fromstring = "buffer", tostring = "string", readstring = "string",
	},
	vector = {
		magnitude = "number", dot = "number", angle = "number",
		create = "vector", normalize = "vector", cross = "vector", floor = "vector", ceil = "vector",
		abs = "vector", sign = "vector", clamp = "vector", min = "vector", max = "vector", lerp = "vector",
	},
	string = {
		byte = "number", len = "number",
		char = "string", sub = "string", lower = "string", upper = "string", rep = "string", reverse = "string", format = "string",
	},
}
local EMITTABLE_PRIM: { [string]: boolean } = {
	number = true, string = true, boolean = true, vector = true, buffer = true,
}
local NUM_ONLY_OPS: { [string]: boolean } = {
	addnum = true, subnum = true, mulnum = true, divnum = true, idivnum = true, modnum = true, pownum = true,
	addnumk = true, subnumk = true, mulnumk = true, divnumk = true, idivnumk = true, modnumk = true, pownumk = true,
	muladdnumk = true,
}
local BOOL_ONLY_OPS: { [string]: boolean } = {
	eq = true, ne = true, lt = true, le = true, gt = true, ge = true,
	eqnum = true, nenum = true, ltnum = true, lenum = true, gtnum = true, genum = true,
	["not"] = true,
}
local ARITH_NUM_IF_NUM: { [string]: boolean } = {
	add = true, sub = true, mul = true, div = true, idiv = true, mod = true, pow = true,
	addk = true, subk = true, mulk = true, divk = true, idivk = true, modk = true, powk = true,
	subrk = true, divrk = true, neg = true, muladd = true, mulsub = true, muladdk = true,
	mulk_addk = true, add3 = true, mul3 = true, addk_jump = true,
}

local function lookupBuiltinRet(lib: Vm.Constant, member: Vm.Constant): string?
	if type(lib) ~= "string" or type(member) ~= "string" then return nil end
	local t = BUILTIN_RET[lib]
	return if t ~= nil then t[member] else nil
end

local function typeCompatible(declared: string, kind: string): boolean
	if declared == kind then return true end
	if string_sub(declared, 1, 1) == "{" then return kind == "table" end
	if string_sub(declared, -1) == "?" then
		return kind == "nil" or typeCompatible(string_sub(declared, 1, -2), kind)
	end
	return false
end

local function emitFunction(module: Vm.Module, protoIndex: number, upvalExpr: { string }, upvalImm: { boolean }, upvalType: { string? }, upvalRet: { string? }, mutatedUpvals: { [number]: { [number]: boolean } }, selfName: string, out: { string }, emitMeta: EmitMeta?)
	local proto = module.protos[protoIndex]
	local constants = module.constants
	local ops, insA, insB, insC, insAux, insJump =
		proto.ops, proto.insA, proto.insB, proto.insC, proto.insAux, proto.insJump
	local count = proto.count
	local maxstack = proto.maxstack
	local tableMode = maxstack > MAX_LOCAL_REGISTERS

	local captured: { [number]: boolean } = {}
	local capturedList: { number } = {}
	local firstCapturePc: { [number]: number } = {}
	local upvalMutated: { [number]: boolean } = {}
	for pc = 1, count do
		if OP_NAME[ops[pc]] == "closure" then
			local c = insC[pc]
			local child = module.protos[c]
			local cm = mutatedUpvals[c]
			for i, desc in child.upvals do
				if desc.kind == 0 then
					if not captured[desc.index] then
						captured[desc.index] = true
						firstCapturePc[desc.index] = pc
						table_insert(capturedList, desc.index)
					end
					if cm[i] then
						upvalMutated[desc.index] = true
					end
				end
			end
		end
	end
	table_sort(capturedList)
	-- Box a captured register only if a write to it is reachable after a closeupvals at or below it.
	local closePcs: { number } = {}
	for pc = 1, count do
		if OP_NAME[ops[pc]] == "closeupvals" then closePcs[#closePcs + 1] = pc end
	end
	local boxed: { [number]: boolean } = {}
	local boxedList: { number } = {}
	if #capturedList > 0 and #closePcs > 0 then
		local function writesRegAt(pc: number, r: number): boolean
			local name = OP_NAME[ops[pc]]
			if NON_WRITING[name] then return false end
			local a = insA[pc]
			if r == a then return true end
			if (name == "call" or name == "callinternal" or name == "callself"
				or name == "callnative0" or name == "callnative1" or name == "callnative2" or name == "callnative3") then
				local c = insC[pc]
				if c == 0 then return r >= a elseif c > 1 then return r >= a and r <= a + c - 2 end
			elseif name == "newvararg" then
				local b = insB[pc]
				if b == 0 then return r >= a elseif b > 1 then return r >= a and r <= a + b - 2 end
			elseif name == "self" then
				return r == a or r == a + 1
			elseif name == "forprep" or name == "forloop" then
				return r >= a and r <= a + 3
			elseif name == "forprep1" or name == "forloop1" then
				return r >= a and r <= a + 2
			elseif name == "forgprep" or name == "forgloop1" then
				return r >= a and r <= a + 3
			elseif name == "forgloop2" then
				return r >= a and r <= a + 4
			elseif name == "forgloop" then
				return r >= a and r <= a + 2 + insAux[pc]
			elseif name == "move2" or name == "getupval_move" or name == "loadv2" then
				return r == insC[pc]
			elseif name == "move3" or name == "getupval_move2" or name == "getupval_move_load"
				or name == "subk_move" or name == "gettablek_pair" or name == "subk_callself1" then
				return r == a + 1 or (name ~= "subk_callself1" and r == a + 2)
			elseif name == "fastcall3" then
				return r >= a and r < a + insAux[pc]
			elseif name == "for_sum_table" or name == "for_vec_dot" or name == "for_matmul_dot" then
				return r == insB[pc]
			end
			return false
		end
		local minCloseFor: { [number]: number } = {}
		local queue: { number } = {}
		local qHead = 1
		for _, cpc in closePcs do
			local lvl = insA[cpc]
			local nxt = cpc + 1
			if nxt <= count and (minCloseFor[nxt] == nil or lvl < minCloseFor[nxt]) then
				minCloseFor[nxt] = lvl
				queue[#queue + 1] = nxt
			end
		end
		while qHead <= #queue do
			local pc = queue[qHead]
			qHead += 1
			local lvl = minCloseFor[pc]
			local name = OP_NAME[ops[pc]]
			if not TERMINATORS[name] then
				if JUMPS[name] then
					local dst = pc + insJump[pc] + 1
					if dst >= 1 and dst <= count and (minCloseFor[dst] == nil or lvl < minCloseFor[dst]) then
						minCloseFor[dst] = lvl
						queue[#queue + 1] = dst
					end
				end
				if name ~= "jump" and name ~= "forprep" and name ~= "forprep1" and name ~= "forgprep" then
					local nxt = pc + 1
					if nxt <= count and (minCloseFor[nxt] == nil or lvl < minCloseFor[nxt]) then
						minCloseFor[nxt] = lvl
						queue[#queue + 1] = nxt
					end
				end
			end
		end
		for _, i in capturedList do
			for pc, lvl in minCloseFor do
				if lvl <= i and writesRegAt(pc, i) then
					boxed[i] = true
					boxedList[#boxedList + 1] = i
					break
				end
			end
		end
	end
	local p = protoIndex

	local function reg(i: number): string
		if boxed[i] then return `C{p}_{i}[1]` end
		return if tableMode then `RS{p}[{i}]` else `R{p}_{i}`
	end
	local function k(index: number): string
		local value = constants[index]
		if type(value) == "table" then return `K{index}` end
		return literal(value)
	end
	local function regs(first: number, last: number): string
		local parts = {}
		for i = first, last do parts[#parts + 1] = reg(i) end
		return table_concat(parts, ", ")
	end

	local leader: { [number]: boolean } = { [1] = true }
	local function target(pc: number): number
		return pc + insJump[pc] + 1
	end
	local entryLooped = false
	for pc = 1, count do
		local name = OP_NAME[ops[pc]]
		if name == "jump" and insJump[pc] == 0 then
			continue
		elseif JUMPS[name] then
			local dst = target(pc)
			if dst == 1 then entryLooped = true end
			leader[dst] = true
			leader[pc + 1] = true
		elseif TERMINATORS[name] then
			leader[pc + 1] = true
		end
	end
	local blockOf: { [number]: number } = {}
	local starts: { number } = {}
	for pc = 1, count + 1 do
		if leader[pc] and pc <= count then
			starts[#starts + 1] = pc
		end
		if pc <= count then blockOf[pc] = #starts end
	end
	local blockCount = #starts
	local endBlock = blockCount + 1
	local function blockAt(pc: number): number
		return if pc > count then endBlock else blockOf[pc]
	end

	local pmeta = if emitMeta ~= nil and emitMeta.protos ~= nil then emitMeta.protos[p] else nil
	local pstrs = if pmeta ~= nil then pmeta.paramTypeStrs else nil
	local params = {}
	for i = 1, proto.numparams do
		local pname = if boxed[i] or tableMode then `A{p}_{i}` else `R{p}_{i}`
		local ptype = if pstrs ~= nil then pstrs[i] else nil
		params[i] = if ptype ~= nil then `{pname}: {ptype}` else pname
	end
	if proto.isvararg then params[#params + 1] = "..." end
	local retSuffix = if pmeta ~= nil and pmeta.returnTypeStr ~= nil then `: {pmeta.returnTypeStr}` else ""
	out[#out + 1] = `function({table.concat(params, ", ")}){retSuffix}`
	local function extraWrite1(name: string, pc: number): number?
		if name == "move2" or name == "getupval_move" or name == "loadv2" then
			return insC[pc]
		elseif name == "getupval_move2" or name == "getupval_move_load"
			or name == "move3" or name == "subk_move" or name == "gettablek_pair"
			or name == "subk_callself1" then
			return insA[pc] + 1
		end
		return nil
	end
	local function extraWrite2(name: string, pc: number): number?
		if name == "getupval_move2" or name == "getupval_move_load" or name == "move3" then
			return insA[pc] + 2
		end
		return nil
	end
	local function touches(pc: number, r: number): boolean
		local name = OP_NAME[ops[pc]]
		if not A_UNUSED[name] and insA[pc] == r then return true end
		if B_REGISTER[name] and insB[pc] == r then return true end
		if C_REGISTER[name] and insC[pc] == r then return true end
		if AUX_REGISTER[name] and insAux[pc] == r then return true end
		if extraWrite1(name, pc) == r or extraWrite2(name, pc) == r then return true end
		if name == "getimport_call2" and (r == insA[pc] + 1 or r == insA[pc] + 2) then return true end
		if name == "fastcall3" and ((r >= insA[pc] and r < insA[pc] + insAux[pc]) or (r >= insB[pc] and r <= insB[pc] + 2)) then return true end
		if name == "fastcall_void3" and (r >= insA[pc] and r <= insA[pc] + 2) then return true end
		if string_sub(name, 1, 4) == "for_" then
			local a = insA[pc]
			if r >= a and r <= a + 2 then return true end
			if name == "for_matmul_dot" then
				local x = insAux[pc]
				if r == bit32_band(x, 255) + 1 or r == bit32_extract(x, 8, 8) + 1
					or r == bit32_extract(x, 16, 8) + 1 or r == bit32_extract(x, 24, 8) + 1 then
					return true
				end
			elseif name == "for_mul_settable" or name == "for_sub_settable" then
				if r == bit32_band(insAux[pc], 255) + 1 then return true end
			end
		end
		if RANGE_FROM_A[name] and r >= insA[pc] then return true end
		if name == "concat" and r >= insB[pc] and r <= insC[pc] then return true end
		if name == "setlist" and r >= insB[pc] then return true end
		return false
	end
	local function writesReg(pc: number, r: number): boolean
		local name = OP_NAME[ops[pc]]
		if NON_WRITING[name] then return false end
		local a = insA[pc]
		if r == a or extraWrite1(name, pc) == r or extraWrite2(name, pc) == r then return true end
		return RANGE_FROM_A[name] == true and r >= a
	end
	local function readsRegExact(pc: number, r: number): boolean
		local name = OP_NAME[ops[pc]]
		if A_READ_OPS[name] and insA[pc] == r then return true end
		if B_REGISTER[name] and insB[pc] == r then return true end
		if C_REGISTER[name] and insC[pc] == r then return true end
		if AUX_REGISTER[name] and insAux[pc] == r then return true end
		if name == "getimport_call2" and (r == insA[pc] + 1 or r == insA[pc] + 2) then return true end
		if name == "concat" and r >= insB[pc] and r <= insC[pc] then return true end
		if name == "setlist" then
			if insA[pc] == r then return true end
			if insC[pc] == 0 then return r >= insB[pc] end
			return r >= insB[pc] and r <= insB[pc] + insC[pc] - 2
		end
		if name == "call" or name == "callinternal" or name == "callself" or name == "tailcall" or name == "tailself" then
			local a, b = insA[pc], insB[pc]
			local firstRead = if name == "callself" or name == "tailself" then a + 1 else a
			if b == 0 then
				local prev = pc - 1
				if prev >= 1 then
					local pName = OP_NAME[ops[prev]]
					if ((pName == "call" or pName == "callinternal" or pName == "callself"
						or pName == "callnative0" or pName == "callnative1" or pName == "callnative2" or pName == "callnative3")
						and insC[prev] == 0) or (pName == "newvararg" and insB[prev] == 0) then
						return r >= firstRead and r < insA[prev]
					end
				end
				return r >= firstRead
			end
			return r >= firstRead and r <= a + b - 1
		end
		if name == "callnative0" or name == "callnative1" or name == "callnative2" or name == "callnative3" then
			local n = tonumber(string_sub(name, 11)) :: number
			return r >= insA[pc] and r <= insA[pc] + n
		end
		if name == "return" then
			local a, b = insA[pc], insB[pc]
			if b == 0 then
				local prev = pc - 1
				if prev >= 1 then
					local pName = OP_NAME[ops[prev]]
					if ((pName == "call" or pName == "callinternal" or pName == "callself"
						or pName == "callnative0" or pName == "callnative1" or pName == "callnative2" or pName == "callnative3")
						and insC[prev] == 0) or (pName == "newvararg" and insB[prev] == 0) then
						return r >= a and r < insA[prev]
					end
				end
				return r >= a
			end
			return r >= a and r <= a + b - 2
		end
		if name == "forprep1" or name == "forloop1" then return r == insA[pc] or r == insA[pc] + 1 end
		if name == "forprep" or name == "forloop" or name == "forgprep" or name == "forgloop" or name == "forgloop1" or name == "forgloop2" then
			return r >= insA[pc] and r <= insA[pc] + 2
		end
		if name == "fastcall3" then return r >= insB[pc] and r <= insB[pc] + 2 end
		if name == "fastcall_void3" then return r >= insA[pc] and r <= insA[pc] + 2 end
		if string_sub(name, 1, 4) == "for_" then
			local a = insA[pc]
			if r == a or r == a + 1 or r == a + 2 then return true end
			if name == "for_matmul_dot" then
				local x = insAux[pc]
				if r == bit32_band(x, 255) + 1 or r == bit32_extract(x, 8, 8) + 1
					or r == bit32_extract(x, 16, 8) + 1 or r == bit32_extract(x, 24, 8) + 1 then
					return true
				end
			elseif name == "for_mul_settable" or name == "for_sub_settable" then
				if r == bit32_band(insAux[pc], 255) + 1 then return true end
			end
			return false
		end
		if name == "closeupvals" then return r >= insA[pc] end
		return false
	end
	local totalReads: { [number]: number } = {}
	for pc = 1, count do
		local name = OP_NAME[ops[pc]]
		if name == "nop" or name == "jump" then continue end
		for r = 1, maxstack do
			if readsRegExact(pc, r) then
				totalReads[r] = (totalReads[r] or 0) + 1
			end
		end
	end
	local writes: { [number]: number } = {}
	local writer: { [number]: number } = {}
	for pc = 1, count do
		local name = OP_NAME[ops[pc]]
		if not NON_WRITING[name] then
			local a = insA[pc]
			local lastWritten = a
			if name == "call" or name == "callinternal" or name == "callself"
				or name == "callnative0" or name == "callnative1" or name == "callnative2" or name == "callnative3" then
				local c = insC[pc]
				if c == 0 then lastWritten = maxstack elseif c == 1 then lastWritten = a - 1 else lastWritten = a + c - 2 end
			elseif name == "newvararg" then
				local b = insB[pc]
				if b == 0 then lastWritten = maxstack elseif b == 1 then lastWritten = a - 1 else lastWritten = a + b - 2 end
			elseif name == "self" or name == "selfx" then
				lastWritten = a + 1
			elseif name == "forprep1" or name == "forloop1" then
				lastWritten = a + 2
			elseif name == "forprep" or name == "forloop" or name == "forgprep" or name == "forgloop1" then
				lastWritten = a + 3
			elseif name == "forgloop2" then
				lastWritten = a + 4
			elseif name == "forgloop" then
				lastWritten = a + 2 + insAux[pc]
			elseif name == "fastcall3" then
				lastWritten = a + insAux[pc] - 1
			elseif name == "for_sum_table" or name == "for_vec_dot" or name == "for_matmul_dot" then
				local acc = insB[pc]
				writes[acc] = (writes[acc] or 0) + 1
				writer[acc] = pc
				lastWritten = a - 1
			elseif RANGE_FROM_A[name] then
				lastWritten = maxstack
			end
			for r = a, lastWritten do
				writes[r] = (writes[r] or 0) + 1
				writer[r] = pc
			end
			local w1 = extraWrite1(name, pc)
			if w1 ~= nil then
				writes[w1] = (writes[w1] or 0) + 1
				writer[w1] = pc
			end
			local w2 = extraWrite2(name, pc)
			if w2 ~= nil then
				writes[w2] = (writes[w2] or 0) + 1
				writer[w2] = pc
			end
		end
	end
	local localFunction: { [number]: boolean } = {}
	local localImport: { [number]: boolean } = {}
	local shadowFunction: { [number]: number } = {}
	local shadowImport: { [number]: number } = {}
	local shadowCount = 0
	local entryEnd = (starts[2] or (count + 1)) - 1
	if not tableMode and not entryLooped then
		for r, n in writes do
			local pc = writer[r]
			if pc <= entryEnd and not boxed[r] and r > proto.numparams then
				local name = OP_NAME[ops[pc]]
				if name == "closure" or name == "getglobal" or name == "getimport" or name == "getimport3" then
					if n == 1 then
						local clean = true
						for before = 1, pc - 1 do
							if touches(before, r) then clean = false; break end
						end
						if clean then
							if name == "closure" then
								localFunction[r] = true
							else
								localImport[r] = true
							end
						end
					elseif not upvalMutated[r] and (firstCapturePc[r] == nil or firstCapturePc[r] > pc) and maxstack + shadowCount < 160 then
						shadowCount += 1
						if name == "closure" then
							shadowFunction[r] = pc
						else
							shadowImport[r] = pc
						end
					end
				end
			end
		end
	end
	local regType: { [number]: string } = {}
	local regRet: { [number]: string } = {}
	local regEmitType: { [number]: string } = {}
	if not tableMode and count <= 4000 then
		local concreteKinds: { [number]: { [string]: boolean } } = {}
		local function markKind(r: number, kind: string)
			local s = concreteKinds[r]
			if s == nil then s = {}; concreteKinds[r] = s end
			s[kind] = true
		end
		local function joinTy(r: number, ty: string): boolean
			local prev = regType[r]
			if prev == nil then
				regType[r] = ty
				return true
			elseif prev ~= "any" and prev ~= ty then
				regType[r] = "any"
				return true
			end
			return false
		end
		for i = 1, proto.numparams do
			local ps = if pstrs ~= nil then pstrs[i] else nil
			regType[i] = if ps ~= nil and EMITTABLE_PRIM[ps] then ps else "any"
		end
		for r = 1, maxstack do
			if localImport[r] or shadowImport[r] ~= nil then
				local pc = writer[r]
				local op = OP_NAME[ops[pc]]
				if op == "getimport" or op == "getimportx" then
					local rt = lookupBuiltinRet(constants[insB[pc]], constants[if op == "getimport" then insC[pc] else insAux[pc]])
					if rt ~= nil then regRet[r] = rt end
				end
			end
		end
		local callRet: { [number]: string } = {}
		for pc = 1, count do
			local op = OP_NAME[ops[pc]]
			if op == "getimport_call1" then
				local rt = lookupBuiltinRet(constants[insB[pc]], constants[insAux[pc]])
				if rt ~= nil then callRet[pc] = rt end
			elseif op == "getimport_call2" then
				local rt = lookupBuiltinRet(constants[insB[pc]], constants[insC[pc]])
				if rt ~= nil then callRet[pc] = rt end
			elseif op == "getimport" or op == "getimportx" then
				local rt = lookupBuiltinRet(constants[insB[pc]], constants[if op == "getimport" then insC[pc] else insAux[pc]])
				if rt ~= nil then
					local a = insA[pc]
					for later = pc + 1, count do
						local lop = OP_NAME[ops[later]]
						if FOLDABLE_CALL[lop] and insA[later] == a and insC[later] == 2 then
							callRet[later] = rt
							break
						end
						if touches(later, a) or JUMPS[lop] or TERMINATORS[lop] then break end
					end
				end
			elseif op == "getupval" or op == "getupval_move" or op == "getupval_move2" or op == "getupval_move_load" then
				local rt = upvalRet[insB[pc]]
				if rt ~= nil then
					local a = insA[pc]
					for later = pc + 1, count do
						local lop = OP_NAME[ops[later]]
						if FOLDABLE_CALL[lop] and insA[later] == a and insC[later] == 2 then
							callRet[later] = rt
							break
						end
						if touches(later, a) or JUMPS[lop] or TERMINATORS[lop] then break end
					end
				end
			end
		end
		local forBoundSkip: { [number]: boolean } = {}
		for pc = 1, count do
			local op = OP_NAME[ops[pc]]
			if op == "forprep1" or op == "forprep" then
				local a = insA[pc]
				local lastBound = if op == "forprep1" then a + 1 else a + 2
				for prev = pc - 1, math_max(1, pc - 4), -1 do
					local pop = OP_NAME[ops[prev]]
					if JUMPS[pop] or TERMINATORS[pop] then break end
					local pa = insA[prev]
					if not NON_WRITING[pop] and pa >= a and pa <= lastBound and not boxed[pa] and not captured[pa]
						and (PURE_INLINE_OPS[pop] or ADJACENT_INLINE_OPS[pop]) then
						forBoundSkip[prev] = true
					end
				end
			end
		end
		for _pass = 1, 4 do
			local changed = false
			for pc = 1, count do
				if forBoundSkip[pc] then continue end
				local op = OP_NAME[ops[pc]]
				if NON_WRITING[op] then continue end
				local a, b, c, aux = insA[pc], insB[pc], insC[pc], insAux[pc]
				if op == "loadn" then
					markKind(a, "number"); if joinTy(a, "number") then changed = true end
				elseif op == "loadbool" then
					markKind(a, "boolean"); if joinTy(a, "boolean") then changed = true end
				elseif op == "loadnil" then
					markKind(a, "nil"); if joinTy(a, "any") then changed = true end
				elseif op == "loadk" or op == "loadkx" then
					local kt = type(constants[if op == "loadk" then c else aux])
					markKind(a, kt)
					if joinTy(a, if EMITTABLE_PRIM[kt] then kt else "any") then changed = true end
				elseif op == "loadv2" then
					local kt1, kt2 = type(constants[b]), type(constants[aux])
					markKind(a, kt1); markKind(c, kt2)
					if joinTy(a, if EMITTABLE_PRIM[kt1] then kt1 else "any") then changed = true end
					if joinTy(c, if EMITTABLE_PRIM[kt2] then kt2 else "any") then changed = true end
				elseif op == "newtable" or op == "duptable" then
					markKind(a, "table"); if joinTy(a, "any") then changed = true end
				elseif op == "closure" then
					markKind(a, "function"); if joinTy(a, "any") then changed = true end
				elseif NUM_ONLY_OPS[op] then
					markKind(a, "number"); if joinTy(a, "number") then changed = true end
				elseif BOOL_ONLY_OPS[op] then
					markKind(a, "boolean"); if joinTy(a, "boolean") then changed = true end
				elseif ARITH_NUM_IF_NUM[op] then
					local ty = "any"
					if op == "neg" or op == "addk_jump" or BINARY_K[op] ~= nil or op == "mulk_addk" then
						if regType[b] == "number" then ty = "number" elseif op == "neg" and regType[b] == "vector" then ty = "vector" end
					elseif op == "subrk" or op == "divrk" then
						if regType[c] == "number" then ty = "number" end
					elseif op == "muladd" or op == "mulsub" or op == "add3" or op == "mul3" then
						if regType[b] == "number" and regType[c] == "number" and regType[aux] == "number" then ty = "number" end
					elseif op == "muladdk" then
						if regType[b] == "number" and regType[c] == "number" then ty = "number" end
					else
						if regType[b] == "number" and regType[c] == "number" then ty = "number"
						elseif regType[b] == "vector" and regType[c] == "vector" and (op == "add" or op == "sub" or op == "mul" or op == "div") then ty = "vector" end
					end
					if ty ~= "any" then markKind(a, ty) end
					if joinTy(a, ty) then changed = true end
				elseif op == "move" then
					local bt = regType[b]
					if bt ~= nil then
						if joinTy(a, bt) then changed = true end
					end
				elseif op == "move2" then
					if regType[b] ~= nil and joinTy(a, regType[b]) then changed = true end
					if regType[aux] ~= nil and joinTy(c, regType[aux]) then changed = true end
				elseif op == "move3" then
					if regType[b] ~= nil and joinTy(a, regType[b]) then changed = true end
					if regType[c] ~= nil and joinTy(a + 1, regType[c]) then changed = true end
					if regType[aux] ~= nil and joinTy(a + 2, regType[aux]) then changed = true end
				elseif op == "getupval" then
					local ut = upvalType[b]
					if joinTy(a, if ut ~= nil and EMITTABLE_PRIM[ut] then ut else "any") then changed = true end
				elseif op == "getimport_call1" or op == "getimport_call2" then
					local rt = callRet[pc]
					if rt ~= nil then markKind(a, rt) end
					if joinTy(a, rt or "any") then changed = true end
				elseif op == "call" or op == "callinternal" or op == "callself"
					or op == "callnative0" or op == "callnative1" or op == "callnative2" or op == "callnative3" then
					if c == 0 then
						for r = a, maxstack do if joinTy(r, "any") then changed = true end end
					elseif c == 2 and callRet[pc] ~= nil then
						local rt = callRet[pc]
						markKind(a, rt)
						if joinTy(a, rt) then changed = true end
					elseif c > 1 then
						for r = a, a + c - 2 do if joinTy(r, "any") then changed = true end end
					end
				elseif op == "forprep1" or op == "forloop1" then
					markKind(a + 2, "number"); if joinTy(a + 2, "number") then changed = true end
				elseif op == "forprep" or op == "forloop" then
					markKind(a + 3, "number"); if joinTy(a + 3, "number") then changed = true end
				elseif op == "concat" then
					markKind(a, "string"); if joinTy(a, "string") then changed = true end
				else
					local lastW = a
					if op == "newvararg" then
						if b == 0 then lastW = maxstack elseif b == 1 then lastW = a - 1 else lastW = a + b - 2 end
					elseif op == "self" or op == "selfx" then lastW = a + 1
					elseif op == "forgprep" or op == "forgloop1" then lastW = a + 3
					elseif op == "forgloop2" then lastW = a + 4
					elseif op == "forgloop" then lastW = a + 2 + aux
					elseif RANGE_FROM_A[op] then lastW = maxstack end
					for r = a, lastW do if joinTy(r, "any") then changed = true end end
					local w1 = extraWrite1(op, pc)
					if w1 ~= nil and joinTy(w1, "any") then changed = true end
					local w2 = extraWrite2(op, pc)
					if w2 ~= nil and joinTy(w2, "any") then changed = true end
				end
			end
			if not changed then break end
		end
		local lstrs = if pmeta ~= nil then pmeta.localTypeStrs else nil
		for r = proto.numparams + 1, maxstack do
			if boxed[r] or localFunction[r] or localImport[r] or shadowFunction[r] ~= nil or shadowImport[r] ~= nil then
				continue
			end
			local declared = if lstrs ~= nil then lstrs[r] else nil
			if declared ~= nil then
				local ok = true
				local ks = concreteKinds[r]
				if ks ~= nil then
					for kind in ks do
						if not typeCompatible(declared, kind) then ok = false; break end
					end
				end
				if ok then regEmitType[r] = declared end
			elseif not upvalMutated[r] and regType[r] ~= nil and EMITTABLE_PRIM[regType[r]] then
				regEmitType[r] = regType[r]
			end
		end
	end

	local bindings = 0

	type ExitPrep = { kind: string, a: number, lines: { string }, range: string?, header: string?, headerChecked: boolean? }
	type ExitLoop = { kind: string, a: number, nvars: number }
	type Exit = {
		kind: string, to: number?, pre: { string }?, cond: string?, yes: number?, no: number?, yesPrefix: { string }?,
		prep: ExitPrep?,
		loop: ExitLoop?,
	}
	local blockLines: { { string } } = {}
	local blockExit: { Exit } = {}
	local unwrappedClosures: { [number]: string } = {}
	local unwrappedImports: { [number]: string } = {}

	local liveOut: { { [number]: boolean } }? = nil
	local function killsReg(pc: number, r: number): boolean
		local name = OP_NAME[ops[pc]]
		local a, b, c = insA[pc], insB[pc], insC[pc]
		if NON_WRITING[name] or BRANCH_OPS[name] or BRANCH_K_OPS[name] then return false end
		if name == "forloop" or name == "forloop1" or name == "forgloop" or name == "forgloop1" or name == "forgloop2" then
			return false
		end
		if name == "call" or name == "callinternal" or name == "callself"
			or name == "callnative0" or name == "callnative1" or name == "callnative2" or name == "callnative3" then
			if c == 0 then return false end
			return r >= a and r <= a + c - 2
		end
		if name == "self" then return r == a or r == a + 1 end
		if extraWrite1(name, pc) == r or extraWrite2(name, pc) == r then return true end
		if name == "newvararg" then
			if b == 0 then return false end
			return r >= a and r <= a + b - 2
		end
		if name == "forprep1" then return r == a or r == a + 1 end
		if name == "forprep" or name == "forgprep" then return r >= a and r <= a + 2 end
		if name == "fastcall3" then return r >= a and r < a + insAux[pc] end
		if name == "for_sum_table" or name == "for_vec_dot" or name == "for_matmul_dot" then return false end
		if RANGE_FROM_A[name] then return false end
		return r == a
	end
	local function readsForLiveness(pc: number, r: number): boolean
		local name = OP_NAME[ops[pc]]
		if JUMPS[name] and string_sub(name, 1, 3) == "for" then
			local a = insA[pc]
			if r >= a and r <= a + 3 then return true end
		end
		return readsRegExact(pc, r)
	end
	if count * maxstack <= 200000 then
		local useOf: { { [number]: boolean } } = {}
		local defOf: { { [number]: boolean } } = {}
		local succ: { { number } } = {}
		for b = 1, blockCount do
			local first = starts[b]
			local lastPc = if b < blockCount then starts[b + 1] - 1 else count
			local use, def = {}, {}
			for pc = first, lastPc do
				for r = 1, maxstack do
					if not def[r] and readsForLiveness(pc, r) then use[r] = true end
				end
				for r = 1, maxstack do
					if killsReg(pc, r) then def[r] = true end
				end
			end
			useOf[b], defOf[b] = use, def
			local name = OP_NAME[ops[lastPc]]
			local edges: { number } = {}
			if TERMINATORS[name] then
			elseif name == "jump" or name == "forprep" or name == "forprep1" or name == "forgprep" then
				edges[1] = blockAt(target(lastPc))
			elseif JUMPS[name] then
				edges[1] = blockAt(lastPc + 1)
				edges[2] = blockAt(target(lastPc))
			else
				edges[1] = blockAt(lastPc + 1)
			end
			succ[b] = edges
		end
		local liveIn: { { [number]: boolean } } = {}
		local outs: { { [number]: boolean } } = {}
		for b = 1, blockCount do liveIn[b], outs[b] = {}, {} end
		local changed = true
		while changed do
			changed = false
			for b = blockCount, 1, -1 do
				local outSet = outs[b]
				for _, t in succ[b] do
					local tin = liveIn[t]
					if tin then
						for r in tin do
							if not outSet[r] then outSet[r] = true; changed = true end
						end
					end
				end
				local inSet = liveIn[b]
				for r in useOf[b] do
					if not inSet[r] then inSet[r] = true; changed = true end
				end
				for r in outSet do
					if not defOf[b][r] and not inSet[r] then inSet[r] = true; changed = true end
				end
			end
		end
		liveOut = outs
	end

	local function emitBlock(block: number)
		local lines: { string } = {}
		local first = starts[block]
		local last = if block < blockCount then starts[block + 1] - 1 else count
		local mtBase: number? = nil
		local mtExpr: string? = nil
		local function open(fixedFirst: number): string
			local base = mtBase
			if base == nil then
				error(`Lamia emit: open result consumer without a producer in proto {protoIndex}`)
			end
			local fixed = regs(fixedFirst, base - 1)
			local tail = mtExpr or "L_unpack(MT, 1, MT.n)"
			mtExpr = nil
			return if fixed == "" then tail else `{fixed}, {tail}`
		end
		local OPEN_CONSUMERS = { call = "b", callinternal = "b", callself = "b", tailcall = "b", tailself = "b", ["return"] = "b", setlist = "c" }
		local function consumedNext(pc: number): boolean
			local nextPc = pc + 1
			if nextPc > last then return false end
			local field = OPEN_CONSUMERS[OP_NAME[ops[nextPc]]]
			if field == nil then return false end
			local open = if field == "b" then insB[nextPc] == 0 else insC[nextPc] == 0
			return open and not captured[insA[nextPc]]
		end
		local function results(a: number, c: number, call: string, pc: number)
			if c == 0 and consumedNext(pc) then
				mtExpr = call
				mtBase = a
			elseif c == 0 then
				lines[#lines + 1] = `MT = L_pack({call})`
				mtBase = a
			elseif c == 1 then
				lines[#lines + 1] = call
			else
				lines[#lines + 1] = `{regs(a, a + c - 2)} = {call}`
			end
		end
		local foldedAt: { [number]: number } = {}
		local bindAt: { [number]: number } = {}
		local upvalFolded: { [number]: boolean } = {}
		local fusedTable: { [number]: boolean } = {}
		local fusedNewtableSkip: { [number]: boolean } = {}
		local recordSkip: { [number]: boolean } = {}
		local recordSave: { [number]: string } = {}
		local recordEmit: { [number]: { targetReg: number, fields: { { key: string, expr: string } } } } = {}
		local calleeOf: { [number]: string } = {}
		local methodOf: { [number]: string } = {}
		for pc = first, last do
			local name = OP_NAME[ops[pc]]
			local a = insA[pc]
			local source: number? = nil
			local producer = name == "getimport" or name == "getimportx" or name == "getimport3" or name == "getglobal" or name == "getglobalx" or name == "getupval"
			local isSelf = name == "self" or name == "selfx"
			if name == "gettablek" or name == "gettablekx" or name == "move" then
				producer, source = true, insB[pc]
			elseif isSelf and isIdentifier(constants[if name == "self" then insC[pc] else insAux[pc]]) then
				producer, source = true, insB[pc]
			end
			if producer and not boxed[a] and not (isSelf and boxed[a + 1]) then
				local srcReg = insB[pc]
				local immMove = (name == "move" and (localImport[srcReg] == true or localFunction[srcReg] == true
					or (shadowFunction[srcReg] ~= nil and pc > shadowFunction[srcReg])
					or (shadowImport[srcReg] ~= nil and pc > shadowImport[srcReg])))
					or (name == "getupval" and upvalImm[srcReg] == true)
				local foundCall = false
				for later = pc + 1, last do
					local laterName = OP_NAME[ops[later]]
					if laterName == "callself" and insA[later] == a and (name == "getupval" or name == "move") then
						foldedAt[pc] = later
						break
					end
					if FOLDABLE_CALL[laterName] and insA[later] == a then
						if name ~= "self" or laterName == "call" or laterName == "callinternal" then
							foldedAt[pc] = later
						end
						foundCall = true
						break
					end
					if immMove then
						if touches(later, a) then break end
					else
						local reads = PURE_READS[laterName]
						if reads == nil or (laterName == "closure" and captured[a]) then break end
						local w = insA[later]
						local clash = w == a or w == source or (name == "self" and w == a + 1)
						local function readsReg(r: number): boolean
							return (string_find(reads, "b", 1, true) ~= nil and insB[later] == r)
								or (string_find(reads, "c", 1, true) ~= nil and insC[later] == r)
						end
						if clash or readsReg(a) or (name == "self" and readsReg(a + 1)) then break end
					end
				end
				local global = name == "getimport" or name == "getimport3" or name == "getglobal"
				if global and not foldedAt[pc] and not foundCall and bindings < 40 and maxstack + shadowCount + bindings < 170 then
					for later = pc + 1, last do
						local laterName = OP_NAME[ops[later]]
						if FOLDABLE_CALL[laterName] and insA[later] == a then
							bindAt[pc] = later
							bindings += 1
							break
						end
						if touches(later, a) then break end
					end
				end
			elseif (name == "getupval_move" or name == "getupval_move2" or name == "getupval_move_load") and not boxed[a] then
				local okSrc = insC[pc] ~= a and (name == "getupval_move_load" or insAux[pc] ~= a)
				if okSrc then
					local isImm = upvalImm[insB[pc]] == true
					local scanLimit = if isImm then last else math_min(pc + 1, last)
					for later = pc + 1, scanLimit do
						local laterName = OP_NAME[ops[later]]
						if FOLDABLE_CALL[laterName] and insA[later] == a then
							calleeOf[later] = upvalExpr[insB[pc]]
							upvalFolded[pc] = true
							break
						end
						if touches(later, a) then break end
					end
				end
			end
		end
		for pc = first, last do
			if OP_NAME[ops[pc]] == "newtable" and not boxed[insA[pc]] then
				local a = insA[pc]
				for later = pc + 1, last do
					if OP_NAME[ops[later]] == "setlist" and insA[later] == a and insAux[later] == 1 then
						fusedTable[later] = true
						fusedNewtableSkip[pc] = true
						break
					end
					if touches(later, a) then break end
				end
			end
		end
		for pc = first, last do
			if OP_NAME[ops[pc]] == "newtable" and insB[pc] == 0 and not boxed[insA[pc]] then
				local a = insA[pc]
				local seenSetlist = false
				local rawFields: { { pc: number, key: string, valReg: number } } = {}
				local seenKeys: { [string]: boolean } = {}
				for later = pc + 1, last do
					local laterName = OP_NAME[ops[later]]
					if laterName == "setlist" and insA[later] == a and insAux[later] == 1 then
						seenSetlist = true
						break
					elseif (laterName == "settablek" or laterName == "settablekx") and insB[later] == a and insA[later] ~= a then
						local key = constants[if laterName == "settablek" then insC[later] else insAux[later]]
						if type(key) ~= "string" or seenKeys[key] then break end
						seenKeys[key] = true
						rawFields[#rawFields + 1] = { pc = later, key = key, valReg = insA[later] }
					elseif touches(later, a) or JUMPS[laterName] or TERMINATORS[laterName] or laterName == "closeupvals" then
						break
					end
				end
				if not seenSetlist and #rawFields >= 1 then
					local endPc = rawFields[#rawFields].pc
					local finalFields: { { key: string, expr: string } } = {}
					local tempBindings: { { pc: number, name: string } } = {}
					local ok = true
					for idx = 1, #rawFields do
						local f = rawFields[idx]
						local r = f.valReg
						local clobbered = false
						if idx < #rawFields then
							for mid = f.pc + 1, endPc - 1 do
								if writesReg(mid, r) or (captured[r] and PURE_READS[OP_NAME[ops[mid]]] == nil) then
									clobbered = true
									break
								end
							end
						end
						if not clobbered then
							finalFields[idx] = { key = f.key, expr = reg(r) }
						else
							local prevPc = f.pc - 1
							local prevOp = if prevPc > pc then OP_NAME[ops[prevPc]] else nil
							if prevOp == "loadn" and insA[prevPc] == r then
								finalFields[idx] = { key = f.key, expr = literal(insC[prevPc]) }
							elseif prevOp == "loadk" and insA[prevPc] == r and type(constants[insC[prevPc]]) ~= "table" then
								finalFields[idx] = { key = f.key, expr = literal(constants[insC[prevPc]]) }
							elseif prevOp == "loadkx" and insA[prevPc] == r and type(constants[insAux[prevPc]]) ~= "table" then
								finalFields[idx] = { key = f.key, expr = literal(constants[insAux[prevPc]]) }
							elseif prevOp == "loadbool" and insA[prevPc] == r then
								finalFields[idx] = { key = f.key, expr = if insB[prevPc] ~= 0 then "true" else "false" }
							elseif prevOp == "loadnil" and insA[prevPc] == r then
								finalFields[idx] = { key = f.key, expr = "nil" }
							elseif bindings + #tempBindings < 40 and maxstack + bindings + #tempBindings < 170 then
								local tmp = fresh("L_f")
								tempBindings[#tempBindings + 1] = { pc = f.pc, name = tmp }
								finalFields[idx] = { key = f.key, expr = tmp }
							else
								ok = false
								break
							end
						end
					end
					if ok then
						bindings += #tempBindings
						recordSkip[pc] = true
						for idx = 1, #rawFields - 1 do
							recordSkip[rawFields[idx].pc] = true
						end
						for _, tb in tempBindings do
							recordSave[tb.pc] = tb.name
						end
						recordEmit[endPc] = { targetReg = a, fields = finalFields }
					end
				end
			end
		end
		local inlineSkip: { [number]: boolean } = {}
		local inlineSubst: { [number]: { [number]: string } } = {}
		if not tableMode then
			local function subst(pc: number, r: number): string
				local m = inlineSubst[pc]
				if m ~= nil and m[r] ~= nil then return m[r] end
				return reg(r)
			end
			local function readSlotCount(usePc: number, r: number): number
				local uName = OP_NAME[ops[usePc]]
				local n = 0
				if A_READ_OPS[uName] and insA[usePc] == r then n += 1 end
				if B_REGISTER[uName] and insB[usePc] == r then n += 1 end
				if C_REGISTER[uName] and insC[usePc] == r then n += 1 end
				if uName == "call" or uName == "callinternal" or uName == "callself" or uName == "tailcall" or uName == "tailself" then
					local a, b = insA[usePc], insB[usePc]
					local firstArg = if uName == "callself" or uName == "tailself" or calleeOf[usePc] or methodOf[usePc] then a + 1 else a
					if methodOf[usePc] then firstArg = a + 2 end
					if b ~= 0 and r >= firstArg and r <= a + b - 1 then n += 1 end
				elseif uName == "callnative0" or uName == "callnative1" or uName == "callnative2" or uName == "callnative3" then
					local arity = tonumber(string_sub(uName, 11)) :: number
					local a = insA[usePc]
					local firstArg = if calleeOf[usePc] then a + 1 else a
					if r >= firstArg and r <= a + arity then n += 1 end
				elseif uName == "return" then
					local a, b = insA[usePc], insB[usePc]
					if b ~= 0 and r >= a and r <= a + b - 2 then n += 1 end
				elseif uName == "setlist" then
					local a, b, c = insA[usePc], insB[usePc], insC[usePc]
					if a == r then n += 1 end
					if c ~= 0 and r > b and r <= b + c - 2 then n += 1 end
				elseif uName == "forprep1" then
					local a = insA[usePc]
					if r == a or r == a + 1 then n += 1 end
				elseif uName == "forprep" then
					local a = insA[usePc]
					if r >= a and r <= a + 2 then n += 1 end
				end
				return n
			end
			local function canInlineInto(usePc: number, r: number): boolean
				local uName = OP_NAME[ops[usePc]]
				if not INLINE_USE_OPS[uName] then return false end
				if uName == "setlist" then
					if not fusedTable[usePc] or insC[usePc] == 0 or insA[usePc] == r then return false end
				end
				if (uName == "call" or uName == "callinternal" or uName == "callself" or uName == "tailcall" or uName == "tailself" or uName == "return")
					and insB[usePc] == 0 then
					return false
				end
				if recordSkip[usePc] or recordEmit[usePc] or foldedAt[usePc] or bindAt[usePc] then return false end
				if (uName == "call" or uName == "callinternal" or uName == "tailcall"
					or uName == "callnative0" or uName == "callnative1" or uName == "callnative2" or uName == "callnative3")
					and insA[usePc] == r then
					return false
				end
				return readSlotCount(usePc, r) == 1
			end
			local function isDeadAfter(usePc: number, r: number): boolean
				if totalReads[r] == 1 then return true end
				local uName = OP_NAME[ops[usePc]]
				if TERMINATORS[uName] then return true end
				if writesReg(usePc, r) then
					if uName == "call" or uName == "callinternal" or uName == "callself"
						or uName == "callnative0" or uName == "callnative1" or uName == "callnative2" or uName == "callnative3" then
						local c = insC[usePc]
						if c > 1 and r >= insA[usePc] and r <= insA[usePc] + c - 2 then return true end
					elseif uName == "forprep1" then
						if r == insA[usePc] or r == insA[usePc] + 1 then return true end
					elseif uName == "forprep" then
						if r >= insA[usePc] and r <= insA[usePc] + 2 then return true end
					elseif not RANGE_FROM_A[uName] then
						return true
					end
				end
				for k = usePc + 1, last do
					if readsRegExact(k, r) then return false end
					local kName = OP_NAME[ops[k]]
					if not NON_WRITING[kName] and not RANGE_FROM_A[kName] and (insA[k] == r or extraWrite1(kName, k) == r or extraWrite2(kName, k) == r) then return true end
					if TERMINATORS[kName] then return true end
				end
				local outs = liveOut
				return outs ~= nil and not captured[r] and not outs[block][r]
			end
			local exprDeps: { [number]: { number } } = {}
			local hasImpure: { [number]: boolean } = {}
			local function buildExpr(pc: number): (string?, { number }?, boolean)
				local name = OP_NAME[ops[pc]]
				local isPure = PURE_INLINE_OPS[name] == true
				if not isPure and not ADJACENT_INLINE_OPS[name] then return nil, nil, false end
				local b, c, aux = insB[pc], insC[pc], insAux[pc]
				local deps: { number } = {}
				local function addDep(r: number)
					local m = inlineSubst[pc]
					if m ~= nil and m[r] ~= nil then
						local sub = exprDeps[pc]
						if sub then for _, d in sub do deps[#deps + 1] = d end end
					else
						deps[#deps + 1] = r
					end
				end
				if name == "move" then
					addDep(b)
					return subst(pc, b), deps, true
				elseif name == "loadn" then
					return literal(c), deps, true
				elseif name == "loadk" then
					if type(constants[c]) == "table" then return nil, nil, false end
					return literal(constants[c]), deps, true
				elseif name == "loadkx" then
					if type(constants[aux]) == "table" then return nil, nil, false end
					return literal(constants[aux]), deps, true
				elseif name == "loadbool" then
					return if b ~= 0 then "true" else "false", deps, true
				elseif name == "loadnil" then
					return "nil", deps, true
				elseif name == "getupval" then
					return upvalExpr[b], deps, false
				elseif name == "not" then
					addDep(b)
					return `(not {subst(pc, b)})`, deps, true
				elseif name == "neg" then
					addDep(b)
					return `(-{subst(pc, b)})`, deps, false
				elseif name == "len" then
					addDep(b)
					return `(#{subst(pc, b)})`, deps, false
				elseif name == "gettable" then
					addDep(b); addDep(c)
					return `({subst(pc, b)}[{subst(pc, c)}])`, deps, false
				elseif name == "gettablek" then
					addDep(b)
					return fieldExpr(subst(pc, b), constants[c]), deps, false
				elseif name == "gettablekx" then
					addDep(b)
					return fieldExpr(subst(pc, b), constants[aux]), deps, false
				elseif name == "gettablen" then
					addDep(b)
					return `({subst(pc, b)}[{c}])`, deps, false
				elseif BINARY[name] then
					addDep(b); addDep(c)
					return `({subst(pc, b)} {BINARY[name]} {subst(pc, c)})`, deps, isPure
				elseif BINARY_K[name] then
					addDep(b)
					return `({subst(pc, b)} {BINARY_K[name]} {k(c)})`, deps, isPure
				elseif name == "subrk" then
					addDep(c)
					return `({k(b)} - {subst(pc, c)})`, deps, false
				elseif name == "divrk" then
					addDep(c)
					return `({k(b)} / {subst(pc, c)})`, deps, false
				end
				return nil, nil, false
			end
			for pc = first, last do
				local name = OP_NAME[ops[pc]]
				if not PURE_INLINE_OPS[name] and not ADJACENT_INLINE_OPS[name] then continue end
				if foldedAt[pc] or bindAt[pc] or recordSkip[pc] or recordEmit[pc] then continue end
				local a = insA[pc]
				if boxed[a] or captured[a] or localFunction[a] or localImport[a] then continue end
				local expr, deps, isPure = buildExpr(pc)
				if expr == nil or deps == nil then continue end
				if hasImpure[pc] then isPure = false end
				local usePc: number? = nil
				local safe = true
				local scanEnd = if isPure or name == "getupval" then last else math_min(pc + 1, last)
				for later = pc + 1, scanEnd do
					if readsRegExact(later, a) then
						usePc = later
						break
					end
					if name == "getupval" and PURE_READS[OP_NAME[ops[later]]] == nil then safe = false; break end
					if writesReg(later, a) then safe = false; break end
					for _, d in deps do
						if writesReg(later, d) or (captured[d] and PURE_READS[OP_NAME[ops[later]]] == nil) then
							safe = false
							break
						end
					end
					if not safe then break end
				end
				if safe and usePc ~= nil and canInlineInto(usePc, a) and isDeadAfter(usePc, a) then
					local uName = OP_NAME[ops[usePc]]
					local asTableBase = (uName == "gettable" or uName == "settable" or uName == "gettablek" or uName == "settablek" or uName == "gettablen" or uName == "settablen")
						and insB[usePc] == a
					if asTableBase and name ~= "move" and name ~= "getupval" then continue end
					inlineSkip[pc] = true
					local m = inlineSubst[usePc]
					if m == nil then m = {}; inlineSubst[usePc] = m end
					m[a] = expr
					if not isPure then hasImpure[usePc] = true end
					local ud = exprDeps[usePc]
					if ud == nil then ud = {}; exprDeps[usePc] = ud end
					for _, d in deps do ud[#ud + 1] = d end
				end
			end
		end
		local function ruse(pc: number, r: number): string
			local m = inlineSubst[pc]
			if m ~= nil and m[r] ~= nil then return m[r] end
			return reg(r)
		end
		local function regsAt(pc: number, rFirst: number, rLast: number): string
			local m = inlineSubst[pc]
			if m == nil then return regs(rFirst, rLast) end
			local parts = {}
			for i = rFirst, rLast do parts[#parts + 1] = m[i] or reg(i) end
			return table_concat(parts, ", ")
		end
		local function argsAt(pc: number, a: number, b: number): string
			return if b == 0 then open(a + 1) else regsAt(pc, a + 1, a + b - 1)
		end
		local exit: Exit? = nil
		local function setExit(e: Exit)
			exit = e
		end
		local function cond(pc: number, condition: string, jumpsWhenTrue: boolean, pre: { string }?, yesPrefix: { string }?, loop: ExitLoop?)
			local taken, fallthrough = blockAt(target(pc)), blockAt(pc + 1)
			setExit({
				loop = loop,
				kind = "cond", pre = pre, cond = condition, yesPrefix = yesPrefix,
				yes = if jumpsWhenTrue then taken else fallthrough,
				no = if jumpsWhenTrue then fallthrough else taken,
			})
		end
		for pc = first, last do
			if inlineSkip[pc] then continue end
			local name = OP_NAME[ops[pc]]
			local a, b, c, aux = insA[pc], insB[pc], insC[pc], insAux[pc]
			local ra = reg(a)
			if name == "nop" then
			elseif name == "move" then
				if foldedAt[pc] then
					calleeOf[foldedAt[pc]] = reg(b)
				else
					lines[#lines + 1] = `{ra} = {ruse(pc, b)}`
				end
			elseif name == "loadn" then
				lines[#lines + 1] = `{ra} = {literal(c)}`
			elseif name == "loadnil" then
				lines[#lines + 1] = `{ra} = nil`
			elseif name == "loadk" or name == "loadkx" then
				lines[#lines + 1] = `{ra} = {k(if name == "loadk" then c else aux)}`
			elseif name == "loadbool" then
				lines[#lines + 1] = `{ra} = {if b ~= 0 then "true" else "false"}`
			elseif name == "getglobal" or name == "getglobalx" then
				local expr = globalExpr(constants[if name == "getglobal" then c else aux])
				if foldedAt[pc] then
					calleeOf[foldedAt[pc]] = expr
				elseif bindAt[pc] then
					local local_ = fresh("L_b")
					lines[#lines + 1] = `local {local_} = {expr}`
					calleeOf[bindAt[pc]] = local_
				else
					lines[#lines + 1] = `{ra} = {expr}`
					if (localImport[a] or shadowImport[a] == pc) and block == 1 then
						unwrappedImports[#lines] = `local R{p}_{a} = {expr}`
					end
				end
			elseif name == "getglobalreuse" then
				lines[#lines + 1] = `{ra} = {globalExpr(constants[aux])}`
			elseif name == "setglobal" or name == "setglobalx" then
				lines[#lines + 1] = `{globalExpr(constants[if name == "setglobal" then c else aux])} = {ruse(pc, a)}`
			elseif name == "getupval" then
				if foldedAt[pc] then
					calleeOf[foldedAt[pc]] = upvalExpr[b]
				else
					lines[#lines + 1] = `{ra} = {upvalExpr[b]}`
				end
			elseif name == "setupval" then
				lines[#lines + 1] = `{upvalExpr[b]} = {ruse(pc, a)}`
			elseif name == "newtable" then
				if not recordSkip[pc] and not fusedNewtableSkip[pc] then
					lines[#lines + 1] = if b == 0 then `{ra} = \{\}` else `{ra} = L_create({b})`
				end
			elseif name == "duptable" then
				lines[#lines + 1] = `{ra} = {tableLiteral(constants[aux] :: { [string]: Vm.ScalarConstant })}`
			elseif name == "gettable" then
				lines[#lines + 1] = `{ra} = {ruse(pc, b)}[{ruse(pc, c)}]`
			elseif name == "settable" then
				lines[#lines + 1] = `{ruse(pc, b)}[{ruse(pc, c)}] = {ruse(pc, a)}`
			elseif name == "gettablek" or name == "gettablekx" then
				local key = constants[if name == "gettablek" then c else aux]
				if foldedAt[pc] then
					calleeOf[foldedAt[pc]] = fieldExpr(reg(b), key)
				else
					lines[#lines + 1] = `{ra} = {fieldExpr(ruse(pc, b), key)}`
				end
			elseif name == "settablek" or name == "settablekx" then
				local key = constants[if name == "settablek" then c else aux]
				if recordEmit[pc] then
					local rec = recordEmit[pc]
					local parts = {}
					for _, f in rec.fields do
						parts[#parts + 1] = if isIdentifier(f.key) then `{f.key} = {f.expr}` else `[{literal(f.key)}] = {f.expr}`
					end
					local tr = rec.targetReg
					if pc + 1 <= last and OP_NAME[ops[pc + 1]] == "return" and insB[pc + 1] == 2 and insA[pc + 1] == tr and not boxed[tr] and not captured[tr] then
						lines[#lines + 1] = `do return \{ {table.concat(parts, ", ")} \} end`
						setExit({ kind = "return" })
						inlineSkip[pc + 1] = true
					else
						lines[#lines + 1] = `{reg(tr)} = \{ {table.concat(parts, ", ")} \}`
					end
				elseif recordSkip[pc] then
					local saveName = recordSave[pc]
					if saveName then
						lines[#lines + 1] = `local {saveName} = {ra}`
					end
				else
					lines[#lines + 1] = `{fieldExpr(ruse(pc, b), key)} = {ruse(pc, a)}`
				end
			elseif name == "gettablen" then
				lines[#lines + 1] = `{ra} = {ruse(pc, b)}[{c}]`
			elseif name == "settablen" then
				lines[#lines + 1] = `{ruse(pc, b)}[{c}] = {ruse(pc, a)}`
			elseif name == "getimport" or name == "getimportx" then
				local expr = fieldExpr(globalExpr(constants[b]), constants[if name == "getimport" then c else aux])
				if foldedAt[pc] then
					calleeOf[foldedAt[pc]] = expr
				elseif bindAt[pc] then
					local local_ = fresh("L_b")
					lines[#lines + 1] = `local {local_} = {expr}`
					calleeOf[bindAt[pc]] = local_
				else
					lines[#lines + 1] = `{ra} = {expr}`
					if (localImport[a] or shadowImport[a] == pc) and block == 1 then
						unwrappedImports[#lines] = `local R{p}_{a} = {expr}`
					end
				end
			elseif name == "getimport3" then
				local expr = fieldExpr(fieldExpr(globalExpr(constants[b]), constants[c]), constants[aux])
				if foldedAt[pc] then
					calleeOf[foldedAt[pc]] = expr
				elseif bindAt[pc] then
					local local_ = fresh("L_b")
					lines[#lines + 1] = `local {local_} = {expr}`
					calleeOf[bindAt[pc]] = local_
				else
					lines[#lines + 1] = `{ra} = {expr}`
					if (localImport[a] or shadowImport[a] == pc) and block == 1 then
						unwrappedImports[#lines] = `local R{p}_{a} = {expr}`
					end
				end
			elseif name == "self" or name == "selfx" then
				local key = constants[if name == "self" then c else aux]
				if foldedAt[pc] then
					methodOf[foldedAt[pc]] = `{reg(b)}:{key}`
				else
					lines[#lines + 1] = `do local O = {reg(b)}; {reg(a + 1)} = O; {ra} = {fieldExpr("O", key)} end`
				end
			elseif name == "setlist" then
				local values = if c == 0 then open(b) else regsAt(pc, b, b + c - 2)
				if fusedTable[pc] then
					if pc + 1 <= last and OP_NAME[ops[pc + 1]] == "return" and insB[pc + 1] == 2 and insA[pc + 1] == a and not boxed[a] and not captured[a] then
						lines[#lines + 1] = `do return \{ {values} \} end`
						setExit({ kind = "return" })
						inlineSkip[pc + 1] = true
					else
						lines[#lines + 1] = `{ra} = \{ {values} \}`
					end
				elseif c ~= 0 then
					for i = 0, c - 2 do lines[#lines + 1] = `{ra}[{aux + i}] = {reg(b + i)}` end
				elseif values ~= "" then
					lines[#lines + 1] = `do local V = \{ {values} \}; local T = {ra}; for i = 1, #V do T[{aux} + i - 1] = V[i] end end`
				end
			elseif BINARY[name] then
				lines[#lines + 1] = `{ra} = {ruse(pc, b)} {BINARY[name]} {ruse(pc, c)}`
			elseif BINARY_K[name] then
				lines[#lines + 1] = `{ra} = {ruse(pc, b)} {BINARY_K[name]} {k(c)}`
			elseif name == "subrk" then
				lines[#lines + 1] = `{ra} = {k(b)} - {ruse(pc, c)}`
			elseif name == "divrk" then
				lines[#lines + 1] = `{ra} = {k(b)} / {ruse(pc, c)}`
			elseif name == "muladdnumk" then
				lines[#lines + 1] = `{ra} = {ra} + {reg(b)} * {k(c)}`
			elseif name == "muladd" then
				lines[#lines + 1] = `{ra} = {reg(aux)} + {reg(b)} * {reg(c)}`
			elseif name == "mulsub" then
				lines[#lines + 1] = `{ra} = {reg(aux)} - {reg(b)} * {reg(c)}`
			elseif name == "gettable2" then
				lines[#lines + 1] = `{ra} = {reg(b)}[{reg(c)}][{reg(aux)}]`
			elseif name == "gettablek2" then
				lines[#lines + 1] = `{ra} = {fieldExpr(fieldExpr(reg(b), constants[c]), constants[aux])}`
			elseif name == "gettablen2" then
				lines[#lines + 1] = `{ra} = {reg(b)}[{c}][{aux}]`
			elseif name == "addk_gettable" then
				lines[#lines + 1] = `{ra} = {reg(b)}[{reg(c)} + {k(aux)}]`
			elseif name == "gettable_settable" then
				lines[#lines + 1] = `{ra}[{reg(b)}] = {reg(c)}[{reg(aux)}]`
			elseif name == "getupval_gettablek" then
				lines[#lines + 1] = `{ra} = {fieldExpr(upvalExpr[b], constants[c])}`
			elseif name == "getupval_move" then
				if not upvalFolded[pc] then lines[#lines + 1] = `{ra} = {upvalExpr[b]}` end
				lines[#lines + 1] = `{reg(c)} = {reg(aux)}`
			elseif name == "add_gettable" then
				lines[#lines + 1] = `{ra} = {reg(b)} + {reg(c)}[{reg(aux)}]`
			elseif name == "mul_gettable" then
				lines[#lines + 1] = `{ra} = {reg(b)} * {reg(c)}[{reg(aux)}]`
			elseif name == "add_gettablek" then
				lines[#lines + 1] = `{ra} = {reg(b)} + {fieldExpr(reg(c), constants[aux])}`
			elseif name == "sub_gettablek" then
				lines[#lines + 1] = `{ra} = {reg(b)} - {fieldExpr(reg(c), constants[aux])}`
			elseif name == "mul_gettablek" then
				lines[#lines + 1] = `{ra} = {reg(b)} * {fieldExpr(reg(c), constants[aux])}`
			elseif name == "gettablek_mul" then
				lines[#lines + 1] = `{ra} = {fieldExpr(reg(b), constants[aux])} * {reg(c)}`
			elseif name == "move2" then
				lines[#lines + 1] = `{ra} = {reg(b)}`
				lines[#lines + 1] = `{reg(c)} = {reg(aux)}`
			elseif name == "getimport_call1" then
				lines[#lines + 1] = `{ra} = {fieldExpr(globalExpr(constants[b]), constants[aux])}({reg(c)})`
			elseif name == "getimport_call2" then
				lines[#lines + 1] = `{ra} = {fieldExpr(globalExpr(constants[b]), constants[c])}({reg(a + 1)}, {reg(a + 2)})`
			elseif name == "add_settablek" then
				lines[#lines + 1] = `{fieldExpr(ra, constants[aux])} = {reg(b)} + {reg(c)}`
			elseif name == "gettable_jlt" then
				cond(pc, `{ra} < {reg(b)}[{reg(c)}]`, false)
			elseif name == "add_gettable2" then
				lines[#lines + 1] = `{ra} = {ra} + {reg(b)}[{reg(c)}][{reg(aux)}]`
			elseif name == "mul_gettablek2" then
				lines[#lines + 1] = `{ra} = {fieldExpr(reg(b), constants[aux])} * {fieldExpr(reg(c), constants[aux])}`
			elseif name == "sub_gettablek2" then
				lines[#lines + 1] = `{ra} = {fieldExpr(reg(b), constants[aux])} - {fieldExpr(reg(c), constants[aux])}`
			elseif name == "add_gettablek2" then
				lines[#lines + 1] = `{ra} = {fieldExpr(reg(b), constants[aux])} + {fieldExpr(reg(c), constants[aux])}`
			elseif name == "mulsub_settable" then
				lines[#lines + 1] = `{ra}[{reg(b)}] = {ra}[{reg(b)}] - {reg(c)} * {reg(aux)}[{reg(b)}]`
			elseif name == "loadv2" then
				lines[#lines + 1] = `{ra} = {k(b)}`
				lines[#lines + 1] = `{reg(c)} = {k(aux)}`
			elseif name == "getupval_move2" then
				if not upvalFolded[pc] then lines[#lines + 1] = `{ra} = {upvalExpr[b]}` end
				lines[#lines + 1] = `{reg(a + 1)} = {reg(c)}`
				lines[#lines + 1] = `{reg(a + 2)} = {reg(aux)}`
			elseif name == "getupval_move_load" then
				if not upvalFolded[pc] then lines[#lines + 1] = `{ra} = {upvalExpr[b]}` end
				lines[#lines + 1] = `{reg(a + 1)} = {reg(c)}`
				lines[#lines + 1] = `{reg(a + 2)} = {k(aux)}`
			elseif name == "move3" then
				lines[#lines + 1] = `{ra} = {reg(b)}`
				lines[#lines + 1] = `{reg(a + 1)} = {reg(c)}`
				lines[#lines + 1] = `{reg(a + 2)} = {reg(aux)}`
			elseif name == "subk_move" then
				lines[#lines + 1] = `{ra} = {reg(b)} - {k(aux)}`
				lines[#lines + 1] = `{reg(a + 1)} = {reg(c)}`
			elseif name == "subk_callself1" then
				lines[#lines + 1] = `{reg(a + 1)} = {reg(b)} - {k(c)}`
				lines[#lines + 1] = `{ra} = {selfName}({reg(a + 1)})`
			elseif name == "muladdk" then
				lines[#lines + 1] = `{ra} = {reg(b)} * {k(aux)} + {reg(c)}`
			elseif name == "mulk_addk" then
				lines[#lines + 1] = `{ra} = {reg(b)} * {k(c)} + {k(aux)}`
			elseif name == "add3" then
				lines[#lines + 1] = `{ra} = {reg(b)} + {reg(c)} + {reg(aux)}`
			elseif name == "mul3" then
				lines[#lines + 1] = `{ra} = {reg(b)} * {reg(c)} * {reg(aux)}`
			elseif name == "gettable_jeqk" then
				cond(pc, `{ra}[{reg(b)}] == {k(c)}`, false)
			elseif name == "addk_jump" then
				lines[#lines + 1] = `{ra} = {reg(b)} + {k(c)}`
				setExit({ kind = "goto", to = blockAt(target(pc)) })
			elseif name == "mul_settable" then
				lines[#lines + 1] = `{ra}[{reg(b)}] = {reg(c)} * {reg(aux)}`
			elseif name == "sub_settable" then
				lines[#lines + 1] = `{ra}[{reg(b)}] = {reg(c)} - {reg(aux)}`
			elseif name == "gettablek_pair" then
				lines[#lines + 1] = `{ra} = {fieldExpr(reg(b), constants[c])}`
				lines[#lines + 1] = `{reg(a + 1)} = {fieldExpr(reg(b), constants[aux])}`
			elseif name == "neg" then
				lines[#lines + 1] = `{ra} = -{ruse(pc, b)}`
			elseif name == "not" then
				lines[#lines + 1] = `{ra} = not {ruse(pc, b)}`
			elseif name == "len" then
				lines[#lines + 1] = `{ra} = #{ruse(pc, b)}`
			elseif name == "concat" then
				local parts = {}
				for i = b, c do parts[#parts + 1] = reg(i) end
				lines[#lines + 1] = `{ra} = {table.concat(parts, " .. ")}`
			elseif name == "call" or name == "callinternal" then
				local method = methodOf[pc]
				if method then
					local rest = if b == 0 then open(a + 2) else regsAt(pc, a + 2, a + b - 1)
					results(a, c, `{method}({rest})`, pc)
				else
					results(a, c, `{calleeOf[pc] or ra}({argsAt(pc, a, b)})`, pc)
				end
			elseif name == "callself" then
				results(a, c, `{selfName}({argsAt(pc, a, b)})`, pc)
			elseif name == "callnative0" or name == "callnative1" or name == "callnative2" or name == "callnative3" then
				local n = tonumber(string_sub(name, 11)) :: number
				results(a, c, `{calleeOf[pc] or ra}({regsAt(pc, a + 1, a + n)})`, pc)
			elseif name == "tailcall" then
				local method = methodOf[pc]
				if method then
					lines[#lines + 1] = `do return {method}({if b == 0 then open(a + 2) else regsAt(pc, a + 2, a + b - 1)}) end`
				else
					lines[#lines + 1] = `do return {calleeOf[pc] or ra}({argsAt(pc, a, b)}) end`
				end
				setExit({ kind = "return" })
			elseif name == "tailself" then
				lines[#lines + 1] = `do return {selfName}({argsAt(pc, a, b)}) end`
				setExit({ kind = "return" })
			elseif name == "return" then
				local values = if b == 0 then open(a) else regsAt(pc, a, a + b - 2)
				lines[#lines + 1] = if values == "" then "do return end" else `do return {values} end`
				setExit({ kind = "return" })
			elseif name == "newvararg" then
				if b == 0 and consumedNext(pc) then
					mtExpr = "..."
					mtBase = a
				elseif b == 0 then
					lines[#lines + 1] = "MT = L_pack(...)"
					mtBase = a
				elseif b > 1 then
					lines[#lines + 1] = `{regs(a, a + b - 2)} = ...`
				end
			elseif name == "closure" then
				local child = module.protos[c]
				local childUpvals: { string } = {}
				local childUpvalImm: { boolean } = {}
				local childUpvalType: { string? } = {}
				local childUpvalRet: { string? } = {}
				local text = { "do" }
				for i, desc in child.upvals do
					if desc.kind ~= 0 then
						childUpvals[i] = upvalExpr[desc.index + 1]
						childUpvalImm[i] = upvalImm[desc.index + 1] == true
						childUpvalType[i] = upvalType[desc.index + 1]
						childUpvalRet[i] = upvalRet[desc.index + 1]
					elseif boxed[desc.index] then
						local box = fresh("B")
						text[#text + 1] = `local {box} = C{p}_{desc.index}`
						childUpvals[i] = `{box}[1]`
						childUpvalImm[i] = false
					else
						local r = desc.index
						childUpvals[i] = reg(r)
						local isImm = not upvalMutated[r] and (
							(r <= proto.numparams and writes[r] == nil)
							or (not entryLooped and writer[r] ~= nil and writer[r] <= entryEnd and writer[r] < pc)
						)
						childUpvalImm[i] = isImm
						local ps = pstrs
						local ptype = if r <= proto.numparams and ps ~= nil then ps[r] else nil
						childUpvalType[i] = regEmitType[r] or ptype
						if isImm and regRet[r] ~= nil then
							childUpvalRet[i] = regRet[r]
						end
					end
				end
				local childSelf = fresh("F")
				local literalLines: { string } = {}
				emitFunction(module, c, childUpvals, childUpvalImm, childUpvalType, childUpvalRet, mutatedUpvals, childSelf, literalLines, emitMeta)
				local literalText = table_concat(literalLines, "\n")
				local meta = emitMeta
				local metaProtos = if meta ~= nil then meta.protos else nil
				local childMeta = if metaProtos ~= nil then metaProtos[c] else nil
				local isNativeMod = meta ~= nil and meta.nativeModule == true
				local nativeAttr = if childMeta ~= nil and childMeta.isNative and not isNativeMod
					then "@native\n"
					else ""
				local usesSelf = string_find(literalText, `%f[%w_]{childSelf}%f[^%w_]`) ~= nil
				if #text == 1 and not usesSelf and nativeAttr == "" then
					lines[#lines + 1] = `{ra} = {literalText}`
				else
					local wrapped = { table_unpack(text) }
					wrapped[#wrapped + 1] = nativeAttr .. "local " .. string_gsub(literalText, "^function", "function " .. childSelf, 1)
					wrapped[#wrapped + 1] = `{ra} = {childSelf}`
					wrapped[#wrapped + 1] = "end"
					lines[#lines + 1] = table_concat(wrapped, "\n")
				end
				if (localFunction[a] or shadowFunction[a] == pc) and block == 1 then
					local direct = {}
					for i = 2, #text do direct[#direct + 1] = text[i] end
					local renamed = string_gsub(literalText, `%f[%w_]{childSelf}%f[^%w_]`, `R{p}_{a}`)
					direct[#direct + 1] = nativeAttr .. "local " .. string_gsub(renamed, "^function", `function R{p}_{a}`, 1)
					unwrappedClosures[#lines] = table_concat(direct, "\n")
				end
			elseif name == "closeupvals" then
				for _, i in boxedList do
					if i >= a then lines[#lines + 1] = `C{p}_{i} = \{ C{p}_{i}[1] \}` end
				end
			elseif name == "jump" then
				if insJump[pc] ~= 0 then
					setExit({ kind = "goto", to = blockAt(target(pc)) })
				end
			elseif name == "jumpif" then
				cond(pc, ruse(pc, a), true)
			elseif name == "jumpifnot" then
				cond(pc, `not {ruse(pc, a)}`, true)
			elseif BRANCH_OPS[name] then
				cond(pc, `{ruse(pc, b)} {BRANCH_OPS[name]} {ruse(pc, c)}`, false)
			elseif BRANCH_K_OPS[name] then
				cond(pc, `{ruse(pc, b)} {BRANCH_K_OPS[name]} {k(c)}`, false)
			elseif name == "forprep1" then
				local initExpr, limitExpr = ruse(pc, a), ruse(pc, a + 1)
				setExit({ kind = "goto", to = blockAt(target(pc)), prep = { kind = "num", a = a, range = `{initExpr}, {limitExpr}`, lines = {
					`do local I, L = L_tonumber({initExpr}), L_tonumber({limitExpr}); if I == nil then L_error("'for' initial value must be a number", 0) end; if L == nil then L_error("'for' limit must be a number", 0) end; {ra} = I - 1; {reg(a + 1)} = L end`,
				} } })
			elseif name == "forloop1" then
				cond(pc, `I <= {reg(a + 1)}`, true, { `local I = {ra} + 1` }, { `{ra} = I`, `{reg(a + 2)} = I` }, { kind = "num", a = a, nvars = 1 })
			elseif name == "forprep" then
				local initExpr, limitExpr, stepExpr = ruse(pc, a), ruse(pc, a + 1), ruse(pc, a + 2)
				setExit({ kind = "goto", to = blockAt(target(pc)), prep = { kind = "step", a = a, range = `{initExpr}, {limitExpr}, {stepExpr}`, lines = {
					`do local I, L, T = L_tonumber({initExpr}), L_tonumber({limitExpr}), L_tonumber({stepExpr}); if I == nil then L_error("'for' initial value must be a number", 0) end; if L == nil then L_error("'for' limit must be a number", 0) end; if T == nil then L_error("'for' step must be a number", 0) end; {ra} = I - T; {reg(a + 1)} = L; {reg(a + 2)} = T end`,
				} } })
			elseif name == "forloop" then
				cond(pc, `(if T >= 0 then I <= {reg(a + 1)} else I >= {reg(a + 1)})`, true,
					{ `local T = {reg(a + 2)}`, `local I = {ra} + T` }, { `{ra} = I`, `{reg(a + 3)} = I` },
					{ kind = "step", a = a, nvars = 1 })
			elseif name == "forgprep" then
				setExit({ kind = "goto", to = blockAt(target(pc)), prep = { kind = "gen", a = a, lines = {
					`{regs(a, a + 2)} = L_forgprep({regs(a, a + 2)})`,
				} } })
			elseif name == "forgloop" or name == "forgloop1" or name == "forgloop2" then
				local nvars = if name == "forgloop1" then 1 elseif name == "forgloop2" then 2 else aux
				local names = {}
				for i = 1, nvars do names[i] = `V{i}` end
				local assigns = { `{reg(a + 2)} = V1` }
				for i = 1, nvars do assigns[#assigns + 1] = `{reg(a + 2 + i)} = V{i}` end
				cond(pc, "V1 ~= nil", true, { `local {table.concat(names, ", ")} = {ra}({reg(a + 1)}, {reg(a + 2)})` }, assigns,
					{ kind = "gen", a = a, nvars = nvars })
			elseif name == "fastcall1" then
				local root = Constants.BUILTIN_ROOT[c]
				local field = Constants.BUILTIN_FIELD[c]
				local callee = if root == "" then globalExpr(field) else fieldExpr(globalExpr(root), field)
				lines[#lines + 1] = `{ra} = {callee}({reg(b)})`
			elseif name == "fastcall2" then
				local root = Constants.BUILTIN_ROOT[aux]
				local field = Constants.BUILTIN_FIELD[aux]
				local callee = if root == "" then globalExpr(field) else fieldExpr(globalExpr(root), field)
				lines[#lines + 1] = `{ra} = {callee}({reg(b)}, {reg(c)})`
			elseif name == "fastcall2k" then
				local root = Constants.BUILTIN_ROOT[aux]
				local field = Constants.BUILTIN_FIELD[aux]
				local callee = if root == "" then globalExpr(field) else fieldExpr(globalExpr(root), field)
				lines[#lines + 1] = `{ra} = {callee}({reg(b)}, {k(c)})`
			elseif name == "fastcall3" then
				local root = Constants.BUILTIN_ROOT[c]
				local field = Constants.BUILTIN_FIELD[c]
				local callee = if root == "" then globalExpr(field) else fieldExpr(globalExpr(root), field)
				if aux == 4 then
					lines[#lines + 1] = `{regs(a, a + 3)} = {callee}({reg(b)}, {reg(b + 1)}, {reg(b + 2)})`
				else
					lines[#lines + 1] = `{ra} = {callee}({reg(b)}, {reg(b + 1)}, {reg(b + 2)})`
				end
			elseif name == "fastcall_void2" then
				local root = Constants.BUILTIN_ROOT[c]
				local field = Constants.BUILTIN_FIELD[c]
				local callee = if root == "" then globalExpr(field) else fieldExpr(globalExpr(root), field)
				lines[#lines + 1] = `{callee}({ra}, {reg(b)})`
			elseif name == "fastcall_void3" then
				local root = Constants.BUILTIN_ROOT[b]
				local field = Constants.BUILTIN_FIELD[b]
				local callee = if root == "" then globalExpr(field) else fieldExpr(globalExpr(root), field)
				lines[#lines + 1] = `{callee}({ra}, {reg(a + 1)}, {reg(a + 2)})`
			elseif name == "for_sum_table" then
				local step = if aux == 2 then `, {reg(a + 2)}` else ""
				lines[#lines + 1] = `for I = {ra}, {reg(a + 1)}{step} do {reg(b)} = {reg(b)} + {reg(c)}[I] end`
			elseif name == "for_fill_const" then
				local step = if aux == 2 then `, {reg(a + 2)}` else ""
				lines[#lines + 1] = `for I = {ra}, {reg(a + 1)}{step} do {reg(b)}[I] = {k(c)} end`
			elseif name == "for_fill_reg" then
				local step = if aux == 2 then `, {reg(a + 2)}` else ""
				lines[#lines + 1] = `for I = {ra}, {reg(a + 1)}{step} do {reg(b)}[I] = {reg(c)} end`
			elseif name == "for_copy_table" then
				local step = if aux == 2 then `, {reg(a + 2)}` else ""
				lines[#lines + 1] = `for I = {ra}, {reg(a + 1)}{step} do {reg(b)}[I] = {reg(c)}[I] end`
			elseif name == "for_vec_dot" then
				lines[#lines + 1] = `for I = {ra}, {reg(a + 1)} do {reg(b)} = {reg(b)} + {reg(c)}[I] * {reg(aux)}[I] end`
			elseif name == "for_mulsub_settable" then
				lines[#lines + 1] = `for I = {ra}, {reg(a + 1)} do {reg(b)}[I] = {reg(b)}[I] - {reg(c)} * {reg(aux)}[I] end`
			elseif name == "for_mul_settable" or name == "for_sub_settable" then
				local v2 = bit32_band(aux, 255) + 1
				local stepKind = bit32_rshift(aux, 8)
				local step = if stepKind == 2 then `, {reg(a + 2)}` else ""
				local opSym = if name == "for_mul_settable" then "*" else "-"
				lines[#lines + 1] = `for I = {ra}, {reg(a + 1)}{step} do {reg(b)}[I] = {reg(c)} {opSym} {reg(v2)} end`
			elseif name == "for_matmul_dot" then
				local matA = bit32_band(aux, 255) + 1
				local idxI = bit32_extract(aux, 8, 8) + 1
				local matB = bit32_extract(aux, 16, 8) + 1
				local idxJ = bit32_extract(aux, 24, 8) + 1
				lines[#lines + 1] = `for I = {ra}, {reg(a + 1)} do {reg(b)} = {reg(b)} + {reg(matA)}[{reg(idxI)}][I] * {reg(matB)}[I][{reg(idxJ)}] end`
			else
				error(`Lamia emit: unsupported opcode {name}`)
			end
		end
		blockLines[block] = lines
		blockExit[block] = if exit ~= nil then exit else ({ kind = "goto", to = blockAt(last + 1) } :: Exit)
	end
	for block = 1, blockCount do emitBlock(block) end
	blockLines[endBlock] = { "do return end" }
	blockExit[endBlock] = { kind = "return" }

	local forwarded: { [number]: boolean } = {}
	local function resolveForward(targetBlock: number): number
		local cur = targetBlock
		local hops = 0
		while cur ~= 1 and cur ~= endBlock and hops <= blockCount do
			local e = blockExit[cur]
			if #blockLines[cur] == 0 and e.kind == "goto" and e.prep == nil and e.to ~= nil and e.to ~= cur then
				forwarded[cur] = true
				cur = e.to
				hops += 1
			else
				break
			end
		end
		return cur
	end
	for block = 1, blockCount do
		local exit = blockExit[block]
		if exit.kind == "goto" and exit.to ~= nil then
			exit.to = resolveForward(exit.to)
		elseif exit.kind == "cond" then
			if exit.yes ~= nil then exit.yes = resolveForward(exit.yes) end
			if exit.no ~= nil then exit.no = resolveForward(exit.no) end
		end
	end

	local reachable: { [number]: boolean } = { [1] = true }
	do
		local stack = { 1 }
		while #stack > 0 do
			local b = stack[#stack]
			stack[#stack] = nil
			local exit = blockExit[b]
			if exit.kind == "goto" then
				local to = exit.to
				if to ~= nil and not reachable[to] then reachable[to] = true; stack[#stack + 1] = to end
			elseif exit.kind == "cond" then
				local y, n = exit.yes, exit.no
				if y ~= nil and not reachable[y] then reachable[y] = true; stack[#stack + 1] = y end
				if n ~= nil and not reachable[n] then reachable[n] = true; stack[#stack + 1] = n end
			end
		end
	end
	local preds: { [number]: number } = {}
	local function edge(from: number, to: number?)
		if to ~= nil and to ~= from then preds[to] = (preds[to] or 0) + 1 end
	end
	for block = 1, endBlock do
		if reachable[block] then
			local exit = blockExit[block]
			if exit.kind == "goto" then edge(block, exit.to)
			elseif exit.kind == "cond" then edge(block, exit.yes); edge(block, exit.no) end
		end
	end
	local backEdges: { [number]: number } = {}
	local function extPreds(block: number): number
		return (preds[block] or 0) - (backEdges[block] or 0)
	end
	local function isTinyReturn(block: number): boolean
		if block == 1 or block == endBlock then return false end
		if blockExit[block].kind ~= "return" then return false end
		local lines = blockLines[block]
		if #lines > 2 then return false end
		for _, line in lines do
			if string_find(line, "function", 1, true) then return false end
		end
		return true
	end
	local function inlined(block: number): boolean
		return block ~= 1 and (extPreds(block) == 1 or isTinyReturn(block))
	end

	type Loop = { test: number, bodyStart: number, after: number }
	type WhileLoop = { after: number? }
	local native: { [number]: Loop } = {}
	local diamond: { [number]: number } = {}
	local whileLoop: { [number]: WhileLoop } = {}
	local whileMembers: { [number]: { [number]: boolean } } = {}
	local follows: { [number]: boolean } = {}
	local followOwner: { [number]: number } = {}
	local consumed: { [number]: boolean } = {}
	local function placed(b: number): boolean
		return inlined(b) or follows[b] == true
	end
	-- Structuring region: stops at outer follow joins owned by another block to avoid duplicating dispatch targets.
	local function region(start: number, stops: { [number]: boolean }): ({ [number]: number }?, { [number]: boolean })
		local outside: { [number]: number } = {}
		local seen: { [number]: boolean } = {}
		local ok = true
		local function reach(from: number, t: number)
			if t == from then return end
			if stops[t] or (not inlined(t) and followOwner[t] ~= from) then
				outside[t] = (outside[t] or 0) + 1
			elseif not seen[t] then
				seen[t] = true
				local wloop = whileLoop[t]
				if wloop then
					if wloop.after ~= nil then reach(t, wloop.after) end
					return
				end
				local loop = native[t]
				if loop then
					reach(t, loop.after)
					return
				end
				local join = diamond[t]
				if join then
					reach(t, join)
					return
				end
				local e = blockExit[t]
				if e.kind == "goto" then
					reach(t, e.to :: number)
				elseif e.kind == "cond" then
					reach(t, e.yes :: number)
					reach(t, e.no :: number)
				end
			end
		end
		local function enter(t: number)
			if stops[t] or not inlined(t) then
				outside[t] = (outside[t] or 0) + 1
			else
				reach(-1, t)
			end
		end
		enter(start)
		return if ok then outside else nil, seen
	end
	local function whileBody(header: number): ({ [number]: number }, { [number]: boolean })
		local outside: { [number]: number } = {}
		local seen: { [number]: boolean } = { [header] = true }
		local function reach(from: number, t: number)
			if t == header then
				outside[header] = (outside[header] or 0) + 1
				return
			end
			if t == from then return end
			if not inlined(t) and followOwner[t] ~= from then
				outside[t] = (outside[t] or 0) + 1
			elseif not seen[t] then
				seen[t] = true
				local wloop = whileLoop[t]
				if wloop then
					if wloop.after ~= nil then reach(t, wloop.after) end
					return
				end
				local loop = native[t]
				if loop then
					reach(t, loop.after)
					return
				end
				local join = diamond[t]
				if join then
					reach(t, join)
					return
				end
				local e = blockExit[t]
				if e.kind == "goto" then
					reach(t, e.to :: number)
				elseif e.kind == "cond" then
					reach(t, e.yes :: number)
					reach(t, e.no :: number)
				end
			end
		end
		local loop = native[header]
		if loop then
			reach(header, loop.after)
		elseif diamond[header] then
			reach(header, diamond[header])
		else
			local e = blockExit[header]
			if e.kind == "goto" then
				reach(header, e.to :: number)
			elseif e.kind == "cond" then
				reach(header, e.yes :: number)
				reach(header, e.no :: number)
			end
		end
		return outside, seen
	end
	local function loopShape(block: number): Loop?
		local exit = blockExit[block]
		local prep = exit.prep
		if exit.kind ~= "goto" or prep == nil then return nil end
		local test = exit.to :: number
		local testExit = blockExit[test]
		local loop = testExit.loop
		if #blockLines[test] ~= 0 or loop == nil or loop.kind ~= prep.kind or loop.a ~= prep.a or whileLoop[test] ~= nil then return nil end
		local bodyStart, after = testExit.yes :: number, testExit.no :: number
		return { test = test, bodyStart = bodyStart, after = after }
	end
	local changed = true
	while changed do
		changed = false
		for block = 1, blockCount do
			if not reachable[block] or consumed[block] then continue end
			if native[block] == nil then
				local shape = loopShape(block)
				if shape then
					local outside: { [number]: number }?, clean: boolean
					if shape.bodyStart == shape.test then
						outside, clean = {}, true
					else
						outside = region(shape.bodyStart, { [shape.test] = true, [shape.after] = true })
						clean = outside ~= nil
						if clean then
							for t in outside :: { [number]: number } do
								if t ~= shape.test and t ~= shape.after then clean = false end
							end
						end
					end
					if clean then
						native[block] = shape
						consumed[shape.test] = true
						local into = 1 + (if outside ~= nil then (outside[shape.after] or 0) else 0)
						if shape.after ~= 1 and shape.after ~= endBlock and into == extPreds(shape.after) and not inlined(shape.after)
							and not (whileMembers[shape.after] and whileMembers[shape.after][block])
							and not follows[shape.after] then
							follows[shape.after] = true
							followOwner[shape.after] = block
						end
						changed = true
					end
				end
			end
			local e = blockExit[block]
			if diamond[block] == nil and whileLoop[block] == nil and e.kind == "cond" and e.loop == nil and e.yes ~= block and e.no ~= block then
				local outYes, seenYes = region(e.yes :: number, {})
				local outNo, seenNo = region(e.no :: number, {})
				local disjoint = not seenYes[block] and not seenNo[block]
				for b in seenYes do
					if seenNo[b] then disjoint = false; break end
				end
				if outYes and outNo and disjoint then
					local join: number? = nil
					local joinCount = 0
					local single = true
					for _, branchOut in { outYes, outNo } do
						for t, n in branchOut do
							if join == nil or join == t then
								join = t
								joinCount += n
							else
								single = false
							end
						end
					end
					if single and join ~= nil and join ~= 1 and join ~= block and join ~= endBlock and not consumed[join]
						and not (whileMembers[join] and whileMembers[join][block])
						and joinCount == extPreds(join) and not inlined(join) and not follows[join] then
						diamond[block] = join
						follows[join] = true
						followOwner[join] = block
						changed = true
					end
				end
			end
		end
		if not changed then
			for block = 1, blockCount do
				if not reachable[block] or consumed[block] or placed(block) then continue end
				if whileLoop[block] == nil and blockExit[block].loop == nil
					and (block == 1 or extPreds(block) > 1) then
					local outside, members = whileBody(block)
					local backCount = outside[block] or 0
					if backCount >= 1 and (block == 1 or extPreds(block) > backCount) then
						local after: number? = nil
						local singleExit = true
						for t in outside do
							if t ~= block then
								if after == nil then
									after = t
								else
									singleExit = false
									break
								end
							end
						end
						if singleExit then
							whileLoop[block] = { after = after }
							whileMembers[block] = members
							backEdges[block] = (backEdges[block] or 0) + backCount
							if after ~= nil and after ~= 1 and after ~= endBlock and not consumed[after]
								and not (whileMembers[after] and whileMembers[after][block])
								and outside[after] == extPreds(after) and not inlined(after) and not follows[after] then
								follows[after] = true
								followOwner[after] = block
							end
							changed = true
							break
						end
					end
				end
			end
		end
	end

	local stateOf: { [number]: number } = {}
	local stateBlocks: { number } = {}
	for block = 1, endBlock do
		if reachable[block] and not placed(block) and not consumed[block] and (block == 1 or extPreds(block) > 0) then
			stateBlocks[#stateBlocks + 1] = block
			stateOf[block] = #stateBlocks
		end
	end
	local needsDispatch = #stateBlocks > 1
	if needsDispatch then
		table_clear(localFunction)
		table_clear(localImport)
	else
		for index, text in unwrappedClosures do blockLines[1][index] = text end
		for index, text in unwrappedImports do blockLines[1][index] = text end
	end

	local body: { string } = {}
	local function emit(indent: string, line: string)
		body[#body + 1] = indent .. line
	end
	local emitFrom: (block: number, indent: string, atLoopTail: boolean?) -> ()
	local loopState: number? = nil
	local loopUsed = false
	local forTest: number? = nil
	local forExit: number? = nil
	local joinTarget: number? = nil
	local function transfer(from: number, to: number, indent: string, atLoopTail: boolean?)
		if to == forTest then
			if not atLoopTail then emit(indent, "continue") end
		elseif to == forExit then
			emit(indent, "break")
		elseif to == joinTarget then
		elseif inlined(to) then
			emitFrom(to, indent, atLoopTail)
		elseif to == loopState then
			loopUsed = true
			if not atLoopTail then emit(indent, "continue") end
		elseif needsDispatch then
			emit(indent, `S = {stateOf[to]}`)
			if loopState ~= nil then emit(indent, "break") end
		else
			error(`Lamia emit: unexpected transfer without dispatch in proto {protoIndex} ({from} -> {to}, preds {preds[to]}, follows {follows[to]}, owner {followOwner[to]}, consumed {consumed[to]}, forExit {forExit}, join {joinTarget})`)
		end
	end
	local function emitLines(lines: { string }?, indent: string)
		if lines then for _, line in lines do emit(indent, line) end end
	end
	local function iteratorHeader(block: number, a: number): string?
		local lines = blockLines[block]
		local last = lines[#lines]
		if last == nil then return nil end
		local prefix = `{regs(a, a + 2)} = `
		if string_sub(last, 1, #prefix) ~= prefix then return nil end
		local call = string_sub(last, #prefix + 1)
		if string_match(call, "^pairs%(.*%)$") or string_match(call, "^ipairs%(.*%)$") then
			table_remove(lines)
			return call
		end
		return nil
	end
	local function emitNativeFor(block: number, loop: Loop, indent: string, atLoopTail: boolean?)
		local exit = blockExit[block]
		local prep = exit.prep :: ExitPrep
		local testExit = blockExit[loop.test]
		local nvars = (testExit.loop :: ExitLoop).nvars
		local a = prep.a
		local function direct(r: number): boolean
			return not captured[r] and not tableMode
		end
		if prep.kind == "num" or prep.kind == "step" then
			local visible = if prep.kind == "num" then a + 2 else a + 3
			local range = prep.range or (if prep.kind == "num" then `{reg(a)}, {reg(a + 1)}` else `{reg(a)}, {reg(a + 1)}, {reg(a + 2)}`)
			if direct(visible) then
				emit(indent, `for {reg(visible)} = {range} do`)
			else
				emit(indent, `for V1 = {range} do`)
				emit(indent .. "\t", `{reg(visible)} = V1`)
			end
		else
			local header = prep.header or `{regs(a, a + 2)}`
			local allDirect = true
			for i = 1, nvars do if not direct(a + 2 + i) then allDirect = false end end
			if allDirect then
				emit(indent, `for {regs(a + 3, a + 2 + nvars)} in {header} do`)
			else
				local names = {}
				for i = 1, nvars do names[i] = `V{i}` end
				emit(indent, `for {table.concat(names, ", ")} in {header} do`)
				for i = 1, nvars do emit(indent .. "\t", `{reg(a + 2 + i)} = V{i}`) end
			end
		end
		local savedTest, savedExit, savedJoin = forTest, forExit, joinTarget
		forTest, forExit, joinTarget = loop.test, loop.after, nil
		if loop.bodyStart ~= loop.test then
			emitFrom(loop.bodyStart, indent .. "\t", true)
			if string_match(body[#body], "^%s*continue$") then body[#body] = nil end
		end
		forTest, forExit, joinTarget = savedTest, savedExit, savedJoin
		emit(indent, "end")
		if followOwner[loop.after] == block then
			emitFrom(loop.after, indent, atLoopTail)
		else
			transfer(block, loop.after, indent, atLoopTail)
		end
	end
	local inWhile: { [number]: boolean } = {}
	function emitFrom(block: number, indent: string, atLoopTail: boolean?)
		local wloop = whileLoop[block]
		if wloop and not inWhile[block] then
			inWhile[block] = true
			emit(indent, "while true do")
			local savedTest, savedExit, savedJoin = forTest, forExit, joinTarget
			forTest, forExit, joinTarget = block, wloop.after, nil
			emitFrom(block, indent .. "\t", true)
			if string_match(body[#body], "^%s*continue$") then body[#body] = nil end
			forTest, forExit, joinTarget = savedTest, savedExit, savedJoin
			inWhile[block] = nil
			emit(indent, "end")
			if wloop.after ~= nil then
				if followOwner[wloop.after] == block then
					emitFrom(wloop.after, indent, atLoopTail)
				else
					transfer(block, wloop.after, indent, atLoopTail)
				end
			end
			return
		end
		local exit = blockExit[block]
		local loop = native[block]
		if loop then
			local prep = exit.prep :: ExitPrep
			if prep.kind == "gen" and not prep.headerChecked then
				prep.headerChecked = true
				prep.header = iteratorHeader(block, prep.a)
			end
			emitLines(blockLines[block], indent)
			emitNativeFor(block, loop, indent, atLoopTail)
			return
		end
		local selfLoop = not inWhile[block] and ((exit.kind == "goto" and exit.to == block)
			or (exit.kind == "cond" and (exit.yes == block or exit.no == block)))
		if not selfLoop then
			emitLines(blockLines[block], indent)
			if exit.kind == "goto" and exit.prep ~= nil then
				emitLines(exit.prep.lines, indent)
				transfer(block, exit.to :: number, indent, atLoopTail)
			elseif exit.kind == "goto" then
				transfer(block, exit.to :: number, indent, atLoopTail)
			elseif exit.kind == "cond" then
				local join = diamond[block]
				local scoped = exit.pre ~= nil
				local inner = if scoped then indent .. "\t" else indent
				if scoped then emit(indent, "do") end
				emitLines(exit.pre, inner)
				local savedJoin = joinTarget
				if join then joinTarget = join end
				local armTail = if join then false else atLoopTail
				emit(inner, `if {exit.cond} then`)
				emitLines(exit.yesPrefix, inner .. "\t")
				transfer(block, exit.yes :: number, inner .. "\t", armTail)
				local mark = #body
				emit(inner, "else")
				transfer(block, exit.no :: number, inner .. "\t", armTail)
				if #body == mark + 1 then body[#body] = nil end
				emit(inner, "end")
				joinTarget = savedJoin
				if scoped then emit(indent, "end") end
				if join and followOwner[join] == block then emitFrom(join, indent, atLoopTail) end
			end
			return
		end
		emit(indent, "while true do")
		emitLines(blockLines[block], indent .. "\t")
		if exit.kind == "goto" then
			emit(indent, "end")
			return
		end
		emitLines(exit.pre, indent .. "\t")
		local leave: number
		if exit.yes == block then
			emit(indent .. "\t", `if {exit.cond} then`)
			emitLines(exit.yesPrefix, indent .. "\t\t")
			emit(indent .. "\t", "else")
			emit(indent .. "\t\t", "break")
			emit(indent .. "\t", "end")
			leave = exit.no :: number
		else
			emit(indent .. "\t", `if {exit.cond} then`)
			emitLines(exit.yesPrefix, indent .. "\t\t")
			emit(indent .. "\t\t", "break")
			emit(indent .. "\t", "end")
			leave = exit.yes :: number
		end
		emit(indent, "end")
		transfer(block, leave, indent)
	end

	local function emitState(block: number, indent: string)
		local mark = #body
		loopState, loopUsed = block, false
		emitFrom(block, indent .. "\t")
		local looped = loopUsed
		loopState = nil
		if looped then
			table_insert(body, mark + 1, indent .. "while true do")
			emit(indent, "end")
		else
			for i = #body, mark + 1, -1 do body[i] = nil end
			emitFrom(block, indent)
		end
	end

	if needsDispatch then
		local function dispatch(lo: number, hi: number, indent: string)
			if lo == hi then
				emitState(stateBlocks[lo], indent)
				return
			end
			local mid = (lo + hi + 1) // 2
			emit(indent, `if S < {mid} then`)
			dispatch(lo, mid - 1, indent .. "\t")
			emit(indent, "else")
			dispatch(mid, hi, indent .. "\t")
			emit(indent, "end")
		end
		emit("", "local S = 1")
		emit("", "while true do")
		dispatch(1, #stateBlocks, "\t")
		emit("", "end")
	else
		emitState(1, "")
		if #body > 0 and body[#body] == "do return end" then body[#body] = nil end
	end
	local bodyText = table_concat(body, "\n")
	local function used(name: string): boolean
		return string_find(bodyText, `%f[%w_]{name}%f[^%w_]`) ~= nil
	end
	if tableMode then
		out[#out + 1] = `local RS{p} = L_create({maxstack})`
		for i = 1, proto.numparams do
			if not boxed[i] then out[#out + 1] = `RS{p}[{i}] = A{p}_{i}` end
		end
	else
		local locals = {}
		for i = proto.numparams + 1, maxstack do
			if not boxed[i] and not localFunction[i] and not localImport[i] and used(`R{p}_{i}`) then
				local ty = regEmitType[i]
				locals[#locals + 1] = if ty ~= nil then `R{p}_{i}: {ty}` else `R{p}_{i}`
			end
		end
		for first = 1, #locals, 50 do
			out[#out + 1] = `local {table.concat(locals, ", ", first, math.min(first + 49, #locals))}`
		end
	end
	for _, i in boxedList do
		out[#out + 1] = if i <= proto.numparams then `local C{p}_{i} = \{ A{p}_{i} \}` else `local C{p}_{i} = \{\}`
	end
	if used("MT") then out[#out + 1] = "local MT" end
	for _, line in body do out[#out + 1] = line end
	out[#out + 1] = "end"
end

local OPENERS: { [string]: boolean } = { ["function"] = true, ["do"] = true, ["then"] = true, ["repeat"] = true }
local CLOSERS: { [string]: boolean } = { ["end"] = true, ["until"] = true }
local function formatLuau(code: string): string
	local out: { string } = {}
	local depth = 0
	for line in string_gmatch(code .. "\n", "([^\n]*)\n") do
		local text = string_match(line, "^%s*(.-)%s*$") :: string
		local words = {}
		local lastSig: string? = nil
		local expressionIfs = 0
		local i, n = 1, #text
		while i <= n do
			local ch = string_sub(text, i, i)
			if ch == '"' or ch == "'" or ch == "`" then
				local j = i + 1
				while j <= n do
					local c = string_sub(text, j, j)
					if c == "\\" then j += 2 elseif c == ch then break else j += 1 end
				end
				i = j + 1
				lastSig = "literal"
			elseif ch == "-" and string_sub(text, i, i + 1) == "--" then
				break
			elseif string_match(ch, "[%a_]") then
				local first, last = string_find(text, "^[%a_][%w_]*", i)
				local word = string_sub(text, first :: number, last :: number)
				if word == "if" and not (lastSig == nil or lastSig == "do" or lastSig == "then" or lastSig == "else" or lastSig == ";") then
					expressionIfs += 1
				elseif word == "then" and expressionIfs > 0 then
					expressionIfs -= 1
				else
					words[#words + 1] = word
				end
				lastSig = word
				i = (last :: number) + 1
			else
				if not string_match(ch, "%s") then lastSig = ch end
				i += 1
			end
		end
		local lead = words[1]
		local outdent = lead ~= nil and (CLOSERS[lead] or lead == "else" or lead == "elseif")
		if text == "" then
			out[#out + 1] = ""
		else
			out[#out + 1] = string_rep("\t", math_max(0, if outdent then depth - 1 else depth)) .. text
		end
		for _, word in words do
			if OPENERS[word] then
				depth += 1
			elseif CLOSERS[word] or word == "elseif" then
				depth -= 1
			end
		end
	end
	if out[#out] == "" then out[#out] = nil end
	return table_concat(out, "\n")
end

function Emit.bytecode(bc: buffer, emitMeta: EmitMeta?): string
	local module = Vm.deserialize(bc)
	nameCounter = 0
	table_clear(globalNames)
	collided = false
	local out = {}
	local main = fresh("F")
	local mutatedUpvals = computeMutatedUpvals(module)
	local literalLines = {}
	emitFunction(module, module.mainId, {}, {}, {}, {}, mutatedUpvals, main, literalLines, emitMeta)
	literalLines[1] = "local " .. string_gsub(literalLines[1], "^function", "function " .. main, 1)
	out[#out + 1] = table_concat(literalLines, "\n")
	out[#out + 1] = `return {main}(...)`
	local bodyCode = table_concat(out, "\n")
	local prelude: { string } = {}
	if emitMeta ~= nil and emitMeta.nativeModule then
		prelude[#prelude + 1] = "--!native"
	end
	prelude[#prelude + 1] = "-- Emitted by Lamia."
	for _, part in PRELUDE_PARTS do
		if string_find(bodyCode, `%f[%w_]{part[1]}%f[^%w_]`) then prelude[#prelude + 1] = part[2] end
	end
	if string_find(bodyCode, "L_forgprep", 1, true) then prelude[#prelude + 1] = FORGPREP_HELPER end
	local code = table_concat(prelude, "\n") .. "\n" .. bodyCode
	return formatLuau(if collided then renameInternals(code) else code)
end

local function luauString(value: string): string
	local parts: { string } = {}
	parts[1] = '"'
	for i = 1, #value do
		local b = string_byte(value, i)
		if b == 34 then
			parts[i + 1] = '\\"'
		elseif b == 92 then
			parts[i + 1] = "\\\\"
		elseif b >= 32 and b <= 126 then
			parts[i + 1] = string_char(b)
		else
			parts[i + 1] = string_format("\\%03d", b)
		end
	end
	parts[#parts + 1] = '"'
	return table_concat(parts)
end

Emit.literal = literal
Emit.luauString = luauString
Emit.formatLuau = formatLuau

return Emit
