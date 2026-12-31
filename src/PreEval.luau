--!strict
--!native

local IR = require("./IR")
local ConstantPool = require("./ConstantPool")
local DeadStore = require("./DeadStore")

local bit32_arshift = bit32.arshift
local bit32_band = bit32.band
local bit32_bnot = bit32.bnot
local bit32_bor = bit32.bor
local bit32_btest = bit32.btest
local bit32_byteswap = bit32.byteswap
local bit32_bxor = bit32.bxor
local bit32_countlz = bit32.countlz
local bit32_countrz = bit32.countrz
local bit32_extract = bit32.extract
local bit32_lrotate = bit32.lrotate
local bit32_lshift = bit32.lshift
local bit32_replace = bit32.replace
local bit32_rrotate = bit32.rrotate
local bit32_rshift = bit32.rshift
local math_abs = math.abs
local math_acos = math.acos
local math_asin = math.asin
local math_atan = math.atan
local math_atan2 = math.atan2
local math_ceil = math.ceil
local math_clamp = math.clamp
local math_cos = math.cos
local math_cosh = math.cosh
local math_deg = math.deg
local math_exp = math.exp
local math_floor = math.floor
local math_fmod = math.fmod
local math_frexp = math.frexp
local math_ldexp = math.ldexp
local math_lerp = math.lerp
local math_log = math.log
local math_log10 = math.log10
local math_max = math.max
local math_min = math.min
local math_modf = math.modf
local math_noise = math.noise
local math_pow = math.pow
local math_rad = math.rad
local math_round = math.round
local math_sign = math.sign
local math_sin = math.sin
local math_sinh = math.sinh
local math_sqrt = math.sqrt
local math_tan = math.tan
local math_tanh = math.tanh
local next = next
local pcall = pcall
local rawequal = rawequal
local select = select
local string_byte = string.byte
local string_char = string.char
local string_find = string.find
local string_format = string.format
local string_len = string.len
local string_lower = string.lower
local string_match = string.match
local string_pack = string.pack
local string_packsize = string.packsize
local string_rep = string.rep
local string_reverse = string.reverse
local string_split = string.split
local string_sub = string.sub
local string_unpack = string.unpack
local string_upper = string.upper
local table_clear = table.clear
local table_concat = table.concat
local table_create = table.create
local table_find = table.find
local table_insert = table.insert
local table_maxn = table.maxn
local table_move = table.move
local table_pack = table.pack
local table_remove = table.remove
local table_sort = table.sort
local table_unpack = table.unpack
local tonumber = tonumber
local tostring = tostring
local utf8_char = utf8.char
local utf8_codepoint = utf8.codepoint
local utf8_len = utf8.len
local utf8_offset = utf8.offset

type Module = IR.Module
type Proto = IR.Proto
type Insn = IR.Insn
type Constant = IR.Constant
type ScalarConstant = IR.ScalarConstant
type TableTemplate = IR.TableTemplate
type TableTemplateEntry = IR.TableTemplateEntry

export type Result = {
	changed: boolean,
	modifiedProtos: { [number]: boolean },
	stepsExecuted: number,
	cutPc: number,
	finishedAtReturn: boolean,
	foldedUpvals: number,
	foldedGlobals: number,
	prunedProtos: number,
}

type GTable = {
	__gkind: "table",
	id: number,
	data: { [any]: any },
	mt: GTable?,
	frozen: boolean,
}

type GCell = {
	id: number,
	open: boolean,
	frame: Frame?,
	reg: number,
	val: any,
}

type GClosure = {
	__gkind: "closure",
	id: number,
	protoId: number,
	upvals: { GCell },
}

type GBuiltin = {
	__gkind: "builtin",
	root: string,
	field: string,
	fn: (...any) -> ...any,
}

type GBuiltinLib = {
	__gkind: "lib",
	root: string,
	fields: { [string]: any },
}

type GOpaque = {
	__gkind: "opaque",
	id: number,
}

type ResidualOp = {
	kind: "getglobal" | "getimport" | "gettablek" | "gettablen" | "gettable" | "call",
	dstId: number,
	a: any?,
	b: any?,
	args: { any }?,
	line: number,
}

type Frame = {
	protoId: number,
	proto: Proto,
	regs: { [number]: any },
	upvals: { GCell },
	openCells: { [number]: GCell },
	pc: number,
	top: number,
	varargs: { any },
	nvarargs: number,
}

local DEFAULT_MAX_STEPS = 50000
local DEFAULT_MAX_ENTRIES = 1024
local DEFAULT_MAX_TABLES = 96
local DEFAULT_MAX_OPS = 4096
local MAX_CALL_DEPTH = 48
local MAX_REG_LIMIT = 240
local MAX_PROTO_CLONES = 8
local MAX_RESIDUAL_OPS = 24

local PreEval = {}

local function isScalar(v: any): boolean
	local t = type(v)
	return t == "nil" or t == "boolean" or t == "number" or t == "string"
end

local function gKind(v: any): string?
	if type(v) == "table" then
		return (v :: any).__gkind
	end
	return nil
end

local function isGTable(v: any): boolean
	return type(v) == "table" and (v :: any).__gkind == "table"
end

local function isGClosure(v: any): boolean
	return type(v) == "table" and (v :: any).__gkind == "closure"
end

local function isGBuiltin(v: any): boolean
	return type(v) == "table" and (v :: any).__gkind == "builtin"
end

local function isGBuiltinLib(v: any): boolean
	return type(v) == "table" and (v :: any).__gkind == "lib"
end

local function isGOpaque(v: any): boolean
	return type(v) == "table" and (v :: any).__gkind == "opaque"
end

local function isScalarOrOpaque(v: any): boolean
	return isScalar(v) or isGOpaque(v)
end

local function isIntRange(v: any): boolean
	return type(v) == "number" and v == math_floor(v) and v >= -2147483648 and v <= 2147483647 and not (v == 0 and 1 / v < 0)
end

local function makeLoadScalar(pool: ConstantPool.Pool, reg: number, v: any, line: number): Insn
	if v == nil then
		return { op = "loadnil", a = reg, line = line }
	elseif type(v) == "boolean" then
		return { op = "loadbool", a = reg, b = if v then 1 else 0, c = 0, line = line }
	elseif isIntRange(v) and (v :: number) >= 0 and (v :: number) <= 255 then
		return { op = "loadn", a = reg, c = v :: number, line = line }
	end
	local kIdx = ConstantPool.intern(pool, v :: ScalarConstant)
	return { op = "loadk", a = reg, aux = kIdx, line = line }
end

local function isPureScalarValue(v: any): boolean
	local t = type(v)
	return t == "nil" or t == "boolean" or t == "number" or t == "string"
end

-- Build pure stdlib tables and builtins; anything impure (random, os, print, tostring(tbl)) aborts cleanly.
local function buildPureEnv(
	newGTable: () -> GTable,
	addEntries: (number) -> (),
	abort: () -> never
): { [string]: any }
	local function mkFn(root: string, field: string, fn: (...any) -> ...any): GBuiltin
		return { __gkind = "builtin", root = root, field = field, fn = fn }
	end

	local function wrapPureHost(root: string, field: string, hostFn: (...any) -> ...any): GBuiltin
		return mkFn(root, field, function(...: any): ...any
			local n = select("#", ...)
			for i = 1, n do
				if not isPureScalarValue(select(i, ...)) then
					abort()
				end
			end
			local res = table_pack(pcall(hostFn, ...))
			if not res[1] then
				abort()
			end
			for i = 2, res.n do
				if not isPureScalarValue(res[i]) then
					abort()
				end
			end
			return table_unpack(res, 2, res.n)
		end)
	end

	local mathLib: { [string]: any } = {
		pi = math.pi,
		huge = math.huge,
	}
	for name, fn in {
		abs = math_abs, acos = math_acos, asin = math_asin, atan = math_atan, atan2 = math_atan2,
		ceil = math_ceil, clamp = math_clamp, cos = math_cos, cosh = math_cosh, deg = math_deg,
		exp = math_exp, floor = math_floor, fmod = math_fmod, frexp = math_frexp, ldexp = math_ldexp,
		lerp = math_lerp, log = math_log, log10 = math_log10, max = math_max, min = math_min,
		modf = math_modf, noise = math_noise, pow = math_pow, rad = math_rad, round = math_round,
		sign = math_sign, sin = math_sin, sinh = math_sinh, sqrt = math_sqrt, tan = math_tan, tanh = math_tanh,
	} :: { [string]: (...any) -> ...any } do
		mathLib[name] = wrapPureHost("math", name, fn)
	end

	local bit32Lib: { [string]: any } = {}
	for name, fn in {
		arshift = bit32_arshift, band = bit32_band, bnot = bit32_bnot, bor = bit32_bor,
		btest = bit32_btest, byteswap = bit32_byteswap, bxor = bit32_bxor, countlz = bit32_countlz,
		countrz = bit32_countrz, extract = bit32_extract, lrotate = bit32_lrotate, lshift = bit32_lshift,
		replace = bit32_replace, rrotate = bit32_rrotate, rshift = bit32_rshift,
	} :: { [string]: (...any) -> ...any } do
		bit32Lib[name] = wrapPureHost("bit32", name, fn)
	end

	local stringLib: { [string]: any } = {}
	for name, fn in {
		byte = string_byte, char = string_char, find = string_find, format = string_format,
		len = string_len, lower = string_lower, match = string_match, pack = string_pack,
		packsize = string_packsize, rep = string_rep, reverse = string_reverse,
		sub = string_sub, unpack = string_unpack, upper = string_upper,
	} :: { [string]: (...any) -> ...any } do
		stringLib[name] = wrapPureHost("string", name, fn)
	end
	stringLib.split = mkFn("string", "split", function(s: any, sep: any): any
		if type(s) ~= "string" or (sep ~= nil and type(sep) ~= "string") then
			abort()
		end
		local parts = string_split(s, sep)
		local gt = newGTable()
		addEntries(#parts)
		for i = 1, #parts do
			gt.data[i] = parts[i]
		end
		return gt
	end)

	local utf8Lib: { [string]: any } = {
		charpattern = utf8.charpattern,
	}
	for name, fn in {
		char = utf8_char, codepoint = utf8_codepoint, len = utf8_len, offset = utf8_offset,
	} :: { [string]: (...any) -> ...any } do
		utf8Lib[name] = wrapPureHost("utf8", name, fn)
	end

	local tableLib: { [string]: any } = {}
	tableLib.create = mkFn("table", "create", function(n: any, v: any): any
		if type(n) ~= "number" or n < 0 or n ~= math_floor(n) then
			abort()
		end
		local gt = newGTable()
		if v ~= nil then
			addEntries(n)
			for i = 1, n do
				gt.data[i] = v
			end
		end
		return gt
	end)
	tableLib.clone = mkFn("table", "clone", function(t: any): any
		if not isGTable(t) then abort() end
		local src = t :: GTable
		local gt = newGTable()
		local cnt = 0
		for k, v in src.data do
			gt.data[k] = v
			cnt += 1
		end
		addEntries(cnt)
		gt.mt = src.mt
		return gt
	end)
	tableLib.freeze = mkFn("table", "freeze", function(t: any): any
		if not isGTable(t) then abort() end
		local gt = t :: GTable
		if gt.frozen then abort() end
		gt.frozen = true
		return gt
	end)
	tableLib.isfrozen = mkFn("table", "isfrozen", function(t: any): any
		if not isGTable(t) then abort() end
		return (t :: GTable).frozen
	end)
	tableLib.insert = mkFn("table", "insert", function(t: any, ...: any): any
		if not isGTable(t) then abort() end
		local gt = t :: GTable
		if gt.frozen then abort() end
		local n = select("#", ...)
		if n == 1 then
			local v = ...
			if v ~= nil then addEntries(1) end
			table_insert(gt.data, v)
		elseif n == 2 then
			local pos, v = ...
			if type(pos) ~= "number" then abort() end
			if v ~= nil then addEntries(1) end
			table_insert(gt.data, pos, v)
		else
			abort()
		end
		return nil
	end)
	tableLib.remove = mkFn("table", "remove", function(t: any, pos: any): any
		if not isGTable(t) then abort() end
		local gt = t :: GTable
		if gt.frozen then abort() end
		if pos == nil then
			return table_remove(gt.data)
		end
		if type(pos) ~= "number" then abort() end
		return table_remove(gt.data, pos)
	end)
	tableLib.concat = mkFn("table", "concat", function(t: any, sep: any, i: any, j: any): any
		if not isGTable(t) then abort() end
		local gt = t :: GTable
		local lo = if i == nil then 1 else i
		local hi = if j == nil then #gt.data else j
		if type(lo) ~= "number" or type(hi) ~= "number" then abort() end
		for k = lo, hi do
			local v = gt.data[k]
			if type(v) ~= "string" and type(v) ~= "number" then abort() end
		end
		local ok, res = pcall(table_concat, gt.data, sep, i, j)
		if not ok then abort() end
		return res
	end)
	tableLib.unpack = mkFn("table", "unpack", function(t: any, i: any, j: any): ...any
		if not isGTable(t) then abort() end
		local gt = t :: GTable
		local lo = if i == nil then 1 else i
		local hi = if j == nil then #gt.data else j
		if type(lo) ~= "number" or type(hi) ~= "number" or hi - lo > 64 then abort() end
		return table_unpack(gt.data, lo, hi)
	end)
	tableLib.pack = mkFn("table", "pack", function(...: any): any
		local n = select("#", ...)
		local gt = newGTable()
		addEntries(n + 1)
		for i = 1, n do
			gt.data[i] = select(i, ...)
		end
		gt.data.n = n
		return gt
	end)
	tableLib.clear = mkFn("table", "clear", function(t: any): any
		if not isGTable(t) then abort() end
		local gt = t :: GTable
		if gt.frozen then abort() end
		table_clear(gt.data)
		return nil
	end)
	tableLib.find = mkFn("table", "find", function(t: any, v: any, init: any): any
		if not isGTable(t) then abort() end
		local gt = t :: GTable
		local ok, res = pcall(table_find, gt.data, v, init)
		if not ok then abort() end
		return res
	end)
	tableLib.maxn = mkFn("table", "maxn", function(t: any): any
		if not isGTable(t) then abort() end
		return table_maxn((t :: GTable).data)
	end)
	tableLib.move = mkFn("table", "move", function(a1: any, f: any, e: any, t: any, a2: any): any
		if not isGTable(a1) then abort() end
		local dst: GTable = if a2 == nil then (a1 :: GTable) else a2
		if not isGTable(dst) or dst.frozen then abort() end
		if type(f) ~= "number" or type(e) ~= "number" or type(t) ~= "number" then abort() end
		if e >= f then addEntries(e - f + 1) end
		table_move((a1 :: GTable).data, f, e, t, dst.data)
		return dst
	end)
	tableLib.sort = mkFn("table", "sort", function(t: any, comp: any): any
		if not isGTable(t) or comp ~= nil then abort() end
		local gt = t :: GTable
		if gt.frozen then abort() end
		local n = #gt.data
		if n > 1 then
			local firstT = type(gt.data[1])
			if firstT ~= "number" and firstT ~= "string" then abort() end
			for i = 2, n do
				if type(gt.data[i]) ~= firstT then abort() end
			end
			table_sort(gt.data)
		end
		return nil
	end)

	local env: { [string]: any } = {
		math = { __gkind = "lib", root = "math", fields = mathLib } :: GBuiltinLib,
		bit32 = { __gkind = "lib", root = "bit32", fields = bit32Lib } :: GBuiltinLib,
		string = { __gkind = "lib", root = "string", fields = stringLib } :: GBuiltinLib,
		table = { __gkind = "lib", root = "table", fields = tableLib } :: GBuiltinLib,
		utf8 = { __gkind = "lib", root = "utf8", fields = utf8Lib } :: GBuiltinLib,
		unpack = tableLib.unpack,
	}

	env.type = mkFn("", "type", function(v: any): string
		local k = gKind(v)
		if k == "opaque" then abort() end
		if k == "table" or k == "lib" then return "table" end
		if k == "closure" or k == "builtin" then return "function" end
		return type(v)
	end)
	env.typeof = mkFn("", "typeof", function(v: any): string
		local k = gKind(v)
		if k == "opaque" then abort() end
		if k == "table" or k == "lib" then return "table" end
		if k == "closure" or k == "builtin" then return "function" end
		return typeof(v)
	end)
	env.tonumber = wrapPureHost("", "tonumber", tonumber)
	env.tostring = mkFn("", "tostring", function(v: any): string
		if not isPureScalarValue(v) then
			abort()
		end
		return tostring(v)
	end)
	env.select = mkFn("", "select", function(idx: any, ...: any): ...any
		if idx == "#" then
			return select("#", ...)
		end
		if type(idx) ~= "number" then abort() end
		return select(idx, ...)
	end)
	env.rawequal = mkFn("", "rawequal", function(a: any, b: any): boolean
		if isGOpaque(a) or isGOpaque(b) then abort() end
		return rawequal(a, b)
	end)
	env.rawget = mkFn("", "rawget", function(t: any, k: any): any
		if not isGTable(t) then abort() end
		if k == nil then return nil end
		return (t :: GTable).data[k]
	end)
	env.rawset = mkFn("", "rawset", function(t: any, k: any, v: any): any
		if not isGTable(t) or k == nil or k ~= k then abort() end
		local gt = t :: GTable
		if gt.frozen then abort() end
		if gt.data[k] == nil and v ~= nil then addEntries(1) end
		gt.data[k] = v
		return gt
	end)
	env.rawlen = mkFn("", "rawlen", function(v: any): number
		if type(v) == "string" then return #v end
		if isGTable(v) then return #(v :: GTable).data end
		return abort()
	end)
	env.getmetatable = mkFn("", "getmetatable", function(t: any): any
		if not isGTable(t) then abort() end
		local mt = (t :: GTable).mt
		if mt ~= nil and mt.data.__metatable ~= nil then
			return mt.data.__metatable
		end
		return mt
	end)
	env.setmetatable = mkFn("", "setmetatable", function(t: any, mt: any): any
		if not isGTable(t) then abort() end
		local gt = t :: GTable
		if gt.frozen then abort() end
		if gt.mt ~= nil and gt.mt.data.__metatable ~= nil then abort() end
		if mt ~= nil and not isGTable(mt) then abort() end
		gt.mt = mt
		return gt
	end)
	local nextFn = mkFn("", "next", function(t: any, k: any): (any, any)
		if not isGTable(t) then abort() end
		return next((t :: GTable).data, k)
	end)
	local ipairsNextFn = mkFn("", "ipairs_next", function(t: any, i: any): (any, any)
		if not isGTable(t) or type(i) ~= "number" then abort() end
		local ni = i + 1
		local v = (t :: GTable).data[ni]
		if v == nil then return nil, nil end
		return ni, v
	end)
	env.next = nextFn
	env.pairs = mkFn("", "pairs", function(t: any): (any, any, any)
		if not isGTable(t) then abort() end
		local gt = t :: GTable
		if gt.mt ~= nil and (gt.mt.data.__iter ~= nil or gt.mt.data.__pairs ~= nil) then abort() end
		return nextFn, gt, nil
	end)
	env.ipairs = mkFn("", "ipairs", function(t: any): (any, any, any)
		if not isGTable(t) then abort() end
		local gt = t :: GTable
		if gt.mt ~= nil and gt.mt.data.__ipairs ~= nil then abort() end
		return ipairsNextFn, gt, 0
	end)
	env.assert = mkFn("", "assert", function(cond: any, ...: any): ...any
		if isGOpaque(cond) or not cond then abort() end
		return cond, ...
	end)

	return env
end

local function needsOpenTop(insn: Insn): boolean
	local op = insn.op
	if op == "call" or op == "callinternal" or op == "callself" or op == "tailcall" or op == "tailself" or op == "return" then
		return insn.b == 0
	elseif op == "setlist" then
		return insn.c == 0
	end
	return false
end

local function computeCanCut(proto: Proto): { boolean }
	local code = proto.code
	local count = #code
	local canCut: { boolean } = table_create(count + 1, false) :: any
	canCut[count + 1] = true
	local minBack = count + 1
	for pc = count, 1, -1 do
		local t = code[pc].target
		if t ~= nil and t < minBack then
			minBack = t
		end
		if minBack >= pc and not needsOpenTop(code[pc]) then
			canCut[pc] = true
		end
	end
	return canCut
end

type EvalState = {
	mainFrame: Frame,
	envWrites: { [string]: any },
	envWriteOrder: { string },
	steps: number,
	executedLoopOrCall: boolean,
	finishedAtReturn: boolean,
	retVals: { any },
	lastCutPc: number,
	lastCutStep: number,
	allCells: { GCell },
	residualOps: { ResidualOp },
	opaqueCount: number,
}

local ABORT_SENTINEL = {}

local function runEval(
	module: Module,
	canCut: { boolean },
	maxSteps: number,
	maxEntries: number,
	maxTables: number,
	stopAtStep: number?
): (boolean, EvalState)
	local constants = module.constants
	local protos = module.protos
	local mainProto = protos[module.mainId]

	local nextTableId = 0
	local nextClosureId = 0
	local nextCellId = 0
	local nextOpaqueId = 0
	local totalEntries = 0
	local allCells: { GCell } = {}
	local residualOps: { ResidualOp } = {}

	local function abort(): never
		error(ABORT_SENTINEL, 0)
	end

	local function addEntries(n: number)
		totalEntries += n
		if totalEntries > maxEntries then
			abort()
		end
	end

	local function newGTable(): GTable
		nextTableId += 1
		if nextTableId > maxTables then
			abort()
		end
		return {
			__gkind = "table",
			id = nextTableId,
			data = {},
			mt = nil,
			frozen = false,
		}
	end

	local pureEnv = buildPureEnv(newGTable, addEntries, abort)
	local envWrites: { [string]: any } = {}
	local envWriteOrder: { string } = {}
	local envWriteSeen: { [string]: boolean } = {}

	local steps = 0
	local executedLoopOrCall = false
	local lastCutPc = 1
	local lastCutStep = 0
	local finishedAtReturn = false
	local retVals: { any } = {}

	local function emitResidual(kind: "getglobal" | "getimport" | "gettablek" | "gettablen" | "gettable" | "call", aVal: any, bVal: any, argsVal: { any }?, line: number): GOpaque
		if #residualOps >= MAX_RESIDUAL_OPS then
			abort()
		end
		nextOpaqueId += 1
		local oid = nextOpaqueId
		residualOps[#residualOps + 1] = {
			kind = kind,
			dstId = oid,
			a = aVal,
			b = bVal,
			args = argsVal,
			line = line,
		}
		return { __gkind = "opaque", id = oid }
	end

	local function getGlobalVal(name: any, allowOpaque: boolean, line: number): any
		if type(name) ~= "string" then abort() end
		if envWriteSeen[name] then
			return envWrites[name]
		end
		local v = pureEnv[name]
		if v == nil then
			if allowOpaque then
				return emitResidual("getglobal", name, nil, nil, line)
			end
			abort()
		end
		return v
	end

	local function setGlobalVal(name: any, val: any)
		if type(name) ~= "string" then abort() end
		if not envWriteSeen[name] then
			envWriteSeen[name] = true
			envWriteOrder[#envWriteOrder + 1] = name
		end
		envWrites[name] = val
	end

	local function readCell(cell: GCell): any
		if cell.open then
			return (cell.frame :: Frame).regs[cell.reg]
		end
		return cell.val
	end

	local function writeCell(cell: GCell, val: any)
		if cell.open then
			(cell.frame :: Frame).regs[cell.reg] = val
		else
			cell.val = val
		end
	end

	local function captureLocal(frame: Frame, reg: number): GCell
		local existing = frame.openCells[reg]
		if existing ~= nil then
			return existing
		end
		nextCellId += 1
		local cell: GCell = {
			id = nextCellId,
			open = true,
			frame = frame,
			reg = reg,
			val = nil,
		}
		frame.openCells[reg] = cell
		allCells[nextCellId] = cell
		return cell
	end

	local function closeUpvalues(frame: Frame, fromReg: number)
		for reg, cell in frame.openCells do
			if reg >= fromReg then
				cell.val = frame.regs[reg]
				cell.open = false
				cell.frame = nil
				frame.openCells[reg] = nil
			end
		end
	end

	local execFrame: (frame: Frame, depth: number) -> { any }

	local function getIndex(obj: any, key: any, depth: number): any
		if key == nil then return nil end
		if isGBuiltinLib(obj) then
			if type(key) ~= "string" then abort() end
			local v = (obj :: GBuiltinLib).fields[key]
			if v == nil then abort() end
			return v
		end
		if isGTable(obj) then
			local gt = obj :: GTable
			local v = gt.data[key]
			if v ~= nil then return v end
			local mt = gt.mt
			local hops = 0
			while mt ~= nil and hops < 16 do
				local idx = mt.data.__index
				if idx == nil then return nil end
				if isGTable(idx) then
					local it = idx :: GTable
					local iv = it.data[key]
					if iv ~= nil then return iv end
					mt = it.mt
					hops += 1
				elseif isGClosure(idx) then
					local cl = idx :: GClosure
					local res = execFrame({
						protoId = cl.protoId,
						proto = protos[cl.protoId],
						regs = { [0] = obj, [1] = key },
						upvals = cl.upvals,
						openCells = {},
						pc = 1,
						top = 0,
						varargs = {},
						nvarargs = 0,
					}, depth + 1)
					return res[1]
				else
					abort()
				end
			end
			if hops >= 16 then abort() end
			return nil
		end
		if type(obj) == "string" and type(key) == "string" then
			local sf = (pureEnv.string :: GBuiltinLib).fields[key]
			if sf ~= nil then return sf end
		end
		return abort()
	end

	local function setIndex(obj: any, key: any, val: any)
		if not isGTable(obj) or key == nil or key ~= key or isGOpaque(key) then abort() end
		local gt = obj :: GTable
		if gt.frozen then abort() end
		if gt.data[key] == nil and gt.mt ~= nil and gt.mt.data.__newindex ~= nil then
			abort()
		end
		if gt.data[key] == nil and val ~= nil then
			addEntries(1)
		end
		gt.data[key] = val
	end

	local function callValue(callee: any, args: { any }, argc: number, depth: number): ({ any }, number)
		if depth > MAX_CALL_DEPTH then abort() end
		if isGClosure(callee) then
			executedLoopOrCall = true
			local cl = callee :: GClosure
			local p = protos[cl.protoId]
			local regs: { [number]: any } = {}
			local np = p.numparams
			for i = 1, np do
				regs[i - 1] = if i <= argc then args[i] else nil
			end
			local varargs: { any } = {}
			local nva = 0
			if p.isvararg and argc > np then
				nva = argc - np
				for i = 1, nva do
					varargs[i] = args[np + i]
				end
			end
			local res = execFrame({
				protoId = cl.protoId,
				proto = p,
				regs = regs,
				upvals = cl.upvals,
				openCells = {},
				pc = 1,
				top = 0,
				varargs = varargs,
				nvarargs = nva,
			}, depth + 1)
			return res, (res :: any).n or #res
		elseif isGBuiltin(callee) then
			executedLoopOrCall = true
			local res = table_pack((callee :: GBuiltin).fn(table_unpack(args, 1, argc)))
			return res, res.n
		elseif isGTable(callee) then
			local mt = (callee :: GTable).mt
			if mt ~= nil and mt.data.__call ~= nil then
				local newArgs = table_create(argc + 1)
				newArgs[1] = callee
				for i = 1, argc do newArgs[i + 1] = args[i] end
				return callValue(mt.data.__call, newArgs, argc + 1, depth + 1)
			end
		end
		abort()
		return {}, 0
	end

	local function numBin(op: string, x: any, y: any): any
		if type(x) ~= "number" or type(y) ~= "number" then abort() end
		if op == "+" then return x + y
		elseif op == "-" then return x - y
		elseif op == "*" then return x * y
		elseif op == "/" then return x / y
		elseif op == "//" then return x // y
		elseif op == "%" then return x % y
		else return x ^ y
		end
	end

	local function cmpOp(kind: string, x: any, y: any): boolean
		if isGOpaque(x) or isGOpaque(y) then abort() end
		if kind == "eq" then
			if isGTable(x) and isGTable(y) and x ~= y then
				local mx = (x :: GTable).mt
				local my = (y :: GTable).mt
				if mx ~= nil and my ~= nil and mx.data.__eq ~= nil and mx.data.__eq == my.data.__eq then
					abort()
				end
			end
			return x == y
		elseif kind == "ne" then
			return not cmpOp("eq", x, y)
		end
		local tx, ty = type(x), type(y)
		if (tx == "number" and ty == "number") or (tx == "string" and ty == "string") then
			if kind == "lt" then return (x :: any) < (y :: any)
			elseif kind == "le" then return (x :: any) <= (y :: any)
			elseif kind == "gt" then return (x :: any) > (y :: any)
			else return (x :: any) >= (y :: any)
			end
		end
		return abort()
	end

	local mainFrame: Frame = {
		protoId = module.mainId,
		proto = mainProto,
		regs = {},
		upvals = {},
		openCells = {},
		pc = 1,
		top = 0,
		varargs = {},
		nvarargs = 0,
	}

	execFrame = function(frame: Frame, depth: number): { any }
		local proto = frame.proto
		local code = proto.code
		local count = #code
		local regs = frame.regs
		local upvals = frame.upvals

		while frame.pc <= count do
			if depth == 1 then
				if stopAtStep ~= nil and steps == stopAtStep then
					return table_pack()
				end
				if canCut[frame.pc] then
					lastCutPc = frame.pc
					lastCutStep = steps
				end
			end

			steps += 1
			if steps > maxSteps then
				abort()
			end

			local pc = frame.pc
			local insn = code[pc]
			local op = insn.op
			local a = insn.a or 0
			local b = insn.b or 0
			local c = insn.c or 0
			local aux = insn.aux

			if op == "nop" then
				frame.pc = pc + 1
			elseif op == "move" then
				regs[a] = regs[b]
				frame.pc = pc + 1
			elseif op == "loadnil" then
				regs[a] = nil
				frame.pc = pc + 1
			elseif op == "loadbool" then
				regs[a] = b ~= 0
				frame.pc = pc + 1 + (if c ~= 0 then 1 else 0)
			elseif op == "loadn" then
				regs[a] = c
				frame.pc = pc + 1
			elseif op == "loadk" then
				regs[a] = constants[aux :: number]
				frame.pc = pc + 1
			elseif op == "getupval" then
				regs[a] = readCell(upvals[b + 1])
				frame.pc = pc + 1
			elseif op == "setupval" then
				writeCell(upvals[b + 1], regs[a])
				frame.pc = pc + 1
			elseif op == "closeupvals" then
				closeUpvalues(frame, a)
				frame.pc = pc + 1
			elseif op == "getglobal" then
				local allowOp = depth == 1 and canCut[pc]
				regs[a] = getGlobalVal(constants[aux :: number], allowOp, insn.line or 1)
				frame.pc = pc + 1
			elseif op == "setglobal" then
				setGlobalVal(constants[aux :: number], regs[a])
				frame.pc = pc + 1
			elseif op == "getimport" then
				local allowOp = depth == 1 and canCut[pc]
				local rootName = constants[b]
				local fieldName = constants[aux :: number]
				if type(rootName) == "string" and not envWriteSeen[rootName] and pureEnv[rootName] == nil then
					if allowOp and type(fieldName) == "string" then
						regs[a] = emitResidual("getimport", rootName, fieldName, nil, insn.line or 1)
					else
						abort()
					end
				else
					local root = getGlobalVal(rootName, false, insn.line or 1)
					regs[a] = getIndex(root, fieldName, depth)
				end
				frame.pc = pc + 1
			elseif op == "getimport3" then
				local root = getGlobalVal(constants[b], false, insn.line or 1)
				local mid = getIndex(root, constants[c], depth)
				regs[a] = getIndex(mid, constants[aux :: number], depth)
				frame.pc = pc + 1
			elseif op == "getglobalreuse" then
				local base = regs[b]
				local key = constants[aux :: number]
				if isGOpaque(base) then
					if depth == 1 and canCut[pc] and type(key) == "string" then
						regs[a] = emitResidual("gettablek", base, key, nil, insn.line or 1)
					else
						abort()
					end
				else
					regs[a] = getIndex(base, key, depth)
				end
				frame.pc = pc + 1
			elseif op == "newtable" then
				regs[a] = newGTable()
				frame.pc = pc + 1
			elseif op == "duptable" then
				local tpl = constants[aux :: number] :: TableTemplate
				local gt = newGTable()
				addEntries(#tpl.entries)
				for _, entry in tpl.entries do
					gt.data[entry.key] = entry.value
				end
				regs[a] = gt
				frame.pc = pc + 1
			elseif op == "gettable" then
				local base, key = regs[b], regs[c]
				if isGOpaque(base) then
					if depth == 1 and canCut[pc] and isScalarOrOpaque(key) then
						regs[a] = emitResidual("gettable", base, key, nil, insn.line or 1)
					else
						abort()
					end
				elseif isGOpaque(key) then
					abort()
				else
					regs[a] = getIndex(base, key, depth)
				end
				frame.pc = pc + 1
			elseif op == "gettablek" then
				local base = regs[b]
				local key = constants[aux :: number]
				if isGOpaque(base) then
					if depth == 1 and canCut[pc] and type(key) == "string" then
						regs[a] = emitResidual("gettablek", base, key, nil, insn.line or 1)
					else
						abort()
					end
				else
					regs[a] = getIndex(base, key, depth)
				end
				frame.pc = pc + 1
			elseif op == "gettablen" then
				local base = regs[b]
				if isGOpaque(base) then
					if depth == 1 and canCut[pc] then
						regs[a] = emitResidual("gettablen", base, c, nil, insn.line or 1)
					else
						abort()
					end
				else
					regs[a] = getIndex(base, c + 1, depth)
				end
				frame.pc = pc + 1
			elseif op == "settable" then
				setIndex(regs[b], regs[c], regs[a])
				frame.pc = pc + 1
			elseif op == "settablek" then
				setIndex(regs[b], constants[aux :: number], regs[a])
				frame.pc = pc + 1
			elseif op == "settablen" then
				setIndex(regs[b], c + 1, regs[a])
				frame.pc = pc + 1
			elseif op == "setlist" then
				local tbl = regs[a]
				if not isGTable(tbl) then abort() end
				local gt = tbl :: GTable
				if gt.frozen then abort() end
				local n = if c == 0 then frame.top - b else c - 1
				local baseIdx = aux or 1
				if n > 0 then addEntries(n) end
				for i = 0, n - 1 do
					gt.data[baseIdx + i] = regs[b + i]
				end
				frame.pc = pc + 1
			elseif op == "add" or op == "addnum" then
				regs[a] = numBin("+", regs[b], regs[c])
				frame.pc = pc + 1
			elseif op == "sub" or op == "subnum" then
				regs[a] = numBin("-", regs[b], regs[c])
				frame.pc = pc + 1
			elseif op == "mul" or op == "mulnum" then
				regs[a] = numBin("*", regs[b], regs[c])
				frame.pc = pc + 1
			elseif op == "div" or op == "divnum" then
				regs[a] = numBin("/", regs[b], regs[c])
				frame.pc = pc + 1
			elseif op == "idiv" or op == "idivnum" then
				regs[a] = numBin("//", regs[b], regs[c])
				frame.pc = pc + 1
			elseif op == "mod" or op == "modnum" then
				regs[a] = numBin("%", regs[b], regs[c])
				frame.pc = pc + 1
			elseif op == "pow" or op == "pownum" then
				regs[a] = numBin("^", regs[b], regs[c])
				frame.pc = pc + 1
			elseif op == "addk" or op == "addnumk" then
				regs[a] = numBin("+", regs[b], constants[c])
				frame.pc = pc + 1
			elseif op == "subk" or op == "subnumk" then
				regs[a] = numBin("-", regs[b], constants[c])
				frame.pc = pc + 1
			elseif op == "mulk" or op == "mulnumk" then
				regs[a] = numBin("*", regs[b], constants[c])
				frame.pc = pc + 1
			elseif op == "divk" or op == "divnumk" then
				regs[a] = numBin("/", regs[b], constants[c])
				frame.pc = pc + 1
			elseif op == "idivk" or op == "idivnumk" then
				regs[a] = numBin("//", regs[b], constants[c])
				frame.pc = pc + 1
			elseif op == "modk" or op == "modnumk" then
				regs[a] = numBin("%", regs[b], constants[c])
				frame.pc = pc + 1
			elseif op == "powk" or op == "pownumk" then
				regs[a] = numBin("^", regs[b], constants[c])
				frame.pc = pc + 1
			elseif op == "subrk" then
				regs[a] = numBin("-", constants[b], regs[c])
				frame.pc = pc + 1
			elseif op == "divrk" then
				regs[a] = numBin("/", constants[b], regs[c])
				frame.pc = pc + 1
			elseif op == "muladdnumk" then
				regs[a] = numBin("+", regs[a], numBin("*", regs[b], constants[c]))
				frame.pc = pc + 1
			elseif op == "neg" then
				local v = regs[b]
				if type(v) ~= "number" then abort() end
				regs[a] = -v
				frame.pc = pc + 1
			elseif op == "not" then
				if isGOpaque(regs[b]) then abort() end
				regs[a] = not regs[b]
				frame.pc = pc + 1
			elseif op == "len" then
				local v = regs[b]
				if type(v) == "string" then
					regs[a] = #v
				elseif isGTable(v) then
					local gt = v :: GTable
					if gt.mt ~= nil and gt.mt.data.__len ~= nil then abort() end
					regs[a] = #gt.data
				else
					abort()
				end
				frame.pc = pc + 1
			elseif op == "concat" then
				local parts = table_create(c - b + 1)
				for i = b, c do
					local v = regs[i]
					if type(v) ~= "string" and type(v) ~= "number" then abort() end
					parts[i - b + 1] = tostring(v)
				end
				regs[a] = table_concat(parts)
				frame.pc = pc + 1
			elseif op == "eq" or op == "eqnum" then
				regs[a] = cmpOp("eq", regs[b], regs[c])
				frame.pc = pc + 1
			elseif op == "ne" or op == "nenum" then
				regs[a] = cmpOp("ne", regs[b], regs[c])
				frame.pc = pc + 1
			elseif op == "lt" or op == "ltnum" then
				regs[a] = cmpOp("lt", regs[b], regs[c])
				frame.pc = pc + 1
			elseif op == "le" or op == "lenum" then
				regs[a] = cmpOp("le", regs[b], regs[c])
				frame.pc = pc + 1
			elseif op == "gt" or op == "gtnum" then
				regs[a] = cmpOp("gt", regs[b], regs[c])
				frame.pc = pc + 1
			elseif op == "ge" or op == "genum" then
				regs[a] = cmpOp("ge", regs[b], regs[c])
				frame.pc = pc + 1
			elseif op == "jump" then
				frame.pc = insn.target :: number
			elseif op == "jumpif" then
				if isGOpaque(regs[a]) then abort() end
				frame.pc = if regs[a] then (insn.target :: number) else (pc + 1)
			elseif op == "jumpifnot" then
				if isGOpaque(regs[a]) then abort() end
				frame.pc = if not regs[a] then (insn.target :: number) else (pc + 1)
			elseif op == "jumpifnoteq" or op == "jumpnumifnoteq" then
				frame.pc = if not cmpOp("eq", regs[b], regs[c]) then (insn.target :: number) else (pc + 1)
			elseif op == "jumpifnotne" or op == "jumpnumifnotne" then
				frame.pc = if not cmpOp("ne", regs[b], regs[c]) then (insn.target :: number) else (pc + 1)
			elseif op == "jumpifnotlt" or op == "jumpnumifnotlt" then
				frame.pc = if not cmpOp("lt", regs[b], regs[c]) then (insn.target :: number) else (pc + 1)
			elseif op == "jumpifnotle" or op == "jumpnumifnotle" then
				frame.pc = if not cmpOp("le", regs[b], regs[c]) then (insn.target :: number) else (pc + 1)
			elseif op == "jumpifnotgt" or op == "jumpnumifnotgt" then
				frame.pc = if not cmpOp("gt", regs[b], regs[c]) then (insn.target :: number) else (pc + 1)
			elseif op == "jumpifnotge" or op == "jumpnumifnotge" then
				frame.pc = if not cmpOp("ge", regs[b], regs[c]) then (insn.target :: number) else (pc + 1)
			elseif op == "jumpifnoteqk" or op == "jumpnumifnoteqk" then
				frame.pc = if not cmpOp("eq", regs[b], constants[c]) then (insn.target :: number) else (pc + 1)
			elseif op == "jumpifnotnek" or op == "jumpnumifnotnek" then
				frame.pc = if not cmpOp("ne", regs[b], constants[c]) then (insn.target :: number) else (pc + 1)
			elseif op == "jumpifnotltk" or op == "jumpnumifnotltk" then
				frame.pc = if not cmpOp("lt", regs[b], constants[c]) then (insn.target :: number) else (pc + 1)
			elseif op == "jumpifnotlek" or op == "jumpnumifnotlek" then
				frame.pc = if not cmpOp("le", regs[b], constants[c]) then (insn.target :: number) else (pc + 1)
			elseif op == "jumpifnotgtk" or op == "jumpnumifnotgtk" then
				frame.pc = if not cmpOp("gt", regs[b], constants[c]) then (insn.target :: number) else (pc + 1)
			elseif op == "jumpifnotgek" or op == "jumpnumifnotgek" then
				frame.pc = if not cmpOp("ge", regs[b], constants[c]) then (insn.target :: number) else (pc + 1)
			elseif op == "forprep1" then
				executedLoopOrCall = true
				local init = tonumber(regs[a])
				local lim = tonumber(regs[a + 1])
				if init == nil or lim == nil then
					abort()
				else
					regs[a] = init - 1
					regs[a + 1] = lim
				end
				frame.pc = insn.target :: number
			elseif op == "forloop1" then
				local nxt = (regs[a] :: number) + 1
				regs[a] = nxt
				if nxt <= (regs[a + 1] :: number) then
					regs[a + 2] = nxt
					frame.pc = insn.target :: number
				else
					frame.pc = pc + 1
				end
			elseif op == "forprep" then
				executedLoopOrCall = true
				local init = tonumber(regs[a])
				local lim = tonumber(regs[a + 1])
				local step = tonumber(regs[a + 2])
				if init == nil or lim == nil or step == nil then
					abort()
				else
					regs[a] = init - step
					regs[a + 1] = lim
					regs[a + 2] = step
				end
				frame.pc = insn.target :: number
			elseif op == "forloop" then
				local step = regs[a + 2] :: number
				local nxt = (regs[a] :: number) + step
				local lim = regs[a + 1] :: number
				regs[a] = nxt
				if (step > 0 and nxt <= lim) or (step <= 0 and nxt >= lim) then
					regs[a + 3] = nxt
					frame.pc = insn.target :: number
				else
					frame.pc = pc + 1
				end
			elseif op == "forgprep" then
				executedLoopOrCall = true
				local iter = regs[a]
				if isGTable(iter) then
					local gt = iter :: GTable
					if gt.mt ~= nil and gt.mt.data.__iter ~= nil then abort() end
					regs[a] = pureEnv.next
					regs[a + 1] = gt
					regs[a + 2] = nil
				end
				frame.pc = insn.target :: number
			elseif op == "forgloop" or op == "forgloop1" or op == "forgloop2" then
				local nvars = if op == "forgloop1" then 1 elseif op == "forgloop2" then 2 else (aux or 1)
				local res, _rn = callValue(regs[a], { regs[a + 1], regs[a + 2] }, 2, depth)
				if res[1] ~= nil then
					regs[a + 2] = res[1]
					for i = 1, nvars do
						regs[a + 2 + i] = res[i]
					end
					frame.pc = insn.target :: number
				else
					frame.pc = pc + 1
				end
			elseif op == "closure" then
				local cid = c + 1
				local child = protos[cid]
				local childUvs = table_create(child.numupvals)
				for u = 1, child.numupvals do
					local desc = child.upvals[u]
					if desc.kind == "local" then
						childUvs[u] = captureLocal(frame, desc.index)
					else
						childUvs[u] = upvals[desc.index + 1]
					end
				end
				nextClosureId += 1
				regs[a] = {
					__gkind = "closure",
					id = nextClosureId,
					protoId = cid,
					upvals = childUvs,
				} :: GClosure
				frame.pc = pc + 1
			elseif op == "self" then
				local obj = regs[b]
				local key = constants[aux :: number]
				regs[a + 1] = obj
				if isGOpaque(obj) then
					if depth == 1 and canCut[pc] and type(key) == "string" then
						regs[a] = emitResidual("gettablek", obj, key, nil, insn.line or 1)
					else
						abort()
					end
				else
					regs[a] = getIndex(obj, key, depth)
				end
				frame.pc = pc + 1
			elseif op == "call" or op == "callinternal" or op == "callself"
				or op == "callnative0" or op == "callnative1" or op == "callnative2" or op == "callnative3" then
				local callee: any
				if op == "callself" then
					if proto.selfupval ~= nil then
						callee = readCell(upvals[proto.selfupval + 1])
					else
						callee = regs[a]
					end
				else
					callee = regs[a]
				end
				local argc: number
				if op == "callnative0" then argc = 0
				elseif op == "callnative1" then argc = 1
				elseif op == "callnative2" then argc = 2
				elseif op == "callnative3" then argc = 3
				elseif b == 0 then argc = frame.top - a - 1
				else argc = b - 1
				end
				local args = table_create(argc)
				for i = 1, argc do
					args[i] = regs[a + i]
				end
				if isGOpaque(callee) then
					-- Only passthrough 1-ret opaque calls with pure scalar/opaque args and no prior global writes.
					if depth == 1 and canCut[pc] and c == 2 and #envWriteOrder == 0 and argc <= 6 then
						for i = 1, argc do
							if not isScalarOrOpaque(args[i]) then abort() end
						end
						regs[a] = emitResidual("call", callee, nil, args, insn.line or 1)
						frame.pc = pc + 1
					else
						abort()
					end
				else
					local res, rn = callValue(callee, args, argc, depth)
					if c == 0 then
						for i = 1, rn do
							regs[a + i - 1] = res[i]
						end
						frame.top = a + rn
					else
						for i = 1, c - 1 do
							regs[a + i - 1] = if i <= rn then res[i] else nil
						end
					end
					frame.pc = pc + 1
				end
			elseif op == "tailcall" or op == "tailself" then
				local callee: any
				if op == "tailself" then
					if proto.selfupval ~= nil then
						callee = readCell(upvals[proto.selfupval + 1])
					else
						callee = regs[a]
					end
				else
					callee = regs[a]
				end
				local argc = if b == 0 then (frame.top - a - 1) else (b - 1)
				local args = table_create(argc)
				for i = 1, argc do
					args[i] = regs[a + i]
				end
				closeUpvalues(frame, 0)
				local res, rn = callValue(callee, args, argc, depth)
				if depth == 1 then
					finishedAtReturn = true
					retVals = table_create(rn)
					for i = 1, rn do retVals[i] = res[i] end
					(retVals :: any).n = rn
				end
				return res
			elseif op == "return" then
				local rn = if b == 0 then (frame.top - a) else (b - 1)
				local out: { any } = table_create(rn)
				for i = 1, rn do
					out[i] = regs[a + i - 1]
				end
				(out :: any).n = rn
				closeUpvalues(frame, 0)
				if depth == 1 then
					finishedAtReturn = true
					retVals = out
				end
				return out
			elseif op == "newvararg" then
				if depth == 1 then
					abort()
				end
				local nva = frame.nvarargs
				if b == 0 then
					for i = 1, nva do
						regs[a + i - 1] = frame.varargs[i]
					end
					frame.top = a + nva
				else
					for i = 1, b - 1 do
						regs[a + i - 1] = if i <= nva then frame.varargs[i] else nil
					end
				end
				frame.pc = pc + 1
			else
				abort()
			end
		end

		closeUpvalues(frame, 0)
		if depth == 1 then
			finishedAtReturn = true
			retVals = table_pack()
		end
		return table_pack()
	end

	local ok, err = pcall(execFrame, mainFrame, 1)
	if not ok and err ~= ABORT_SENTINEL then
		return false, {
			mainFrame = mainFrame,
			envWrites = envWrites,
			envWriteOrder = envWriteOrder,
			steps = steps,
			executedLoopOrCall = executedLoopOrCall,
			finishedAtReturn = false,
			retVals = table_pack(),
			lastCutPc = 1,
			lastCutStep = 0,
			allCells = allCells,
			residualOps = residualOps,
			opaqueCount = nextOpaqueId,
		}
	end

	return ok, {
		mainFrame = mainFrame,
		envWrites = envWrites,
		envWriteOrder = envWriteOrder,
		steps = steps,
		executedLoopOrCall = executedLoopOrCall,
		finishedAtReturn = finishedAtReturn,
		retVals = retVals,
		lastCutPc = lastCutPc,
		lastCutStep = lastCutStep,
		allCells = allCells,
		residualOps = residualOps,
		opaqueCount = nextOpaqueId,
	}
end

local function cloneProto(src: Proto, newId: number): Proto
	local newCode: { Insn } = table_create(#src.code) :: any
	for i, ins in src.code do
		newCode[i] = {
			op = ins.op,
			a = ins.a,
			b = ins.b,
			c = ins.c,
			aux = ins.aux,
			target = ins.target,
			note = ins.note,
			line = ins.line,
			typeHint = ins.typeHint,
			loopTypeHints = ins.loopTypeHints,
			pureRecord = ins.pureRecord,
			__internal = ins.__internal,
		}
	end
	local newUvs: { IR.UpvalDesc } = table_create(#src.upvals) :: any
	for i, uv in src.upvals do
		newUvs[i] = { kind = uv.kind, index = uv.index }
	end
	return {
		id = newId,
		numparams = src.numparams,
		isvararg = src.isvararg,
		maxstack = src.maxstack,
		numupvals = src.numupvals,
		code = newCode,
		upvals = newUvs,
		debugname = src.debugname,
		selfupval = src.selfupval,
		isNative = src.isNative,
		isChecked = src.isChecked,
		paramTypes = src.paramTypes,
		paramTypeStrs = src.paramTypeStrs,
		localTypeStrs = src.localTypeStrs,
		returnType = src.returnType,
		returnTypeStr = src.returnTypeStr,
	}
end

local function computeMutatedUpvals(module: Module): { [number]: { [number]: boolean } }
	local mutatedUv: { [number]: { [number]: boolean } } = {}
	for pid, proto in module.protos do
		for _, insn in proto.code do
			if insn.op == "setupval" and insn.b ~= nil then
				local m = mutatedUv[pid]
				if m == nil then
					m = {}
					mutatedUv[pid] = m
				end
				m[insn.b] = true
			end
		end
	end
	for _pass = 1, 6 do
		local changed = false
		for pid, proto in module.protos do
			for _, insn in proto.code do
				if insn.op == "closure" and insn.c ~= nil then
					local cid = insn.c + 1
					local cm = mutatedUv[cid]
					if cm ~= nil then
						local child = module.protos[cid]
						for ui in cm do
							local desc = child.upvals[ui + 1]
							if desc ~= nil and desc.kind == "upval" then
								local pm = mutatedUv[pid]
								if pm == nil then
									pm = {}
									mutatedUv[pid] = pm
								end
								if not pm[desc.index] then
									pm[desc.index] = true
									changed = true
								end
							end
						end
					end
				end
			end
		end
		if not changed then break end
	end
	return mutatedUv
end

local function insnWritesRegSimple(insn: Insn, r: number, maxstack: number): boolean
	local op = insn.op
	local a = insn.a
	if a == nil then return false end
	if op == "nop" or op == "jump" or op == "setglobal" or op == "setupval"
		or op == "settable" or op == "settablek" or op == "settablen" or op == "setlist"
		or op == "closeupvals" or op == "return" or op == "tailcall" or op == "tailself"
		or op == "jumpif" or op == "jumpifnot" or string_sub(op, 1, 6) == "jumpif" or string_sub(op, 1, 7) == "jumpnum" then
		return false
	end
	if op == "call" or op == "callinternal" or op == "callself"
		or op == "callnative0" or op == "callnative1" or op == "callnative2" or op == "callnative3" then
		local c = insn.c or 1
		if c == 0 then return r >= a end
		return r >= a and r < a + c - 1
	elseif op == "self" then
		return r == a or r == a + 1
	elseif op == "newvararg" then
		local b = insn.b or 0
		if b == 0 then return r >= a end
		return r >= a and r < a + b - 1
	elseif op == "forprep1" or op == "forloop1" then
		return r >= a and r <= a + 2
	elseif op == "forprep" or op == "forloop" then
		return r >= a and r <= a + 3
	elseif op == "forgprep" or op == "forgloop" or op == "forgloop1" or op == "forgloop2" then
		return r >= a and r < maxstack
	end
	return r == a
end

function PreEval.optimize(module: Module, pool: ConstantPool.Pool?, opts: { maxSteps: number?, maxEntries: number?, maxTables: number?, maxOps: number? }?): Result
	local emptyRes: Result = {
		changed = false,
		modifiedProtos = {},
		stepsExecuted = 0,
		cutPc = 1,
		finishedAtReturn = false,
		foldedUpvals = 0,
		foldedGlobals = 0,
		prunedProtos = 0,
	}

	local mainProto = module.protos[module.mainId]
	if mainProto == nil or mainProto.numparams > 0 or #mainProto.code == 0 then
		return emptyRes
	end
	for _, k in module.constants do
		if k == "getfenv" or k == "setfenv" or k == "_G" then
			return emptyRes
		end
	end

	local cpool = pool or ConstantPool.new(module.constants)
	local maxSteps = (opts and opts.maxSteps) or DEFAULT_MAX_STEPS
	local maxEntries = (opts and opts.maxEntries) or DEFAULT_MAX_ENTRIES
	local maxTables = (opts and opts.maxTables) or DEFAULT_MAX_TABLES
	local maxOps = (opts and opts.maxOps) or DEFAULT_MAX_OPS

	local canCut = computeCanCut(mainProto)
	local ok1, probe = runEval(module, canCut, maxSteps, maxEntries, maxTables, nil)

	local state: EvalState
	local cutPc: number
	if ok1 and probe.finishedAtReturn then
		state = probe
		cutPc = #mainProto.code + 1
	else
		if probe.lastCutPc <= 1 or probe.lastCutStep <= 0 then
			return emptyRes
		end
		local ok2, replay = runEval(module, canCut, maxSteps, maxEntries, maxTables, probe.lastCutStep)
		if not ok2 or replay.mainFrame.pc ~= probe.lastCutPc then
			return emptyRes
		end
		state = replay
		cutPc = probe.lastCutPc
	end

	local mainCode = mainProto.code
	local mainCount = #mainCode
	local mainFrame = state.mainFrame

	local liveMainRegs: { [number]: boolean } = {}
	local liveMainRegList: { number } = {}
	if not state.finishedAtReturn then
		local liveness = DeadStore.analyzeLiveness(module, mainProto)
		for r = 0, mainProto.maxstack - 1 do
			if liveness.isLiveAfter(cutPc - 1, r) then
				liveMainRegs[r] = true
				liveMainRegList[#liveMainRegList + 1] = r
			end
		end
	end

	local reachTables: { GTable } = {}
	local reachTableSeen: { [number]: boolean } = {}
	local reachClosures: { GClosure } = {}
	local reachClosureSeen: { [number]: boolean } = {}
	local reachCells: { GCell } = {}
	local reachCellSeen: { [number]: boolean } = {}
	local impossible = false

	local function visitValue(v: any)
		if impossible then return end
		if isScalar(v) then return end
		local k = gKind(v)
		if k == "table" then
			local gt = v :: GTable
			if reachTableSeen[gt.id] then return end
			reachTableSeen[gt.id] = true
			reachTables[#reachTables + 1] = gt
			if gt.mt ~= nil then
				visitValue(gt.mt)
			end
			for tk, tv in gt.data do
				visitValue(tk)
				visitValue(tv)
			end
		elseif k == "closure" then
			local cl = v :: GClosure
			if reachClosureSeen[cl.id] then return end
			reachClosureSeen[cl.id] = true
			reachClosures[#reachClosures + 1] = cl
			for _, cell in cl.upvals do
				if not reachCellSeen[cell.id] then
					reachCellSeen[cell.id] = true
					reachCells[#reachCells + 1] = cell
					local cv = if cell.open then (cell.frame :: Frame).regs[cell.reg] else cell.val
					visitValue(cv)
				end
			end
		elseif k == "builtin" then
			local b = v :: GBuiltin
			if b.field == "ipairs_next" then
				impossible = true
			end
		elseif k == "lib" or k == "opaque" then
		else
			impossible = true
		end
	end

	if state.finishedAtReturn then
		local rn = (state.retVals :: any).n or #state.retVals
		for i = 1, rn do
			visitValue(state.retVals[i])
		end
	else
		for _, r in liveMainRegList do
			visitValue(mainFrame.regs[r])
		end
	end
	for _, gname in state.envWriteOrder do
		visitValue(state.envWrites[gname])
	end

	if impossible then
		return emptyRes
	end

	local dynCreatedProto: { [number]: boolean } = {}
	local reachProtoSet: { [number]: boolean } = { [module.mainId] = true }
	local protoWork: { number } = {}

	local function markReachProto(pid: number)
		if not reachProtoSet[pid] then
			reachProtoSet[pid] = true
			protoWork[#protoWork + 1] = pid
		end
	end

	for _, cl in reachClosures do
		markReachProto(cl.protoId)
	end
	if not state.finishedAtReturn then
		for pc = cutPc, mainCount do
			local ins = mainCode[pc]
			if ins.op == "closure" and ins.c ~= nil then
				local cid = ins.c + 1
				dynCreatedProto[cid] = true
				markReachProto(cid)
			end
		end
	end
	local wi = 1
	while wi <= #protoWork do
		local pid = protoWork[wi]
		wi += 1
		local p = module.protos[pid]
		for _, ins in p.code do
			if ins.op == "closure" and ins.c ~= nil then
				local cid = ins.c + 1
				dynCreatedProto[cid] = true
				markReachProto(cid)
			end
		end
	end

	local mutatedUv = computeMutatedUpvals(module)
	local cellMutated: { [number]: boolean } = {}
	for _, cl in reachClosures do
		local m = mutatedUv[cl.protoId]
		if m ~= nil then
			for u, cell in cl.upvals do
				if m[u - 1] then
					cellMutated[cell.id] = true
				end
			end
		end
	end
	if not state.finishedAtReturn then
		for _, cell in reachCells do
			if cell.open and cell.frame == mainFrame then
				for pc = cutPc, mainCount do
					if insnWritesRegSimple(mainCode[pc], cell.reg, mainProto.maxstack) then
						cellMutated[cell.id] = true
						break
					end
				end
			end
		end
	end

	local closuresByProto: { [number]: { GClosure } } = {}
	for _, cl in reachClosures do
		local list = closuresByProto[cl.protoId]
		if list == nil then
			list = {}
			closuresByProto[cl.protoId] = list
		end
		list[#list + 1] = cl
	end

	local cloneBudget = MAX_PROTO_CLONES
	local closureTargetProto: { [number]: number } = {}
	local clonedProtos: { Proto } = {}
	local nextProtoId = #module.protos

	for pid, list in closuresByProto do
		local needsRemap = dynCreatedProto[pid] == true
		if not needsRemap and #list > 1 then
			for _, cl in list do
				for _, cell in cl.upvals do
					if not (cell.open and cell.frame == mainFrame) then
						needsRemap = true
						break
					end
				end
				if needsRemap then break end
			end
			if not needsRemap then
				local first = list[1]
				for idx = 2, #list do
					local other = list[idx]
					for u = 1, #first.upvals do
						if first.upvals[u].id ~= other.upvals[u].id then
							needsRemap = true
							break
						end
					end
					if needsRemap then break end
				end
			end
		end

		if needsRemap then
			local needed = if dynCreatedProto[pid] then #list else (#list - 1)
			if needed > cloneBudget then
				return emptyRes
			end
			cloneBudget -= needed
			for idx, cl in list do
				if idx == 1 and not dynCreatedProto[pid] then
					closureTargetProto[cl.id] = pid
				else
					nextProtoId += 1
					local cp = cloneProto(module.protos[pid], nextProtoId)
					clonedProtos[#clonedProtos + 1] = cp
					closureTargetProto[cl.id] = nextProtoId
				end
			end
		else
			for _, cl in list do
				closureTargetProto[cl.id] = pid
			end
		end
	end

	local foldedUpvals = 0
	local foldMap: { [number]: { [number]: any } } = {} -- targetProtoId -> { [u0] = scalar }
	local foldHasNil: { [number]: { [number]: boolean } } = {}
	local foldSeenProto: { [number]: boolean } = {}

	for _, cl in reachClosures do
		local tpid = closureTargetProto[cl.id]
		if dynCreatedProto[tpid] or foldSeenProto[tpid] then continue end
		foldSeenProto[tpid] = true
		for u, cell in cl.upvals do
			if not cellMutated[cell.id] then
				local cv = if cell.open then (cell.frame :: Frame).regs[cell.reg] else cell.val
				if isScalar(cv) then
					local fm = foldMap[tpid]
					if fm == nil then
						fm = {}
						foldMap[tpid] = fm
						foldHasNil[tpid] = {}
					end
					fm[u - 1] = cv
					if cv == nil then foldHasNil[tpid][u - 1] = true end
				end
			end
		end
	end

	local writtenGlobalRuntime: { [string]: boolean } = {}
	if not state.finishedAtReturn then
		for pc = cutPc, mainCount do
			local ins = mainCode[pc]
			if ins.op == "setglobal" and ins.aux ~= nil then
				local gn = module.constants[ins.aux]
				if type(gn) == "string" then writtenGlobalRuntime[gn] = true end
			end
		end
	end
	for pid in reachProtoSet do
		if pid ~= module.mainId then
			for _, ins in module.protos[pid].code do
				if ins.op == "setglobal" and ins.aux ~= nil then
					local gn = module.constants[ins.aux]
					if type(gn) == "string" then writtenGlobalRuntime[gn] = true end
				end
			end
		end
	end
	local foldGlobals: { [string]: any } = {}
	local foldGlobalNil: { [string]: boolean } = {}
	for _, gn in state.envWriteOrder do
		if not writtenGlobalRuntime[gn] then
			local gv = state.envWrites[gn]
			if isScalar(gv) then
				foldGlobals[gn] = gv
				if gv == nil then foldGlobalNil[gn] = true end
			end
		end
	end

	local baseReg = if state.finishedAtReturn then 0 else mainProto.maxstack
	local nextReg = baseReg
	local function allocReg(): number
		local r = nextReg
		nextReg += 1
		return r
	end

	local regOfOpaque: { [number]: number } = {}
	for oid = 1, state.opaqueCount do
		regOfOpaque[oid] = allocReg()
	end

	local regOfTable: { [number]: number } = {}
	for _, gt in reachTables do
		regOfTable[gt.id] = allocReg()
	end

	local regOfClosure: { [number]: number } = {}
	for _, cl in reachClosures do
		regOfClosure[cl.id] = allocReg()
	end

	local slotOfCell: { [number]: number } = {}
	local openMainCellRegs: { [number]: boolean } = {}
	for _, cell in reachCells do
		if cell.open and cell.frame == mainFrame and not state.finishedAtReturn then
			slotOfCell[cell.id] = cell.reg
			openMainCellRegs[cell.reg] = true
		else
			slotOfCell[cell.id] = allocReg()
		end
	end

	local maxResArgs = 0
	for _, rop in state.residualOps do
		if rop.kind == "call" and rop.args ~= nil and #rop.args > maxResArgs then
			maxResArgs = #rop.args
		end
	end

	local scratchBase = nextReg
	local neededMaxStack = scratchBase + math_max(4, maxResArgs + 2)
	if state.finishedAtReturn then
		local rn = (state.retVals :: any).n or #state.retVals
		if scratchBase + rn > neededMaxStack then
			neededMaxStack = scratchBase + rn
		end
	end
	if neededMaxStack > MAX_REG_LIMIT then
		return emptyRes
	end

	local line0 = (mainCode[1] and mainCode[1].line) or 1
	local emitted: { Insn } = {}
	local function emit(ins: Insn)
		emitted[#emitted + 1] = ins
	end

	local function emitValueInto(reg: number, v: any, allowClosures: boolean)
		if isScalar(v) then
			emit(makeLoadScalar(cpool, reg, v, line0))
		elseif isGOpaque(v) then
			local srcR = regOfOpaque[(v :: GOpaque).id]
			if srcR ~= reg then
				emit({ op = "move", a = reg, b = srcR, line = line0 })
			end
		elseif isGTable(v) then
			local srcR = regOfTable[(v :: GTable).id]
			if srcR ~= reg then
				emit({ op = "move", a = reg, b = srcR, line = line0 })
			end
		elseif isGClosure(v) then
			if allowClosures then
				local srcR = regOfClosure[(v :: GClosure).id]
				if srcR ~= reg then
					emit({ op = "move", a = reg, b = srcR, line = line0 })
				end
			else
				emit({ op = "loadnil", a = reg, line = line0 })
			end
		elseif isGBuiltin(v) then
			local b = v :: GBuiltin
			if b.root == "" then
				local kIdx = ConstantPool.intern(cpool, b.field)
				emit({ op = "getglobal", a = reg, aux = kIdx, line = line0 })
			else
				local rIdx = ConstantPool.intern(cpool, b.root)
				local fIdx = ConstantPool.intern(cpool, b.field)
				emit({ op = "getimport", a = reg, b = rIdx, aux = fIdx, line = line0 })
			end
		elseif isGBuiltinLib(v) then
			local kIdx = ConstantPool.intern(cpool, (v :: GBuiltinLib).root)
			emit({ op = "getglobal", a = reg, aux = kIdx, line = line0 })
		end
	end

	for _, rop in state.residualOps do
		local dst = regOfOpaque[rop.dstId]
		local rline = rop.line
		if rop.kind == "getglobal" then
			local kIdx = ConstantPool.intern(cpool, rop.a :: string)
			emit({ op = "getglobal", a = dst, aux = kIdx, line = rline })
		elseif rop.kind == "getimport" then
			local rIdx = ConstantPool.intern(cpool, rop.a :: string)
			local fIdx = ConstantPool.intern(cpool, rop.b :: string)
			emit({ op = "getimport", a = dst, b = rIdx, aux = fIdx, line = rline })
		elseif rop.kind == "gettablek" then
			local baseR = regOfOpaque[(rop.a :: GOpaque).id]
			local kIdx = ConstantPool.intern(cpool, rop.b :: string)
			emit({ op = "gettablek", a = dst, b = baseR, aux = kIdx, line = rline })
		elseif rop.kind == "gettablen" then
			local baseR = regOfOpaque[(rop.a :: GOpaque).id]
			emit({ op = "gettablen", a = dst, b = baseR, c = rop.b :: number, line = rline })
		elseif rop.kind == "gettable" then
			local baseR = regOfOpaque[(rop.a :: GOpaque).id]
			local keyR = scratchBase
			emitValueInto(keyR, rop.b, false)
			emit({ op = "gettable", a = dst, b = baseR, c = keyR, line = rline })
		elseif rop.kind == "call" then
			local callR = scratchBase
			emitValueInto(callR, rop.a, false)
			local args = rop.args :: { any }
			for i = 1, #args do
				emitValueInto(callR + i, args[i], false)
			end
			emit({ op = "call", a = callR, b = #args + 1, c = 2, line = rline })
			if dst ~= callR then
				emit({ op = "move", a = dst, b = callR, line = rline })
			end
		end
	end

	local tableDoneKeys: { [number]: { [any]: boolean } } = {}
	for _, gt in reachTables do
		local tReg = regOfTable[gt.id]
		local tplEntries: { TableTemplateEntry } = {}
		local done: { [any]: boolean } = {}
		local arrCount = #gt.data
		local hashCount = 0
		for k, v in gt.data do
			if type(k) == "string" and isScalar(v) and v ~= nil then
				tplEntries[#tplEntries + 1] = { key = k, value = v :: ScalarConstant }
				done[k] = true
			elseif not (type(k) == "number" and k >= 1 and k <= arrCount and k == math_floor(k)) then
				hashCount += 1
			end
		end
		if #tplEntries > 0 then
			table_sort(tplEntries, function(x: TableTemplateEntry, y: TableTemplateEntry)
				return x.key < y.key
			end)
			local tpl: TableTemplate = { kind = "tableTemplate", entries = tplEntries }
			local kIdx = ConstantPool.intern(cpool, tpl)
			emit({ op = "duptable", a = tReg, aux = kIdx, line = line0 })
			tableDoneKeys[gt.id] = done
		else
			emit({ op = "newtable", a = tReg, b = math_min(arrCount, 255), c = math_min(hashCount, 255), line = line0 })
		end
	end

	local deferredClosureCells: { { reg: number, cl: GClosure } } = {}
	for _, cell in reachCells do
		local slot = slotOfCell[cell.id]
		local cv = if cell.open then (cell.frame :: Frame).regs[cell.reg] else cell.val
		if isGClosure(cv) then
			emit({ op = "loadnil", a = slot, line = line0 })
			deferredClosureCells[#deferredClosureCells + 1] = { reg = slot, cl = cv :: GClosure }
		else
			emitValueInto(slot, cv, false)
		end
	end

	local protoById: { [number]: Proto } = {}
	for pid, p in module.protos do protoById[pid] = p end
	for _, cp in clonedProtos do protoById[cp.id] = cp end

	for _, cl in reachClosures do
		local tpid = closureTargetProto[cl.id]
		emit({ op = "closure", a = regOfClosure[cl.id], c = tpid - 1, line = line0 })
	end

	for _, item in deferredClosureCells do
		emit({ op = "move", a = item.reg, b = regOfClosure[item.cl.id], line = line0 })
	end

	local tmp0, tmp1, tmp2 = scratchBase, scratchBase + 1, scratchBase + 2
	for _, gt in reachTables do
		local tReg = regOfTable[gt.id]
		local done = tableDoneKeys[gt.id]
		local numKeys: { number } = {}
		local strKeys: { string } = {}
		local otherKeys: { any } = {}
		for k in gt.data do
			if done ~= nil and done[k] then continue end
			if type(k) == "number" then
				numKeys[#numKeys + 1] = k
			elseif type(k) == "string" then
				strKeys[#strKeys + 1] = k
			else
				otherKeys[#otherKeys + 1] = k
			end
		end
		table_sort(numKeys)
		table_sort(strKeys)

		for _, k in numKeys do
			local v = gt.data[k]
			emitValueInto(tmp0, v, true)
			if k >= 1 and k <= 256 and k == math_floor(k) then
				emit({ op = "settablen", a = tmp0, b = tReg, c = k - 1, line = line0 })
			else
				emit(makeLoadScalar(cpool, tmp1, k, line0))
				emit({ op = "settable", a = tmp0, b = tReg, c = tmp1, line = line0 })
			end
		end
		for _, k in strKeys do
			local v = gt.data[k]
			emitValueInto(tmp0, v, true)
			local kIdx = ConstantPool.intern(cpool, k)
			emit({ op = "settablek", a = tmp0, b = tReg, aux = kIdx, line = line0 })
		end
		for _, k in otherKeys do
			local v = gt.data[k]
			emitValueInto(tmp0, v, true)
			emitValueInto(tmp1, k, true)
			emit({ op = "settable", a = tmp0, b = tReg, c = tmp1, line = line0 })
		end
		if #emitted > maxOps then
			return emptyRes
		end
	end

	for _, gt in reachTables do
		if gt.mt ~= nil then
			local tReg = regOfTable[gt.id]
			local mtReg = regOfTable[gt.mt.id]
			local smtIdx = ConstantPool.intern(cpool, "setmetatable")
			emit({ op = "getglobal", a = tmp0, aux = smtIdx, line = line0 })
			emit({ op = "move", a = tmp1, b = tReg, line = line0 })
			emit({ op = "move", a = tmp2, b = mtReg, line = line0 })
			emit({ op = "call", a = tmp0, b = 3, c = 1, line = line0 })
		end
		if gt.frozen then
			local tReg = regOfTable[gt.id]
			local tblIdx = ConstantPool.intern(cpool, "table")
			local frzIdx = ConstantPool.intern(cpool, "freeze")
			emit({ op = "getimport", a = tmp0, b = tblIdx, aux = frzIdx, line = line0 })
			emit({ op = "move", a = tmp1, b = tReg, line = line0 })
			emit({ op = "call", a = tmp0, b = 2, c = 1, line = line0 })
		end
	end

	for _, gname in state.envWriteOrder do
		emitValueInto(tmp0, state.envWrites[gname], true)
		local gIdx = ConstantPool.intern(cpool, gname)
		emit({ op = "setglobal", a = tmp0, aux = gIdx, line = line0 })
	end

	if state.finishedAtReturn then
		local rn = (state.retVals :: any).n or #state.retVals
		for i = 1, rn do
			emitValueInto(scratchBase + i - 1, state.retVals[i], true)
		end
		emit({ op = "return", a = scratchBase, b = rn + 1, line = line0 })
	else
		for _, r in liveMainRegList do
			if not openMainCellRegs[r] then
				emitValueInto(r, mainFrame.regs[r], true)
			end
		end
	end

	if #emitted > maxOps then
		return emptyRes
	end

	local modifiedProtos: { [number]: boolean } = {}
	local foldedGlobals = 0

	local willFoldSomething = false
	for tpid, fm in foldMap do
		local tp = protoById[tpid]
		for _, ins in tp.code do
			if ins.op == "getupval" and ins.b ~= nil then
				if fm[ins.b] ~= nil or (foldHasNil[tpid] ~= nil and foldHasNil[tpid][ins.b]) then
					willFoldSomething = true
					break
				end
			end
		end
		if willFoldSomething then break end
	end
	if not willFoldSomething and next(foldGlobals) ~= nil or next(foldGlobalNil) ~= nil then
		for pid in reachProtoSet do
			local p = protoById[pid]
			local startPc = if pid == module.mainId then cutPc else 1
			for pc = startPc, #p.code do
				local ins = p.code[pc]
				if ins.op == "getglobal" and ins.aux ~= nil then
					local gn = module.constants[ins.aux]
					if type(gn) == "string" and (foldGlobals[gn] ~= nil or foldGlobalNil[gn]) then
						willFoldSomething = true
						break
					end
				end
			end
			if willFoldSomething then break end
		end
	end

	local origPrefixLen = cutPc - 1
	local profitable = state.executedLoopOrCall
		or willFoldSomething
		or (#emitted < origPrefixLen)
		or (state.finishedAtReturn and state.steps > #emitted)
	if not profitable then
		return emptyRes
	end

	for _, cp in clonedProtos do
		module.protos[cp.id] = cp
		modifiedProtos[cp.id] = true
		reachProtoSet[cp.id] = true
	end
	local updatedProtoUvs: { [number]: boolean } = {}
	for _, cl in reachClosures do
		local tpid = closureTargetProto[cl.id]
		if not updatedProtoUvs[tpid] then
			updatedProtoUvs[tpid] = true
			local tp = module.protos[tpid]
			for u, cell in cl.upvals do
				tp.upvals[u] = { kind = "local", index = slotOfCell[cell.id] }
			end
		end
	end

	for tpid, fm in foldMap do
		local tp = module.protos[tpid]
		local nilMap = foldHasNil[tpid]
		for pc, ins in tp.code do
			if ins.op == "getupval" and ins.b ~= nil then
				local ui = ins.b
				if fm[ui] ~= nil or (nilMap ~= nil and nilMap[ui]) then
					local repl = makeLoadScalar(cpool, ins.a :: number, fm[ui], ins.line or line0)
					tp.code[pc] = repl
					foldedUpvals += 1
					modifiedProtos[tpid] = true
				end
			end
		end
	end

	if next(foldGlobals) ~= nil or next(foldGlobalNil) ~= nil then
		for pid in reachProtoSet do
			local p = module.protos[pid]
			local startPc = if pid == module.mainId then cutPc else 1
			for pc = startPc, #p.code do
				local ins = p.code[pc]
				if ins.op == "getglobal" and ins.aux ~= nil then
					local gn = module.constants[ins.aux]
					if type(gn) == "string" and (foldGlobals[gn] ~= nil or foldGlobalNil[gn]) then
						local repl = makeLoadScalar(cpool, ins.a :: number, foldGlobals[gn], ins.line or line0)
						p.code[pc] = repl
						foldedGlobals += 1
						modifiedProtos[pid] = true
					end
				end
			end
		end
	end

	if state.finishedAtReturn then
		mainProto.code = emitted
	else
		local newCode: { Insn } = table_create(#emitted + (mainCount - cutPc + 1)) :: any
		for i = 1, #emitted do
			newCode[i] = emitted[i]
		end
		local delta = #emitted - (cutPc - 1)
		for pc = cutPc, mainCount do
			local ins = mainCode[pc]
			if ins.target ~= nil then
				ins.target = ins.target + delta
			end
			newCode[#newCode + 1] = ins
		end
		mainProto.code = newCode
	end
	if neededMaxStack > mainProto.maxstack then
		mainProto.maxstack = neededMaxStack
	end
	modifiedProtos[module.mainId] = true

	local prunedProtos = 0
	local liveProtos: { [number]: boolean } = { [module.mainId] = true }
	local q: { number } = { module.mainId }
	local qi = 1
	while qi <= #q do
		local pid = q[qi]
		qi += 1
		local p = module.protos[pid]
		for _, ins in p.code do
			if ins.op == "closure" and ins.c ~= nil then
				local cid = ins.c + 1
				if not liveProtos[cid] then
					liveProtos[cid] = true
					q[#q + 1] = cid
				end
			end
		end
	end

	local oldToNewPid: { [number]: number } = {}
	local newProtos: { Proto } = {}
	for pid, p in module.protos do
		if liveProtos[pid] then
			local npid = #newProtos + 1
			oldToNewPid[pid] = npid
			p.id = npid
			newProtos[npid] = p
		else
			prunedProtos += 1
		end
	end
	if prunedProtos > 0 then
		module.protos = newProtos
		module.mainId = oldToNewPid[module.mainId]
		local remappedMod: { [number]: boolean } = {}
		for oldPid, flag in modifiedProtos do
			local npid = oldToNewPid[oldPid]
			if npid ~= nil then remappedMod[npid] = flag end
		end
		modifiedProtos = remappedMod
		for _, p in module.protos do
			for _, ins in p.code do
				if ins.op == "closure" and ins.c ~= nil then
					ins.c = oldToNewPid[ins.c + 1] - 1
				end
			end
		end
	end

	return {
		changed = true,
		modifiedProtos = modifiedProtos,
		stepsExecuted = state.steps,
		cutPc = cutPc,
		finishedAtReturn = state.finishedAtReturn,
		foldedUpvals = foldedUpvals,
		foldedGlobals = foldedGlobals,
		prunedProtos = prunedProtos,
	}
end

return PreEval
