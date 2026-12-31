--!strict
--!native
--!optimize 2

local Constants = require("./Constants")
local Buffer = require("./Buffer")
local Env = require("./Env")

local OP = Constants.OP
local OP_NAME = Constants.OP_NAME
local FE = Constants.FAST_EXPR
local FC = Constants.FAST_CTRL
local F_UNOP_NAME = Constants.FAST_UNOP_NAME
local F_BINOP_NAME = Constants.FAST_BINOP_NAME
local F_CMP_NAME = Constants.FAST_CMP_NAME
local BUILTIN_ID = Constants.BUILTIN_ID
local BUILTIN_ROOT = Constants.BUILTIN_ROOT
local BUILTIN_FIELD = Constants.BUILTIN_FIELD

local getmetatable = getmetatable
local next = next
local rawequal = rawequal
local rawget = rawget
local rawlen = rawlen
local rawset = rawset
local select = select
local setmetatable = setmetatable
local tonumber = tonumber
local tostring = tostring
local type = type
local typeof = typeof

local table_create = table.create
local table_clone = table.clone
local table_freeze = table.freeze
local table_insert = table.insert
local table_pack = table.pack
local table_unpack = table.unpack
local setmetatable_any: (any, any) -> any = setmetatable :: any

local math_abs = math.abs
local math_ceil = math.ceil
local math_cos = math.cos
local math_exp = math.exp
local math_floor = math.floor
local math_log = math.log
local math_max = math.max
local math_min = math.min
local math_round = math.round
local math_sin = math.sin
local math_sqrt = math.sqrt
local math_tan = math.tan

local bit32_band = bit32.band
local bit32_bnot = bit32.bnot
local bit32_bor = bit32.bor
local bit32_btest = bit32.btest
local bit32_bxor = bit32.bxor
local bit32_extract = bit32.extract
local bit32_lrotate = bit32.lrotate
local bit32_lshift = bit32.lshift
local bit32_rrotate = bit32.rrotate
local bit32_rshift = bit32.rshift

local string_byte = string.byte
local string_find = string.find
local string_sub = string.sub

local buffer_readi32 = buffer.readi32
local buffer_readu8 = buffer.readu8
local buffer_readu32 = buffer.readu32
local buffer_writeu8 = buffer.writeu8
local buffer_writeu32 = buffer.writeu32

export type ScalarConstant = nil | boolean | number | string
export type Constant = ScalarConstant | { [string]: ScalarConstant }
export type UpvalDesc = { kind: number, index: number }
export type EnvTable = Env.EnvTable
export type GuestValue = any
export type ClosureFn = (...any) -> ...any
export type Upval = { any }
export type EnvCell = { EnvTable }

export type DLoop = {
	lp: number,
	le: number,
	parentLp: number,
	flags: number,
}

export type DFastExpr = {
	tag: number,
	a: number,
	b: number,
	c: number,
	list: { number }?,
	list2: { number }?,
}

export type DFastCtrl = {
	tag: number,
	line: number,
	a: number,
	b: number,
	c: number,
	d: number,
	e: number,
	list: { number }?,
}

export type DFastPlan = {
	firstLine: number,
	flags: number,
	rootCtrl: number,
	exprs: { DFastExpr },
	ctrls: { DFastCtrl },
}

export type DProto = {
	numparams: number,
	isvararg: boolean,
	maxstack: number,
	flags: number,
	numupvals: number,
	upvals: { UpvalDesc },
	ops: { number },
	insA: { number },
	insB: { GuestValue },
	insC: { GuestValue },
	insAux: { GuestValue },
	insLine: { number },
	insJump: { number },
	count: number,
	loops: { DLoop },
	fastPlan: DFastPlan?,
	stackPool: { { GuestValue } },
}

export type Module = {
	constants: { Constant },
	protos: { DProto },
	mainId: number,
	flags: number,
	usedStdlibRoots: { string },
	chunkname: string?,
	resolved: boolean?,
}

-- Register file layout: [1]=upvals/ret1, [2]=varargs/ret2, [3]=nvarargs/retKind (<0 tailcall),
-- [4]=openUpvals, [5]=top/freelist, [6]=envCell, [7]=selfFn, [8..]=guest registers 1..maxstack.
local REG_BASE = 7
local CHAIN_LIMIT = 64
local MAX_TAIL_ITERS = 20000

type Stack = { GuestValue }
type Handler = (Stack) -> any
type Linker = (Handler, Handler) -> ()
type FactoryFn = (upvals: { Upval }, envCell: EnvCell) -> ClosureFn
type Fast1Maker = (mode: number, onNext: Handler, sA: number, sB: number) -> (Handler, Linker)
type Fast2Maker = (mode: number, onNext: Handler, sA: number, sB: number, sC: number) -> (Handler, Linker)
type Fast2KMaker = (mode: number, onNext: Handler, sA: number, sB: number, k: any) -> (Handler, Linker)
type Fast3Maker = (mode: number, onNext: Handler, sA: number, sB: number, sC: number, sD: number) -> (Handler, Linker)
type Fast3Ret4Maker = (mode: number, onNext: Handler, sA: number, sB: number, sC: number, sD: number) -> (Handler, Linker)
type FastVoid2Maker = (mode: number, onNext: Handler, sB: number, sC: number) -> (Handler, Linker)
type FastVoid3Maker = (mode: number, onNext: Handler, sB: number, sC: number, sD: number) -> (Handler, Linker)

local EMPTY_VARARGS: { GuestValue } = {}
table_freeze(EMPTY_VARARGS)

local NO_UPVALS: { Upval } = {}
table_freeze(NO_UPVALS)

local function UNLINKED(_a: Handler, _b: Handler) end

local function LATCH(_S: Stack): any
	return false
end

local Vm = {}

local errState: { any } = { 0, '[string "?"]' }
local userErrorFlag = false
local currentEnvCell: EnvCell? = nil
local envStack: { EnvCell } = {}
local envStackTop = 0

local closureEnvMap: { [any]: EnvCell } = {}
setmetatable(closureEnvMap, { __mode = "k" })

function Vm.currentLine(): number
	return errState[1]
end

function Vm.currentPosition(): string
	return `{errState[2]}:{errState[1]}: `
end

Vm.positionString = Vm.currentPosition

function Vm.setChunkname(name: string)
	errState[2] = name
end

function Vm.markUserError()
	userErrorFlag = true
end

function Vm.currentEnv(): EnvTable?
	return if currentEnvCell ~= nil then currentEnvCell[1] else nil
end

function Vm.envCellAtLevel(level: number): EnvCell?
	local idx = envStackTop - (level - 1)
	if idx >= 1 and idx <= envStackTop then
		return envStack[idx]
	end
	return nil
end

function Vm.getClosureEnv(fn: ClosureFn): EnvTable?
	local cell = closureEnvMap[fn]
	return if cell ~= nil then cell[1] else nil
end

function Vm.setClosureEnv(fn: ClosureFn, newenv: EnvTable): boolean
	local cell = closureEnvMap[fn]
	if cell ~= nil then
		cell[1] = newenv
		return true
	end
	return false
end

function Vm.depthSnapshot(): (number, number)
	return 0, envStackTop
end

function Vm.resetDepth(_savedDepth: number, savedEnvTop: number)
	for i = envStackTop, savedEnvTop + 1, -1 do
		envStack[i] = nil
	end
	envStackTop = savedEnvTop
	currentEnvCell = if envStackTop > 0 then envStack[envStackTop] else nil
end

function Vm.decorateError(msg: any): any
	if userErrorFlag then
		userErrorFlag = false
		return msg
	end
	if type(msg) ~= "string" then
		return msg
	end
	local cn = errState[2]
	if string_sub(msg, 1, #cn + 1) == cn .. ":" then
		return msg
	end
	local attemptPos = string_find(msg, "attempt to ", 1, true)
	if attemptPos ~= nil then
		return `{cn}:{errState[1]}: {string_sub(msg, attemptPos)}`
	end
	if string_sub(msg, 1, 5) == "'for'" or msg == "stack overflow" then
		return `{cn}:{errState[1]}: {msg}`
	end
	return msg
end

local AD_FORM = Constants.AD_FORM_ID
local B_KIND = Constants.B_KIND_ID
local C_KIND = Constants.C_KIND_ID
local AUX_FMT = Constants.AUX_FMT_ID

local SHIFT_B: { [number]: boolean } = {}
local SHIFT_C: { [number]: boolean } = {}
local CONST_B: { [number]: boolean } = {}
local CONST_C: { [number]: boolean } = {}
for op = 0, 255 do
	local bk = B_KIND[op]
	local ck = C_KIND[op]
	SHIFT_B[op] = bk ~= nil
	SHIFT_C[op] = ck ~= nil
	CONST_B[op] = bk == "k"
	CONST_C[op] = ck == "k"
end

function Vm.remapOperands(op: number, a: number, b: number, c: number): (number, number, number)
	return a + 1,
		if SHIFT_B[op] then b + 1 else b,
		if SHIFT_C[op] then c + 1 else c
end

function Vm.remapAux(op: number, aux: number): number
	local fmt = AUX_FMT[op]
	if fmt == "k" or fmt == "r" or fmt == "i" then
		return aux + 1
	end
	return aux
end

local function resolveModuleConstants(module: Module)
	if module.resolved then
		return
	end
	local constants = module.constants
	for _, proto in module.protos do
		local count = proto.count
		local ops = proto.ops
		local insB = proto.insB
		local insC = proto.insC
		local insAux = proto.insAux
		for i = 1, count do
			local op = ops[i]
			if op == OP.loadk then
				ops[i] = OP.loadn
				insC[i] = constants[insC[i]]
			elseif op == OP.loadkx then
				ops[i] = OP.loadn
				insC[i] = constants[insAux[i]]
				insAux[i] = -1
			elseif op == OP.loadnil then
				ops[i] = OP.loadn
				insC[i] = nil
			elseif op == OP.loadbool then
				ops[i] = OP.loadn
				insC[i] = insB[i] ~= 0
			elseif op == OP.getglobalx then
				ops[i] = OP.getglobal
				insC[i] = constants[insAux[i]]
				insAux[i] = -1
			elseif op == OP.setglobalx then
				ops[i] = OP.setglobal
				insC[i] = constants[insAux[i]]
				insAux[i] = -1
			elseif op == OP.gettablekx then
				ops[i] = OP.gettablek
				insC[i] = constants[insAux[i]]
				insAux[i] = -1
			elseif op == OP.settablekx then
				ops[i] = OP.settablek
				insC[i] = constants[insAux[i]]
				insAux[i] = -1
			elseif op == OP.selfx then
				ops[i] = OP.self
				insC[i] = constants[insAux[i]]
				insAux[i] = -1
			elseif op == OP.getimportx then
				ops[i] = OP.getimport
				insB[i] = constants[insB[i]]
				insC[i] = constants[insAux[i]]
				insAux[i] = -1
			elseif op == OP.gettablen2 then
				ops[i] = OP.gettablek2
			else
				if CONST_B[op] then insB[i] = constants[insB[i]] end
				if CONST_C[op] then insC[i] = constants[insC[i]] end
				if AUX_FMT[op] == "k" then insAux[i] = constants[insAux[i]] end
			end
		end
	end
	module.resolved = true
end

local function readFastPlan(buf: Buffer.Buffer): DFastPlan
	local firstLine = Buffer.readu32(buf)
	local flags = Buffer.readu8(buf)
	local rootCtrl = Buffer.readu32(buf)

	local nExprs = Buffer.readu32(buf)
	local exprs: { DFastExpr } = table_create(nExprs) :: { DFastExpr }
	for i = 1, nExprs do
		local tag = Buffer.readu8(buf)
		local a, b, c = 0, 0, 0
		local list: { number }? = nil
		local list2: { number }? = nil
		if tag == FE.SLOT or tag == FE.UPVAL then
			a = Buffer.readu8(buf)
		elseif tag == FE.CONST or tag == FE.GLOBAL then
			a = Buffer.readu32(buf)
		elseif tag == FE.UPVAL_FIELD or tag == FE.SLOT_FIELD then
			a = Buffer.readu8(buf)
			b = Buffer.readu32(buf)
		elseif tag == FE.INDEX then
			a = Buffer.readu32(buf)
			b = Buffer.readu32(buf)
		elseif tag == FE.UNOP or tag == FE.FAST1 then
			a = Buffer.readu8(buf)
			b = Buffer.readu32(buf)
		elseif tag == FE.BINOP or tag == FE.FAST2 then
			a = Buffer.readu8(buf)
			b = Buffer.readu32(buf)
			c = Buffer.readu32(buf)
		elseif tag == FE.MULADD or tag == FE.MULSUB then
			a = Buffer.readu32(buf)
			b = Buffer.readu32(buf)
			c = Buffer.readu32(buf)
		elseif tag == FE.SELF_CALL or tag == FE.ARR then
			local n = Buffer.readu8(buf)
			local arr: { number } = table_create(n) :: { number }
			for j = 1, n do arr[j] = Buffer.readu32(buf) end
			list = arr
		elseif tag == FE.CALL then
			a = Buffer.readu32(buf)
			local n = Buffer.readu8(buf)
			local arr: { number } = table_create(n) :: { number }
			for j = 1, n do arr[j] = Buffer.readu32(buf) end
			list = arr
		elseif tag == FE.MAP then
			local n = Buffer.readu8(buf)
			local ks: { number } = table_create(n) :: { number }
			local vs: { number } = table_create(n) :: { number }
			for j = 1, n do
				ks[j] = Buffer.readu32(buf)
				vs[j] = Buffer.readu32(buf)
			end
			list = ks
			list2 = vs
		end
		exprs[i] = { tag = tag, a = a, b = b, c = c, list = list, list2 = list2 }
	end

	local nCtrls = Buffer.readu32(buf)
	local ctrls: { DFastCtrl } = table_create(nCtrls) :: { DFastCtrl }
	for i = 1, nCtrls do
		local tag = Buffer.readu8(buf)
		local line = Buffer.readu32(buf)
		local a, b, c, d, e = 0, 0, 0, 0, 0
		local list: { number }? = nil
		if tag == FC.RET1 then
			a = Buffer.readu32(buf)
		elseif tag == FC.RET2 then
			a = Buffer.readu32(buf)
			b = Buffer.readu32(buf)
		elseif tag == FC.TAILCALL then
			a = Buffer.readi32(buf)
			local n = Buffer.readu8(buf)
			local arr: { number } = table_create(n) :: { number }
			for j = 1, n do arr[j] = Buffer.readu32(buf) end
			list = arr
		elseif tag == FC.TAILCALL_OPEN then
			a = Buffer.readu32(buf)
			b = Buffer.readu32(buf)
			local n = Buffer.readu8(buf)
			local arr: { number } = table_create(n) :: { number }
			for j = 1, n do arr[j] = Buffer.readu32(buf) end
			list = arr
		elseif tag == FC.TAILSELF then
			local n = Buffer.readu8(buf)
			local arr: { number } = table_create(n) :: { number }
			for j = 1, n do arr[j] = Buffer.readu32(buf) end
			list = arr
		elseif tag == FC.IF then
			a = Buffer.readu8(buf)
			b = Buffer.readu32(buf)
			c = Buffer.readu32(buf)
			d = Buffer.readu32(buf)
			e = Buffer.readu32(buf)
		elseif tag == FC.LET then
			a = Buffer.readu8(buf)
			b = Buffer.readu32(buf)
			c = Buffer.readu32(buf)
		elseif tag == FC.LET_OPEN_CALL then
			a = Buffer.readu8(buf)
			b = Buffer.readu32(buf)
			c = Buffer.readu32(buf)
			d = Buffer.readu32(buf)
			local n = Buffer.readu8(buf)
			local arr: { number } = table_create(n) :: { number }
			for j = 1, n do arr[j] = Buffer.readu32(buf) end
			list = arr
		elseif tag == FC.VOID_CALL then
			a = Buffer.readu32(buf)
			e = Buffer.readu32(buf)
		elseif tag == FC.VOID_OPEN_CALL then
			a = Buffer.readu32(buf)
			b = Buffer.readu32(buf)
			e = Buffer.readu32(buf)
			local n = Buffer.readu8(buf)
			local arr: { number } = table_create(n) :: { number }
			for j = 1, n do arr[j] = Buffer.readu32(buf) end
			list = arr
		elseif tag == FC.SET_FIELD or tag == FC.SET_INDEX then
			a = Buffer.readu32(buf)
			b = Buffer.readu32(buf)
			c = Buffer.readu32(buf)
			e = Buffer.readu32(buf)
		end
		ctrls[i] = { tag = tag, line = line, a = a, b = b, c = c, d = d, e = e, list = list }
	end

	return {
		firstLine = firstLine,
		flags = flags,
		rootCtrl = rootCtrl,
		exprs = exprs,
		ctrls = ctrls,
	}
end

function Vm.deserialize(bc: buffer, resolve: boolean?): Module
	local buf = Buffer.reader(bc)

	local magic = Buffer.readu32(buf)
	assert(magic == Constants.MAGIC, "Lamia: bad bytecode magic")
	local version = Buffer.readu8(buf)
	assert(version == Constants.VERSION, "Lamia: unsupported bytecode version")

	local moduleFlags = Buffer.readu8(buf)
	local nUsedRoots = Buffer.readu8(buf)
	local usedStdlibRoots: { string } = table_create(nUsedRoots) :: { string }
	for i = 1, nUsedRoots do
		usedStdlibRoots[i] = Buffer.readstring(buf)
	end

	local nconsts = Buffer.readu32(buf)
	local constants: { Constant } = {}
	local function readScalar(tag: number): ScalarConstant
		if tag == Constants.K_NIL then
			return nil
		elseif tag == Constants.K_BOOLEAN then
			return Buffer.readu8(buf) ~= 0
		elseif tag == Constants.K_NUMBER then
			return Buffer.readf64(buf)
		elseif tag == Constants.K_STRING then
			return Buffer.readstring(buf)
		else
			error(`Lamia: bad scalar constant tag {tag}`)
			return nil
		end
	end
	for i = 1, nconsts do
		local tag = Buffer.readu8(buf)
		if tag == Constants.K_TABLE then
			local template: { [string]: ScalarConstant } = {}
			local count = Buffer.readu32(buf)
			for _ = 1, count do
				local key = Buffer.readstring(buf)
				local value = readScalar(Buffer.readu8(buf))
				template[key] = value
			end
			constants[i] = template
		else
			constants[i] = readScalar(tag)
		end
	end

	local nprotos = Buffer.readu32(buf)
	local mainId = Buffer.readu32(buf)
	local protos: { DProto } = {}

	for p = 1, nprotos do
		local numparams = Buffer.readu32(buf)
		local isvararg = Buffer.readu8(buf) ~= 0
		local maxstack = Buffer.readu32(buf)
		local protoFlags = Buffer.readu8(buf)

		local numupvals = Buffer.readu32(buf)
		local upvals: { UpvalDesc } = {}
		for u = 1, numupvals do
			local kind = Buffer.readu8(buf)
			local index = Buffer.readu32(buf)
			if kind == 0 then index += 1 end
			upvals[u] = { kind = kind, index = index }
		end

		local totalWords = Buffer.readu32(buf)
		local instructionCount = math_min(totalWords, buffer_readu32(bc, buf.cursor + totalWords * 4))
		local ops: { number } = table_create(instructionCount, 0)
		local insA: { number } = table_create(instructionCount, 0)
		local insB: { GuestValue } = table_create(instructionCount)
		local insC: { GuestValue } = table_create(instructionCount)
		local insAux: { GuestValue } = table_create(instructionCount)
		local count = 0
		local cursor = buf.cursor
		local wordsEnd = cursor + totalWords * 4
		if resolve then
			while cursor < wordsEnd do
				local word = buffer_readu32(bc, cursor)
				cursor += 4
				local op = bit32_band(word, 255)
				count += 1
				insA[count] = bit32_extract(word, 8, 8) + 1
				if op == OP.loadk then
					ops[count] = OP.loadn
					insB[count] = 0
					insC[count] = constants[bit32_extract(word, 16, 16) + 1]
					insAux[count] = -1
				elseif op == OP.loadkx then
					local aux = buffer_readu32(bc, cursor)
					cursor += 4
					ops[count] = OP.loadn
					insB[count] = 0
					insC[count] = constants[aux + 1]
					insAux[count] = -1
				elseif op == OP.loadnil then
					ops[count] = OP.loadn
					insB[count] = 0
					insC[count] = nil
					insAux[count] = -1
				elseif op == OP.loadbool then
					ops[count] = OP.loadn
					insB[count] = 0
					insC[count] = bit32_extract(word, 16, 8) ~= 0
					insAux[count] = -1
				elseif op == OP.getglobalx then
					local aux = buffer_readu32(bc, cursor)
					cursor += 4
					ops[count] = OP.getglobal
					insB[count] = 0
					insC[count] = constants[aux + 1]
					insAux[count] = -1
				elseif op == OP.setglobalx then
					local aux = buffer_readu32(bc, cursor)
					cursor += 4
					ops[count] = OP.setglobal
					insB[count] = 0
					insC[count] = constants[aux + 1]
					insAux[count] = -1
				elseif op == OP.gettablekx then
					local aux = buffer_readu32(bc, cursor)
					cursor += 4
					ops[count] = OP.gettablek
					insB[count] = bit32_extract(word, 16, 8) + 1
					insC[count] = constants[aux + 1]
					insAux[count] = -1
				elseif op == OP.settablekx then
					local aux = buffer_readu32(bc, cursor)
					cursor += 4
					ops[count] = OP.settablek
					insB[count] = bit32_extract(word, 16, 8) + 1
					insC[count] = constants[aux + 1]
					insAux[count] = -1
				elseif op == OP.selfx then
					local aux = buffer_readu32(bc, cursor)
					cursor += 4
					ops[count] = OP.self
					insB[count] = bit32_extract(word, 16, 8) + 1
					insC[count] = constants[aux + 1]
					insAux[count] = -1
				elseif op == OP.getimportx then
					local aux = buffer_readu32(bc, cursor)
					cursor += 4
					ops[count] = OP.getimport
					insB[count] = constants[bit32_extract(word, 16, 8) + 1]
					insC[count] = constants[aux + 1]
					insAux[count] = -1
				else
					ops[count] = if op == OP.gettablen2 then OP.gettablek2 else op
					local b: GuestValue
					local c: GuestValue
					if AD_FORM[op] then
						local d = bit32_extract(word, 16, 16)
						if d >= 32768 then d -= 65536 end
						b = 0
						if CONST_C[op] then
							c = constants[d + 1]
						elseif SHIFT_C[op] then
							c = d + 1
						else
							c = d
						end
					else
						b = bit32_extract(word, 16, 8)
						c = bit32_extract(word, 24, 8)
						if CONST_B[op] then
							b = constants[b + 1]
						elseif SHIFT_B[op] then
							b += 1
						end
						if CONST_C[op] then
							c = constants[c + 1]
						elseif SHIFT_C[op] then
							c += 1
						end
					end
					insB[count] = b
					insC[count] = c
					local fmt = AUX_FMT[op]
					if fmt ~= nil then
						local aux = buffer_readu32(bc, cursor)
						cursor += 4
						if fmt == "k" then
							insAux[count] = constants[aux + 1]
						elseif fmt == "r" or fmt == "i" then
							insAux[count] = aux + 1
						else
							insAux[count] = aux
						end
					else
						insAux[count] = -1
					end
				end
			end
		else
			while cursor < wordsEnd do
				local word = buffer_readu32(bc, cursor)
				cursor += 4
				local op = bit32_band(word, 255)
				count += 1
				ops[count] = op
				local b: number
				local c: number
				if AD_FORM[op] then
					local d = bit32_extract(word, 16, 16)
					if d >= 32768 then d -= 65536 end
					b = 0
					c = if SHIFT_C[op] then d + 1 else d
				else
					b = bit32_extract(word, 16, 8)
					c = bit32_extract(word, 24, 8)
					if SHIFT_B[op] then b += 1 end
					if SHIFT_C[op] then c += 1 end
				end
				insA[count] = bit32_extract(word, 8, 8) + 1
				insB[count] = b
				insC[count] = c
				local fmt = AUX_FMT[op]
				if fmt ~= nil then
					local aux = buffer_readu32(bc, cursor)
					cursor += 4
					insAux[count] = if fmt == "k" or fmt == "r" or fmt == "i" then aux + 1 else aux
				else
					insAux[count] = -1
				end
			end
		end

		local nlines = buffer_readu32(bc, cursor)
		cursor += 4
		local insLine: { number } = table_create(nlines, 0)
		local runs = buffer_readu32(bc, cursor)
		cursor += 4
		local at = 0
		for _ = 1, runs do
			local line = buffer_readu32(bc, cursor)
			local length = buffer_readu32(bc, cursor + 4)
			cursor += 8
			for j = at + 1, math_min(at + length, nlines) do
				insLine[j] = line
			end
			at += length
		end

		local insJump = table_create(nlines, 0)
		local jumps = buffer_readu32(bc, cursor)
		cursor += 4
		for _ = 1, jumps do
			local index = buffer_readu32(bc, cursor)
			insJump[index] = buffer_readi32(bc, cursor + 4)
			cursor += 8
		end
		buf.cursor = cursor

		local nLoops = Buffer.readu32(buf)
		local loops: { DLoop } = table_create(nLoops) :: { DLoop }
		for i = 1, nLoops do
			local lp = Buffer.readu32(buf)
			local le = Buffer.readu32(buf)
			local parentLp = Buffer.readu32(buf)
			local lflags = Buffer.readu8(buf)
			loops[i] = { lp = lp, le = le, parentLp = parentLp, flags = lflags }
		end

		local fastPlan: DFastPlan? = nil
		if Buffer.readu8(buf) ~= 0 then
			fastPlan = readFastPlan(buf)
		end

		protos[p] = {
			numparams = numparams,
			isvararg = isvararg,
			maxstack = maxstack,
			flags = protoFlags,
			numupvals = numupvals,
			upvals = upvals,
			ops = ops,
			insA = insA,
			insB = insB,
			insC = insC,
			insAux = insAux,
			insLine = insLine,
			insJump = insJump,
			count = count,
			loops = loops,
			fastPlan = fastPlan,
			stackPool = {},
		}
	end

	return {
		constants = constants,
		protos = protos,
		mainId = mainId,
		flags = moduleFlags,
		usedStdlibRoots = usedStdlibRoots,
		resolved = resolve == true,
	}
end

-- Immutable stdlib locals let Luau emit LOP_FASTCALL* inside hot handlers; cold builtins fall back to BUILTIN_FN.
local function buildBuiltinTables()
	local FAST1: { [number]: Fast1Maker } = {}
	local FAST2: { [number]: Fast2Maker } = {}
	local FAST2K: { [number]: Fast2KMaker } = {}
	local FAST3: { [number]: Fast3Maker } = {}
	local FAST3_RET4: { [number]: Fast3Maker } = {}
	local FAST_VOID2: { [number]: FastVoid2Maker } = {}
	local FAST_VOID3: { [number]: FastVoid3Maker } = {}

	local function addF1(key: number, maker: Fast1Maker) FAST1[key] = maker end
	local function addF2(key: number, maker: Fast2Maker) FAST2[key] = maker end
	local function addF2K(key: number, maker: Fast2KMaker) FAST2K[key] = maker end
	local function addF3(key: number, maker: Fast3Maker) FAST3[key] = maker end

	addF1(BUILTIN_ID["math.abs"], function(mode: number, onNext: Handler, sA: number, sB: number): (Handler, Linker)
		if mode == 1 then
			return function(S: Stack): any
				S[sA] = math_abs(S[sB])
				return onNext(S)
			end, UNLINKED
		elseif mode == 2 then
			return function(S: Stack): any
				S[sA] = math_abs(S[sB])
				return false
			end, UNLINKED
		end
		local n = onNext
		return function(S: Stack): any
			S[sA] = math_abs(S[sB])
			return n
		end, function(x: Handler, _t: Handler) n = x end
	end)
	addF1(BUILTIN_ID["math.floor"], function(mode: number, onNext: Handler, sA: number, sB: number): (Handler, Linker)
		if mode == 1 then
			return function(S: Stack): any
				S[sA] = math_floor(S[sB])
				return onNext(S)
			end, UNLINKED
		elseif mode == 2 then
			return function(S: Stack): any
				S[sA] = math_floor(S[sB])
				return false
			end, UNLINKED
		end
		local n = onNext
		return function(S: Stack): any
			S[sA] = math_floor(S[sB])
			return n
		end, function(x: Handler, _t: Handler) n = x end
	end)
	addF1(BUILTIN_ID["math.sqrt"], function(mode: number, onNext: Handler, sA: number, sB: number): (Handler, Linker)
		if mode == 1 then
			return function(S: Stack): any
				S[sA] = math_sqrt(S[sB])
				return onNext(S)
			end, UNLINKED
		elseif mode == 2 then
			return function(S: Stack): any
				S[sA] = math_sqrt(S[sB])
				return false
			end, UNLINKED
		end
		local n = onNext
		return function(S: Stack): any
			S[sA] = math_sqrt(S[sB])
			return n
		end, function(x: Handler, _t: Handler) n = x end
	end)
	addF1(BUILTIN_ID["math.sin"], function(mode: number, onNext: Handler, sA: number, sB: number): (Handler, Linker)
		if mode == 1 then
			return function(S: Stack): any
				S[sA] = math_sin(S[sB])
				return onNext(S)
			end, UNLINKED
		elseif mode == 2 then
			return function(S: Stack): any
				S[sA] = math_sin(S[sB])
				return false
			end, UNLINKED
		end
		local n = onNext
		return function(S: Stack): any
			S[sA] = math_sin(S[sB])
			return n
		end, function(x: Handler, _t: Handler) n = x end
	end)
	addF1(BUILTIN_ID["math.cos"], function(mode: number, onNext: Handler, sA: number, sB: number): (Handler, Linker)
		if mode == 1 then
			return function(S: Stack): any
				S[sA] = math_cos(S[sB])
				return onNext(S)
			end, UNLINKED
		elseif mode == 2 then
			return function(S: Stack): any
				S[sA] = math_cos(S[sB])
				return false
			end, UNLINKED
		end
		local n = onNext
		return function(S: Stack): any
			S[sA] = math_cos(S[sB])
			return n
		end, function(x: Handler, _t: Handler) n = x end
	end)
	addF1(BUILTIN_ID["bit32.bnot"], function(mode: number, onNext: Handler, sA: number, sB: number): (Handler, Linker)
		if mode == 1 then
			return function(S: Stack): any
				S[sA] = bit32_bnot(S[sB])
				return onNext(S)
			end, UNLINKED
		elseif mode == 2 then
			return function(S: Stack): any
				S[sA] = bit32_bnot(S[sB])
				return false
			end, UNLINKED
		end
		local n = onNext
		return function(S: Stack): any
			S[sA] = bit32_bnot(S[sB])
			return n
		end, function(x: Handler, _t: Handler) n = x end
	end)
	addF1(BUILTIN_ID["string.byte"], function(mode: number, onNext: Handler, sA: number, sB: number): (Handler, Linker)
		if mode == 1 then
			return function(S: Stack): any
				S[sA] = string_byte(S[sB])
				return onNext(S)
			end, UNLINKED
		elseif mode == 2 then
			return function(S: Stack): any
				S[sA] = string_byte(S[sB])
				return false
			end, UNLINKED
		end
		local n = onNext
		return function(S: Stack): any
			S[sA] = string_byte(S[sB])
			return n
		end, function(x: Handler, _t: Handler) n = x end
	end)

	addF2(BUILTIN_ID["math.min"], function(mode: number, onNext: Handler, sA: number, sB: number, sC: number): (Handler, Linker)
		if mode == 1 then
			return function(S: Stack): any
				S[sA] = math_min(S[sB], S[sC])
				return onNext(S)
			end, UNLINKED
		elseif mode == 2 then
			return function(S: Stack): any
				S[sA] = math_min(S[sB], S[sC])
				return false
			end, UNLINKED
		end
		local n = onNext
		return function(S: Stack): any
			S[sA] = math_min(S[sB], S[sC])
			return n
		end, function(x: Handler, _t: Handler) n = x end
	end)
	addF2(BUILTIN_ID["math.max"], function(mode: number, onNext: Handler, sA: number, sB: number, sC: number): (Handler, Linker)
		if mode == 1 then
			return function(S: Stack): any
				S[sA] = math_max(S[sB], S[sC])
				return onNext(S)
			end, UNLINKED
		elseif mode == 2 then
			return function(S: Stack): any
				S[sA] = math_max(S[sB], S[sC])
				return false
			end, UNLINKED
		end
		local n = onNext
		return function(S: Stack): any
			S[sA] = math_max(S[sB], S[sC])
			return n
		end, function(x: Handler, _t: Handler) n = x end
	end)
	addF2(BUILTIN_ID["bit32.band"], function(mode: number, onNext: Handler, sA: number, sB: number, sC: number): (Handler, Linker)
		if mode == 1 then
			return function(S: Stack): any
				S[sA] = bit32_band(S[sB], S[sC])
				return onNext(S)
			end, UNLINKED
		elseif mode == 2 then
			return function(S: Stack): any
				S[sA] = bit32_band(S[sB], S[sC])
				return false
			end, UNLINKED
		end
		local n = onNext
		return function(S: Stack): any
			S[sA] = bit32_band(S[sB], S[sC])
			return n
		end, function(x: Handler, _t: Handler) n = x end
	end)
	addF2(BUILTIN_ID["bit32.bor"], function(mode: number, onNext: Handler, sA: number, sB: number, sC: number): (Handler, Linker)
		if mode == 1 then
			return function(S: Stack): any
				S[sA] = bit32_bor(S[sB], S[sC])
				return onNext(S)
			end, UNLINKED
		elseif mode == 2 then
			return function(S: Stack): any
				S[sA] = bit32_bor(S[sB], S[sC])
				return false
			end, UNLINKED
		end
		local n = onNext
		return function(S: Stack): any
			S[sA] = bit32_bor(S[sB], S[sC])
			return n
		end, function(x: Handler, _t: Handler) n = x end
	end)
	addF2(BUILTIN_ID["bit32.bxor"], function(mode: number, onNext: Handler, sA: number, sB: number, sC: number): (Handler, Linker)
		if mode == 1 then
			return function(S: Stack): any
				S[sA] = bit32_bxor(S[sB], S[sC])
				return onNext(S)
			end, UNLINKED
		elseif mode == 2 then
			return function(S: Stack): any
				S[sA] = bit32_bxor(S[sB], S[sC])
				return false
			end, UNLINKED
		end
		local n = onNext
		return function(S: Stack): any
			S[sA] = bit32_bxor(S[sB], S[sC])
			return n
		end, function(x: Handler, _t: Handler) n = x end
	end)
	addF2(BUILTIN_ID["bit32.lshift"], function(mode: number, onNext: Handler, sA: number, sB: number, sC: number): (Handler, Linker)
		if mode == 1 then
			return function(S: Stack): any
				S[sA] = bit32_lshift(S[sB], S[sC])
				return onNext(S)
			end, UNLINKED
		elseif mode == 2 then
			return function(S: Stack): any
				S[sA] = bit32_lshift(S[sB], S[sC])
				return false
			end, UNLINKED
		end
		local n = onNext
		return function(S: Stack): any
			S[sA] = bit32_lshift(S[sB], S[sC])
			return n
		end, function(x: Handler, _t: Handler) n = x end
	end)
	addF2(BUILTIN_ID["bit32.rshift"], function(mode: number, onNext: Handler, sA: number, sB: number, sC: number): (Handler, Linker)
		if mode == 1 then
			return function(S: Stack): any
				S[sA] = bit32_rshift(S[sB], S[sC])
				return onNext(S)
			end, UNLINKED
		elseif mode == 2 then
			return function(S: Stack): any
				S[sA] = bit32_rshift(S[sB], S[sC])
				return false
			end, UNLINKED
		end
		local n = onNext
		return function(S: Stack): any
			S[sA] = bit32_rshift(S[sB], S[sC])
			return n
		end, function(x: Handler, _t: Handler) n = x end
	end)
	addF2(BUILTIN_ID["bit32.lrotate"], function(mode: number, onNext: Handler, sA: number, sB: number, sC: number): (Handler, Linker)
		if mode == 1 then
			return function(S: Stack): any
				S[sA] = bit32_lrotate(S[sB], S[sC])
				return onNext(S)
			end, UNLINKED
		elseif mode == 2 then
			return function(S: Stack): any
				S[sA] = bit32_lrotate(S[sB], S[sC])
				return false
			end, UNLINKED
		end
		local n = onNext
		return function(S: Stack): any
			S[sA] = bit32_lrotate(S[sB], S[sC])
			return n
		end, function(x: Handler, _t: Handler) n = x end
	end)
	addF2(BUILTIN_ID["bit32.rrotate"], function(mode: number, onNext: Handler, sA: number, sB: number, sC: number): (Handler, Linker)
		if mode == 1 then
			return function(S: Stack): any
				S[sA] = bit32_rrotate(S[sB], S[sC])
				return onNext(S)
			end, UNLINKED
		elseif mode == 2 then
			return function(S: Stack): any
				S[sA] = bit32_rrotate(S[sB], S[sC])
				return false
			end, UNLINKED
		end
		local n = onNext
		return function(S: Stack): any
			S[sA] = bit32_rrotate(S[sB], S[sC])
			return n
		end, function(x: Handler, _t: Handler) n = x end
	end)
	addF2(BUILTIN_ID["string.byte"], function(mode: number, onNext: Handler, sA: number, sB: number, sC: number): (Handler, Linker)
		if mode == 1 then
			return function(S: Stack): any
				S[sA] = string_byte(S[sB], S[sC])
				return onNext(S)
			end, UNLINKED
		elseif mode == 2 then
			return function(S: Stack): any
				S[sA] = string_byte(S[sB], S[sC])
				return false
			end, UNLINKED
		end
		local n = onNext
		return function(S: Stack): any
			S[sA] = string_byte(S[sB], S[sC])
			return n
		end, function(x: Handler, _t: Handler) n = x end
	end)
	addF2(BUILTIN_ID["buffer.readu8"], function(mode: number, onNext: Handler, sA: number, sB: number, sC: number): (Handler, Linker)
		if mode == 1 then
			return function(S: Stack): any
				S[sA] = buffer_readu8(S[sB], S[sC])
				return onNext(S)
			end, UNLINKED
		elseif mode == 2 then
			return function(S: Stack): any
				S[sA] = buffer_readu8(S[sB], S[sC])
				return false
			end, UNLINKED
		end
		local n = onNext
		return function(S: Stack): any
			S[sA] = buffer_readu8(S[sB], S[sC])
			return n
		end, function(x: Handler, _t: Handler) n = x end
	end)
	addF2(BUILTIN_ID["buffer.readu32"], function(mode: number, onNext: Handler, sA: number, sB: number, sC: number): (Handler, Linker)
		if mode == 1 then
			return function(S: Stack): any
				S[sA] = buffer_readu32(S[sB], S[sC])
				return onNext(S)
			end, UNLINKED
		elseif mode == 2 then
			return function(S: Stack): any
				S[sA] = buffer_readu32(S[sB], S[sC])
				return false
			end, UNLINKED
		end
		local n = onNext
		return function(S: Stack): any
			S[sA] = buffer_readu32(S[sB], S[sC])
			return n
		end, function(x: Handler, _t: Handler) n = x end
	end)

	addF2K(BUILTIN_ID["bit32.band"], function(mode: number, onNext: Handler, sA: number, sB: number, K: any): (Handler, Linker)
		if mode == 1 then
			return function(S: Stack): any
				S[sA] = bit32_band(S[sB], K)
				return onNext(S)
			end, UNLINKED
		elseif mode == 2 then
			return function(S: Stack): any
				S[sA] = bit32_band(S[sB], K)
				return false
			end, UNLINKED
		end
		local n = onNext
		return function(S: Stack): any
			S[sA] = bit32_band(S[sB], K)
			return n
		end, function(x: Handler, _t: Handler) n = x end
	end)
	addF2K(BUILTIN_ID["bit32.bor"], function(mode: number, onNext: Handler, sA: number, sB: number, K: any): (Handler, Linker)
		if mode == 1 then
			return function(S: Stack): any
				S[sA] = bit32_bor(S[sB], K)
				return onNext(S)
			end, UNLINKED
		elseif mode == 2 then
			return function(S: Stack): any
				S[sA] = bit32_bor(S[sB], K)
				return false
			end, UNLINKED
		end
		local n = onNext
		return function(S: Stack): any
			S[sA] = bit32_bor(S[sB], K)
			return n
		end, function(x: Handler, _t: Handler) n = x end
	end)
	addF2K(BUILTIN_ID["bit32.bxor"], function(mode: number, onNext: Handler, sA: number, sB: number, K: any): (Handler, Linker)
		if mode == 1 then
			return function(S: Stack): any
				S[sA] = bit32_bxor(S[sB], K)
				return onNext(S)
			end, UNLINKED
		elseif mode == 2 then
			return function(S: Stack): any
				S[sA] = bit32_bxor(S[sB], K)
				return false
			end, UNLINKED
		end
		local n = onNext
		return function(S: Stack): any
			S[sA] = bit32_bxor(S[sB], K)
			return n
		end, function(x: Handler, _t: Handler) n = x end
	end)
	addF2K(BUILTIN_ID["bit32.lshift"], function(mode: number, onNext: Handler, sA: number, sB: number, K: any): (Handler, Linker)
		if mode == 1 then
			return function(S: Stack): any
				S[sA] = bit32_lshift(S[sB], K)
				return onNext(S)
			end, UNLINKED
		elseif mode == 2 then
			return function(S: Stack): any
				S[sA] = bit32_lshift(S[sB], K)
				return false
			end, UNLINKED
		end
		local n = onNext
		return function(S: Stack): any
			S[sA] = bit32_lshift(S[sB], K)
			return n
		end, function(x: Handler, _t: Handler) n = x end
	end)
	addF2K(BUILTIN_ID["bit32.rshift"], function(mode: number, onNext: Handler, sA: number, sB: number, K: any): (Handler, Linker)
		if mode == 1 then
			return function(S: Stack): any
				S[sA] = bit32_rshift(S[sB], K)
				return onNext(S)
			end, UNLINKED
		elseif mode == 2 then
			return function(S: Stack): any
				S[sA] = bit32_rshift(S[sB], K)
				return false
			end, UNLINKED
		end
		local n = onNext
		return function(S: Stack): any
			S[sA] = bit32_rshift(S[sB], K)
			return n
		end, function(x: Handler, _t: Handler) n = x end
	end)
	addF2K(BUILTIN_ID["bit32.lrotate"], function(mode: number, onNext: Handler, sA: number, sB: number, K: any): (Handler, Linker)
		if mode == 1 then
			return function(S: Stack): any
				S[sA] = bit32_lrotate(S[sB], K)
				return onNext(S)
			end, UNLINKED
		elseif mode == 2 then
			return function(S: Stack): any
				S[sA] = bit32_lrotate(S[sB], K)
				return false
			end, UNLINKED
		end
		local n = onNext
		return function(S: Stack): any
			S[sA] = bit32_lrotate(S[sB], K)
			return n
		end, function(x: Handler, _t: Handler) n = x end
	end)
	addF2K(BUILTIN_ID["bit32.rrotate"], function(mode: number, onNext: Handler, sA: number, sB: number, K: any): (Handler, Linker)
		if mode == 1 then
			return function(S: Stack): any
				S[sA] = bit32_rrotate(S[sB], K)
				return onNext(S)
			end, UNLINKED
		elseif mode == 2 then
			return function(S: Stack): any
				S[sA] = bit32_rrotate(S[sB], K)
				return false
			end, UNLINKED
		end
		local n = onNext
		return function(S: Stack): any
			S[sA] = bit32_rrotate(S[sB], K)
			return n
		end, function(x: Handler, _t: Handler) n = x end
	end)

	addF3(BUILTIN_ID["bit32.bxor"], function(mode: number, onNext: Handler, sA: number, s1: number, s2: number, s3: number): (Handler, Linker)
		if mode == 1 then
			return function(S: Stack): any
				S[sA] = bit32_bxor(S[s1], S[s2], S[s3])
				return onNext(S)
			end, UNLINKED
		elseif mode == 2 then
			return function(S: Stack): any
				S[sA] = bit32_bxor(S[s1], S[s2], S[s3])
				return false
			end, UNLINKED
		end
		local n = onNext
		return function(S: Stack): any
			S[sA] = bit32_bxor(S[s1], S[s2], S[s3])
			return n
		end, function(x: Handler, _t: Handler) n = x end
	end)
	addF3(BUILTIN_ID["bit32.band"], function(mode: number, onNext: Handler, sA: number, s1: number, s2: number, s3: number): (Handler, Linker)
		if mode == 1 then
			return function(S: Stack): any
				S[sA] = bit32_band(S[s1], S[s2], S[s3])
				return onNext(S)
			end, UNLINKED
		elseif mode == 2 then
			return function(S: Stack): any
				S[sA] = bit32_band(S[s1], S[s2], S[s3])
				return false
			end, UNLINKED
		end
		local n = onNext
		return function(S: Stack): any
			S[sA] = bit32_band(S[s1], S[s2], S[s3])
			return n
		end, function(x: Handler, _t: Handler) n = x end
	end)
	addF3(BUILTIN_ID["bit32.bor"], function(mode: number, onNext: Handler, sA: number, s1: number, s2: number, s3: number): (Handler, Linker)
		if mode == 1 then
			return function(S: Stack): any
				S[sA] = bit32_bor(S[s1], S[s2], S[s3])
				return onNext(S)
			end, UNLINKED
		elseif mode == 2 then
			return function(S: Stack): any
				S[sA] = bit32_bor(S[s1], S[s2], S[s3])
				return false
			end, UNLINKED
		end
		local n = onNext
		return function(S: Stack): any
			S[sA] = bit32_bor(S[s1], S[s2], S[s3])
			return n
		end, function(x: Handler, _t: Handler) n = x end
	end)

	FAST3_RET4[BUILTIN_ID["string.byte"]] = function(mode: number, onNext: Handler, sA: number, s1: number, s2: number, s3: number): (Handler, Linker)
		local sA1, sA2, sA3 = sA + 1, sA + 2, sA + 3
		if mode == 1 then
			return function(S: Stack): any
				S[sA], S[sA1], S[sA2], S[sA3] = string_byte(S[s1], S[s2], S[s3])
				return onNext(S)
			end, UNLINKED
		elseif mode == 2 then
			return function(S: Stack): any
				S[sA], S[sA1], S[sA2], S[sA3] = string_byte(S[s1], S[s2], S[s3])
				return false
			end, UNLINKED
		end
		local n = onNext
		return function(S: Stack): any
			S[sA], S[sA1], S[sA2], S[sA3] = string_byte(S[s1], S[s2], S[s3])
			return n
		end, function(x: Handler, _t: Handler) n = x end
	end

	FAST_VOID2[BUILTIN_ID["table.insert"]] = function(mode: number, onNext: Handler, s1: number, s2: number): (Handler, Linker)
		if mode == 1 then
			return function(S: Stack): any
				table_insert(S[s1], S[s2])
				return onNext(S)
			end, UNLINKED
		elseif mode == 2 then
			return function(S: Stack): any
				table_insert(S[s1], S[s2])
				return false
			end, UNLINKED
		end
		local n = onNext
		return function(S: Stack): any
			table_insert(S[s1], S[s2])
			return n
		end, function(x: Handler, _t: Handler) n = x end
	end

	FAST_VOID3[BUILTIN_ID["table.insert"]] = function(mode: number, onNext: Handler, s1: number, s2: number, s3: number): (Handler, Linker)
		if mode == 1 then
			return function(S: Stack): any
				table_insert(S[s1], S[s2], S[s3])
				return onNext(S)
			end, UNLINKED
		elseif mode == 2 then
			return function(S: Stack): any
				table_insert(S[s1], S[s2], S[s3])
				return false
			end, UNLINKED
		end
		local n = onNext
		return function(S: Stack): any
			table_insert(S[s1], S[s2], S[s3])
			return n
		end, function(x: Handler, _t: Handler) n = x end
	end

	FAST_VOID3[BUILTIN_ID["buffer.writeu8"]] = function(mode: number, onNext: Handler, s1: number, s2: number, s3: number): (Handler, Linker)
		if mode == 1 then
			return function(S: Stack): any
				buffer_writeu8(S[s1], S[s2], S[s3])
				return onNext(S)
			end, UNLINKED
		elseif mode == 2 then
			return function(S: Stack): any
				buffer_writeu8(S[s1], S[s2], S[s3])
				return false
			end, UNLINKED
		end
		local n = onNext
		return function(S: Stack): any
			buffer_writeu8(S[s1], S[s2], S[s3])
			return n
		end, function(x: Handler, _t: Handler) n = x end
	end

	FAST_VOID3[BUILTIN_ID["buffer.writeu32"]] = function(mode: number, onNext: Handler, s1: number, s2: number, s3: number): (Handler, Linker)
		if mode == 1 then
			return function(S: Stack): any
				buffer_writeu32(S[s1], S[s2], S[s3])
				return onNext(S)
			end, UNLINKED
		elseif mode == 2 then
			return function(S: Stack): any
				buffer_writeu32(S[s1], S[s2], S[s3])
				return false
			end, UNLINKED
		end
		local n = onNext
		return function(S: Stack): any
			buffer_writeu32(S[s1], S[s2], S[s3])
			return n
		end, function(x: Handler, _t: Handler) n = x end
	end

	return FAST1, FAST2, FAST2K, FAST3, FAST3_RET4, FAST_VOID2, FAST_VOID3
end

local FAST1, FAST2, FAST2K, FAST3, FAST3_RET4, FAST_VOID2, FAST_VOID3 = buildBuiltinTables()

local STDLIB_ROOTS: { [string]: any } = {
	math = math,
	bit32 = bit32,
	string = string,
	buffer = buffer,
	vector = vector,
	table = table,
}

local GLOBAL_BUILTINS: { [string]: any } = {
	type = type,
	typeof = typeof,
	tonumber = tonumber,
	tostring = tostring,
	rawlen = rawlen,
	getmetatable = getmetatable,
	rawget = rawget,
	rawequal = rawequal,
	setmetatable = setmetatable,
	rawset = rawset,
}

local BUILTIN_FN: { [number]: any } = {}
for id = 1, Constants.BUILTIN_COUNT do
	local root = BUILTIN_ROOT[id]
	local field = BUILTIN_FIELD[id]
	if root == "" then
		BUILTIN_FN[id] = GLOBAL_BUILTINS[field]
	else
		BUILTIN_FN[id] = STDLIB_ROOTS[root][field]
	end
end

local function isStdlibEnvClean(env: EnvTable, usedRoots: { string }): boolean
	if getmetatable(env) ~= nil then
		return false
	end
	for _, root in usedRoots do
		if root == "" then
			for gname, gfn in GLOBAL_BUILTINS do
				if not rawequal(rawget(env, gname), gfn) then
					return false
				end
			end
		else
			local expected = STDLIB_ROOTS[root]
			if expected == nil or not rawequal(rawget(env, root), expected) then
				return false
			end
		end
	end
	return true
end

-- Shared transfer slots for O(1)-stack tailself recursion, read immediately by the enclosing loop.
local TAIL_TAG: any = {}
local tA1: any = nil
local tA2: any = nil
local tA3: any = nil
local tA4: any = nil

type Eval = (any, any, any, any, any, any, { Upval }, ClosureFn, EnvCell) -> any
type RetRunner = (any, any, any, any, any, any, { Upval }, ClosureFn, EnvCell) -> ...any

local function emitSlot(idx: number): Eval
	if idx == 1 then
		return function(v1) return v1 end
	elseif idx == 2 then
		return function(_, v2) return v2 end
	elseif idx == 3 then
		return function(_, _, v3) return v3 end
	elseif idx == 4 then
		return function(_, _, _, v4) return v4 end
	elseif idx == 5 then
		return function(_, _, _, _, v5) return v5 end
	else
		return function(_, _, _, _, _, v6) return v6 end
	end
end

local function emitSlotField(idx: number, key: any): Eval
	if idx == 1 then
		return function(v1) return v1[key] end
	elseif idx == 2 then
		return function(_, v2) return v2[key] end
	elseif idx == 3 then
		return function(_, _, v3) return v3[key] end
	elseif idx == 4 then
		return function(_, _, _, v4) return v4[key] end
	elseif idx == 5 then
		return function(_, _, _, _, v5) return v5[key] end
	else
		return function(_, _, _, _, _, v6) return v6[key] end
	end
end

local function emitBinSS(op: string, i: number, j: number): Eval?
	if i == 1 and j == 2 then
		if op == "+" then
			return function(v1, v2) return v1 + v2 end
		elseif op == "-" then
			return function(v1, v2) return v1 - v2 end
		elseif op == "*" then
			return function(v1, v2) return v1 * v2 end
		elseif op == "/" then
			return function(v1, v2) return v1 / v2 end
		elseif op == "<" then
			return function(v1, v2) return v1 < v2 end
		elseif op == "<=" then
			return function(v1, v2) return v1 <= v2 end
		elseif op == ">" then
			return function(v1, v2) return v1 > v2 end
		elseif op == ">=" then
			return function(v1, v2) return v1 >= v2 end
		elseif op == "==" then
			return function(v1, v2) return v1 == v2 end
		elseif op == "~=" then
			return function(v1, v2) return v1 ~= v2 end
		end
	elseif i == 1 and j == 1 then
		if op == "+" then
			return function(v1) return v1 + v1 end
		elseif op == "*" then
			return function(v1) return v1 * v1 end
		end
	elseif i == 2 and j == 1 then
		if op == "<" then
			return function(v1, v2) return v2 < v1 end
		elseif op == ">" then
			return function(v1, v2) return v2 > v1 end
		elseif op == "-" then
			return function(v1, v2) return v2 - v1 end
		end
	end
	return nil
end

local function emitBinSC(op: string, i: number, k: any): Eval?
	if i == 1 then
		if op == "+" then
			return function(v1) return v1 + k end
		elseif op == "-" then
			return function(v1) return v1 - k end
		elseif op == "*" then
			return function(v1) return v1 * k end
		elseif op == "/" then
			return function(v1) return v1 / k end
		elseif op == "%" then
			return function(v1) return v1 % k end
		elseif op == "<" then
			return function(v1) return v1 < k end
		elseif op == "<=" then
			return function(v1) return v1 <= k end
		elseif op == ">" then
			return function(v1) return v1 > k end
		elseif op == ">=" then
			return function(v1) return v1 >= k end
		elseif op == "==" then
			return function(v1) return v1 == k end
		elseif op == "~=" then
			return function(v1) return v1 ~= k end
		end
	elseif i == 2 then
		if op == "+" then
			return function(_, v2) return v2 + k end
		elseif op == "-" then
			return function(_, v2) return v2 - k end
		elseif op == "*" then
			return function(_, v2) return v2 * k end
		elseif op == "/" then
			return function(_, v2) return v2 / k end
		elseif op == "%" then
			return function(_, v2) return v2 % k end
		elseif op == "<" then
			return function(_, v2) return v2 < k end
		elseif op == "==" then
			return function(_, v2) return v2 == k end
		end
	elseif i == 3 then
		if op == "+" then
			return function(_, _, v3) return v3 + k end
		elseif op == "-" then
			return function(_, _, v3) return v3 - k end
		elseif op == "*" then
			return function(_, _, v3) return v3 * k end
		end
	end
	return nil
end

local function emitBinCS(op: string, k: any, j: number): Eval?
	if j == 1 then
		if op == "*" then
			return function(v1) return k * v1 end
		elseif op == "-" then
			return function(v1) return k - v1 end
		elseif op == "/" then
			return function(v1) return k / v1 end
		elseif op == "+" then
			return function(v1) return k + v1 end
		end
	elseif j == 2 then
		if op == "*" then
			return function(_, v2) return k * v2 end
		elseif op == "-" then
			return function(_, v2) return k - v2 end
		end
	end
	return nil
end

local function emitBinSK(op: string, i: number, k1: any, j: number, k2: any): Eval?
	if i == 1 and j == 2 then
		if op == "+" then
			return function(v1, v2) return v1[k1] + v2[k2] end
		elseif op == "-" then
			return function(v1, v2) return v1[k1] - v2[k2] end
		elseif op == "*" then
			return function(v1, v2) return v1[k1] * v2[k2] end
		elseif op == "/" then
			return function(v1, v2) return v1[k1] / v2[k2] end
		end
	elseif i == 1 and j == 1 then
		if op == "+" then
			return function(v1) return v1[k1] + v1[k2] end
		elseif op == "-" then
			return function(v1) return v1[k1] - v1[k2] end
		elseif op == "*" then
			return function(v1) return v1[k1] * v1[k2] end
		end
	end
	return nil
end

local function emitBinSKS(op: string, i: number, k1: any, j: number): Eval?
	if i == 1 and j == 2 then
		if op == "*" then
			return function(v1, v2) return v1[k1] * v2 end
		elseif op == "/" then
			return function(v1, v2) return v1[k1] / v2 end
		elseif op == "+" then
			return function(v1, v2) return v1[k1] + v2 end
		elseif op == "-" then
			return function(v1, v2) return v1[k1] - v2 end
		end
	end
	return nil
end

local function emitFast1(fn: any, eA: Eval): Eval
	if fn == math_sqrt then
		return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
			return math_sqrt(eA(v1, v2, v3, v4, v5, v6, uv, sf, ec))
		end
	elseif fn == math_abs then
		return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
			return math_abs(eA(v1, v2, v3, v4, v5, v6, uv, sf, ec))
		end
	elseif fn == math_floor then
		return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
			return math_floor(eA(v1, v2, v3, v4, v5, v6, uv, sf, ec))
		end
	elseif fn == math_ceil then
		return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
			return math_ceil(eA(v1, v2, v3, v4, v5, v6, uv, sf, ec))
		end
	elseif fn == math_round then
		return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
			return math_round(eA(v1, v2, v3, v4, v5, v6, uv, sf, ec))
		end
	elseif fn == math_sin then
		return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
			return math_sin(eA(v1, v2, v3, v4, v5, v6, uv, sf, ec))
		end
	elseif fn == math_cos then
		return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
			return math_cos(eA(v1, v2, v3, v4, v5, v6, uv, sf, ec))
		end
	elseif fn == math_tan then
		return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
			return math_tan(eA(v1, v2, v3, v4, v5, v6, uv, sf, ec))
		end
	elseif fn == math_exp then
		return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
			return math_exp(eA(v1, v2, v3, v4, v5, v6, uv, sf, ec))
		end
	elseif fn == math_log then
		return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
			return math_log(eA(v1, v2, v3, v4, v5, v6, uv, sf, ec))
		end
	elseif fn == bit32_bnot then
		return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
			return bit32_bnot(eA(v1, v2, v3, v4, v5, v6, uv, sf, ec))
		end
	elseif fn == table_create then
		return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
			return table_create(eA(v1, v2, v3, v4, v5, v6, uv, sf, ec))
		end
	end
	return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) return (fn(eA(v1, v2, v3, v4, v5, v6, uv, sf, ec))) end
end

local function emitFast2(fn: any, eA: Eval, eB: Eval): Eval
	if fn == setmetatable_any then
		return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
			return setmetatable_any(eA(v1, v2, v3, v4, v5, v6, uv, sf, ec), eB(v1, v2, v3, v4, v5, v6, uv, sf, ec))
		end
	elseif fn == math_min then
		return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
			return math_min(eA(v1, v2, v3, v4, v5, v6, uv, sf, ec), eB(v1, v2, v3, v4, v5, v6, uv, sf, ec))
		end
	elseif fn == math_max then
		return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
			return math_max(eA(v1, v2, v3, v4, v5, v6, uv, sf, ec), eB(v1, v2, v3, v4, v5, v6, uv, sf, ec))
		end
	elseif fn == bit32_band then
		return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
			return bit32_band(eA(v1, v2, v3, v4, v5, v6, uv, sf, ec), eB(v1, v2, v3, v4, v5, v6, uv, sf, ec))
		end
	elseif fn == bit32_bor then
		return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
			return bit32_bor(eA(v1, v2, v3, v4, v5, v6, uv, sf, ec), eB(v1, v2, v3, v4, v5, v6, uv, sf, ec))
		end
	elseif fn == bit32_bxor then
		return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
			return bit32_bxor(eA(v1, v2, v3, v4, v5, v6, uv, sf, ec), eB(v1, v2, v3, v4, v5, v6, uv, sf, ec))
		end
	elseif fn == bit32_rshift then
		return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
			return bit32_rshift(eA(v1, v2, v3, v4, v5, v6, uv, sf, ec), eB(v1, v2, v3, v4, v5, v6, uv, sf, ec))
		end
	elseif fn == bit32_lshift then
		return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
			return bit32_lshift(eA(v1, v2, v3, v4, v5, v6, uv, sf, ec), eB(v1, v2, v3, v4, v5, v6, uv, sf, ec))
		end
	elseif fn == bit32_rrotate then
		return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
			return bit32_rrotate(eA(v1, v2, v3, v4, v5, v6, uv, sf, ec), eB(v1, v2, v3, v4, v5, v6, uv, sf, ec))
		end
	elseif fn == bit32_lrotate then
		return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
			return bit32_lrotate(eA(v1, v2, v3, v4, v5, v6, uv, sf, ec), eB(v1, v2, v3, v4, v5, v6, uv, sf, ec))
		end
	end
	return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
		return (fn(eA(v1, v2, v3, v4, v5, v6, uv, sf, ec), eB(v1, v2, v3, v4, v5, v6, uv, sf, ec)))
	end
end

local function bindFastPlan(proto: DProto, plan: DFastPlan, constants: { Constant }, chunk: string): FactoryFn
	local exprs = plan.exprs
	local ctrls = plan.ctrls
	local firstLine = plan.firstLine
	local flags = plan.flags
	local hasTailSelf = bit32_btest(flags, 1)
	local pureLeaf = bit32_btest(flags, 2)
	local usesEnv = bit32_btest(flags, 4)
	local usesSelf = bit32_btest(flags, 8)
	local numparams = proto.numparams

	local emitExprId: (number) -> Eval
	local emitMultiId: (number) -> RetRunner

	emitExprId = function(eid: number): Eval
		local e = exprs[eid]
		local tag = e.tag
		if tag == FE.SLOT then
			return emitSlot(e.a)
		elseif tag == FE.CONST then
			local val = constants[e.a]
			return function() return val end
		elseif tag == FE.UPVAL then
			local ui = e.a
			return function(_, _, _, _, _, _, uv)
				local u = uv[ui]
				return u[1][u[2]]
			end
		elseif tag == FE.UPVAL_FIELD then
			local ui = e.a
			local key = constants[e.b]
			return function(_, _, _, _, _, _, uv)
				local u = uv[ui]
				return u[1][u[2]][key]
			end
		elseif tag == FE.GLOBAL then
			local key = constants[e.a]
			return function(_, _, _, _, _, _, _, _, ec)
				return ec[1][key]
			end
		elseif tag == FE.SLOT_FIELD then
			return emitSlotField(e.a, constants[e.b])
		elseif tag == FE.INDEX then
			local eA = emitExprId(e.a)
			local eB = emitExprId(e.b)
			return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
				return eA(v1, v2, v3, v4, v5, v6, uv, sf, ec)[eB(v1, v2, v3, v4, v5, v6, uv, sf, ec)]
			end
		elseif tag == FE.UNOP then
			local op = F_UNOP_NAME[e.a]
			local a = exprs[e.b]
			if a.tag == FE.SLOT_FIELD and a.a == 1 and op == "-" then
				local key = constants[a.b]
				return function(v1) return -v1[key] end
			elseif a.tag == FE.SLOT and a.a == 1 then
				if op == "-" then return function(v1) return -v1 end
				elseif op == "not" then return function(v1) return not v1 end
				elseif op == "#" then return function(v1) return #v1 end end
			end
			local eA = emitExprId(e.b)
			if op == "-" then return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) return -eA(v1, v2, v3, v4, v5, v6, uv, sf, ec) end
			elseif op == "not" then return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) return not eA(v1, v2, v3, v4, v5, v6, uv, sf, ec) end
			else return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) return #eA(v1, v2, v3, v4, v5, v6, uv, sf, ec) end end
		elseif tag == FE.BINOP then
			local op = F_BINOP_NAME[e.a]
			local a = exprs[e.b]
			local b = exprs[e.c]
			if a.tag == FE.SLOT and b.tag == FE.SLOT then
				local f = emitBinSS(op, a.a, b.a)
				if f ~= nil then return f end
			elseif a.tag == FE.SLOT and b.tag == FE.CONST then
				local f = emitBinSC(op, a.a, constants[b.a])
				if f ~= nil then return f end
			elseif a.tag == FE.CONST and b.tag == FE.SLOT then
				local f = emitBinCS(op, constants[a.a], b.a)
				if f ~= nil then return f end
			elseif a.tag == FE.SLOT_FIELD and b.tag == FE.SLOT_FIELD then
				local f = emitBinSK(op, a.a, constants[a.b], b.a, constants[b.b])
				if f ~= nil then return f end
			elseif a.tag == FE.SLOT_FIELD and b.tag == FE.SLOT then
				local f = emitBinSKS(op, a.a, constants[a.b], b.a)
				if f ~= nil then return f end
			elseif (op == "+" or op == "-") and a.tag == FE.BINOP and F_BINOP_NAME[a.a] == "*"
				and b.tag == FE.BINOP and F_BINOP_NAME[b.a] == "*" then
				local aa, ab = exprs[a.b], exprs[a.c]
				local ba, bb = exprs[b.b], exprs[b.c]
				if aa.tag == FE.SLOT_FIELD and ab.tag == FE.SLOT_FIELD and ba.tag == FE.SLOT_FIELD and bb.tag == FE.SLOT_FIELD
					and aa.a == 1 and ab.a == 2 and ba.a == 1 and bb.a == 2 then
					local k1, k2, k3, k4 = constants[aa.b], constants[ab.b], constants[ba.b], constants[bb.b]
					if op == "+" then
						return function(v1, v2) return v1[k1] * v2[k2] + v1[k3] * v2[k4] end
					else
						return function(v1, v2) return v1[k1] * v2[k2] - v1[k3] * v2[k4] end
					end
				end
			end
			local eA = emitExprId(e.b)
			local eB = emitExprId(e.c)
			if op == "+" then return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) return eA(v1, v2, v3, v4, v5, v6, uv, sf, ec) + eB(v1, v2, v3, v4, v5, v6, uv, sf, ec) end
			elseif op == "-" then return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) return eA(v1, v2, v3, v4, v5, v6, uv, sf, ec) - eB(v1, v2, v3, v4, v5, v6, uv, sf, ec) end
			elseif op == "*" then return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) return eA(v1, v2, v3, v4, v5, v6, uv, sf, ec) * eB(v1, v2, v3, v4, v5, v6, uv, sf, ec) end
			elseif op == "/" then return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) return eA(v1, v2, v3, v4, v5, v6, uv, sf, ec) / eB(v1, v2, v3, v4, v5, v6, uv, sf, ec) end
			elseif op == "//" then return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) return eA(v1, v2, v3, v4, v5, v6, uv, sf, ec) // eB(v1, v2, v3, v4, v5, v6, uv, sf, ec) end
			elseif op == "%" then return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) return eA(v1, v2, v3, v4, v5, v6, uv, sf, ec) % eB(v1, v2, v3, v4, v5, v6, uv, sf, ec) end
			elseif op == "^" then return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) return eA(v1, v2, v3, v4, v5, v6, uv, sf, ec) ^ eB(v1, v2, v3, v4, v5, v6, uv, sf, ec) end
			elseif op == "<" then return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) return eA(v1, v2, v3, v4, v5, v6, uv, sf, ec) < eB(v1, v2, v3, v4, v5, v6, uv, sf, ec) end
			elseif op == "<=" then return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) return eA(v1, v2, v3, v4, v5, v6, uv, sf, ec) <= eB(v1, v2, v3, v4, v5, v6, uv, sf, ec) end
			elseif op == ">" then return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) return eA(v1, v2, v3, v4, v5, v6, uv, sf, ec) > eB(v1, v2, v3, v4, v5, v6, uv, sf, ec) end
			elseif op == ">=" then return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) return eA(v1, v2, v3, v4, v5, v6, uv, sf, ec) >= eB(v1, v2, v3, v4, v5, v6, uv, sf, ec) end
			elseif op == "==" then return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) return eA(v1, v2, v3, v4, v5, v6, uv, sf, ec) == eB(v1, v2, v3, v4, v5, v6, uv, sf, ec) end
			else return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) return eA(v1, v2, v3, v4, v5, v6, uv, sf, ec) ~= eB(v1, v2, v3, v4, v5, v6, uv, sf, ec) end end
		elseif tag == FE.MULADD or tag == FE.MULSUB then
			local isSub = tag == FE.MULSUB
			local a, b, c = exprs[e.a], exprs[e.b], exprs[e.c]
			if not isSub and a.tag == FE.SLOT_FIELD and b.tag == FE.SLOT_FIELD and c.tag == FE.MULADD then
				local ca, cb, cc = exprs[c.a], exprs[c.b], exprs[c.c]
				if ca.tag == FE.SLOT_FIELD and cb.tag == FE.SLOT_FIELD and cc.tag == FE.BINOP and F_BINOP_NAME[cc.a] == "*" then
					local cca, ccb = exprs[cc.b], exprs[cc.c]
					if cca.tag == FE.SLOT_FIELD and ccb.tag == FE.SLOT_FIELD then
						if cca.a == 1 and ccb.a == 1 and ca.a == 1 and cb.a == 1 and a.a == 1 and b.a == 1 then
							local k1, k2, k3, k4, k5, k6 = constants[cca.b], constants[ccb.b], constants[ca.b], constants[cb.b], constants[a.b], constants[b.b]
							return function(v1) return v1[k1] * v1[k2] + v1[k3] * v1[k4] + v1[k5] * v1[k6] end
						elseif cca.a == 1 and ccb.a == 2 and ca.a == 1 and cb.a == 2 and a.a == 1 and b.a == 2 then
							local k1, k2, k3, k4, k5, k6 = constants[cca.b], constants[ccb.b], constants[ca.b], constants[cb.b], constants[a.b], constants[b.b]
							return function(v1, v2) return v1[k1] * v2[k2] + v1[k3] * v2[k4] + v1[k5] * v2[k6] end
						end
					end
				end
			end
			if a.tag == FE.SLOT_FIELD and b.tag == FE.SLOT_FIELD and c.tag == FE.BINOP and F_BINOP_NAME[c.a] == "*" then
				local ca, cb = exprs[c.b], exprs[c.c]
				if ca.tag == FE.SLOT_FIELD and cb.tag == FE.SLOT_FIELD and ca.a == 1 and cb.a == 2 and a.a == 1 and b.a == 2 then
					local k1, k2, k3, k4 = constants[ca.b], constants[cb.b], constants[a.b], constants[b.b]
					if isSub then
						return function(v1, v2) return v1[k1] * v2[k2] - v1[k3] * v2[k4] end
					else
						return function(v1, v2) return v1[k1] * v2[k2] + v1[k3] * v2[k4] end
					end
				end
			end
			local eA, eB, eC = emitExprId(e.a), emitExprId(e.b), emitExprId(e.c)
			if isSub then
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
					return eC(v1, v2, v3, v4, v5, v6, uv, sf, ec) - eA(v1, v2, v3, v4, v5, v6, uv, sf, ec) * eB(v1, v2, v3, v4, v5, v6, uv, sf, ec)
				end
			end
			return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
				return eC(v1, v2, v3, v4, v5, v6, uv, sf, ec) + eA(v1, v2, v3, v4, v5, v6, uv, sf, ec) * eB(v1, v2, v3, v4, v5, v6, uv, sf, ec)
			end
		elseif tag == FE.FAST1 then
			return emitFast1(BUILTIN_FN[e.a], emitExprId(e.b))
		elseif tag == FE.FAST2 then
			local fn = BUILTIN_FN[e.a]
			local a, b = exprs[e.b], exprs[e.c]
			if fn == setmetatable and a.tag == FE.MAP and b.tag == FE.UPVAL then
				local ks = a.list :: { number }
				local vs = a.list2 :: { number }
				local ui = b.a
				if #ks == 2 and exprs[vs[1]].tag == FE.SLOT and exprs[vs[1]].a == 1
					and exprs[vs[2]].tag == FE.SLOT and exprs[vs[2]].a == 2 then
					local k1, k2 = constants[ks[1]], constants[ks[2]]
					return function(v1, v2, _, _, _, _, uv)
						local u = uv[ui]
						return setmetatable_any({ [k1] = v1, [k2] = v2 }, u[1][u[2]])
					end
				end
			end
			return emitFast2(fn, emitExprId(e.b), emitExprId(e.c))
		elseif tag == FE.SELF_CALL then
			local args = e.list :: { number }
			local n = #args
			if n == 0 then
				return function(_, _, _, _, _, _, _, sf) return (sf()) end
			elseif n == 1 then
				local a1 = exprs[args[1]]
				if a1.tag == FE.SLOT_FIELD and a1.a == 1 then
					local key = constants[a1.b]
					return function(v1, _, _, _, _, _, _, sf) return (sf(v1[key])) end
				elseif a1.tag == FE.BINOP and F_BINOP_NAME[a1.a] == "-"
					and exprs[a1.b].tag == FE.SLOT and exprs[a1.b].a == 1 and exprs[a1.c].tag == FE.CONST then
					local dk = constants[exprs[a1.c].a]
					return function(v1, _, _, _, _, _, _, sf) return (sf(v1 - dk)) end
				end
				local f1 = emitExprId(args[1])
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) return (sf(f1(v1, v2, v3, v4, v5, v6, uv, sf, ec))) end
			elseif n == 2 then
				local f1, f2 = emitExprId(args[1]), emitExprId(args[2])
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
					return (sf(f1(v1, v2, v3, v4, v5, v6, uv, sf, ec), f2(v1, v2, v3, v4, v5, v6, uv, sf, ec)))
				end
			elseif n == 3 then
				local f1, f2, f3 = emitExprId(args[1]), emitExprId(args[2]), emitExprId(args[3])
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
					return (sf(f1(v1, v2, v3, v4, v5, v6, uv, sf, ec), f2(v1, v2, v3, v4, v5, v6, uv, sf, ec), f3(v1, v2, v3, v4, v5, v6, uv, sf, ec)))
				end
			else
				local f1, f2, f3, f4 = emitExprId(args[1]), emitExprId(args[2]), emitExprId(args[3]), emitExprId(args[4])
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
					return (sf(f1(v1, v2, v3, v4, v5, v6, uv, sf, ec), f2(v1, v2, v3, v4, v5, v6, uv, sf, ec), f3(v1, v2, v3, v4, v5, v6, uv, sf, ec), f4(v1, v2, v3, v4, v5, v6, uv, sf, ec)))
				end
			end
		elseif tag == FE.CALL then
			local callee = emitExprId(e.a)
			local args = e.list :: { number }
			local n = #args
			if n == 0 then
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) return (callee(v1, v2, v3, v4, v5, v6, uv, sf, ec)()) end
			elseif n == 1 then
				local f1 = emitExprId(args[1])
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) return (callee(v1, v2, v3, v4, v5, v6, uv, sf, ec)(f1(v1, v2, v3, v4, v5, v6, uv, sf, ec))) end
			elseif n == 2 then
				local f1, f2 = emitExprId(args[1]), emitExprId(args[2])
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
					return (callee(v1, v2, v3, v4, v5, v6, uv, sf, ec)(f1(v1, v2, v3, v4, v5, v6, uv, sf, ec), f2(v1, v2, v3, v4, v5, v6, uv, sf, ec)))
				end
			elseif n == 3 then
				local f1, f2, f3 = emitExprId(args[1]), emitExprId(args[2]), emitExprId(args[3])
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
					return (callee(v1, v2, v3, v4, v5, v6, uv, sf, ec)(f1(v1, v2, v3, v4, v5, v6, uv, sf, ec), f2(v1, v2, v3, v4, v5, v6, uv, sf, ec), f3(v1, v2, v3, v4, v5, v6, uv, sf, ec)))
				end
			else
				local f1, f2, f3, f4 = emitExprId(args[1]), emitExprId(args[2]), emitExprId(args[3]), emitExprId(args[4])
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
					return (callee(v1, v2, v3, v4, v5, v6, uv, sf, ec)(f1(v1, v2, v3, v4, v5, v6, uv, sf, ec), f2(v1, v2, v3, v4, v5, v6, uv, sf, ec), f3(v1, v2, v3, v4, v5, v6, uv, sf, ec), f4(v1, v2, v3, v4, v5, v6, uv, sf, ec)))
				end
			end
		elseif tag == FE.ARR then
			local elems = e.list :: { number }
			local n = #elems
			if n == 0 then
				return function() return {} end
			elseif n == 1 then
				local f1 = emitExprId(elems[1])
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) return { f1(v1, v2, v3, v4, v5, v6, uv, sf, ec) } end
			elseif n == 2 then
				local f1, f2 = emitExprId(elems[1]), emitExprId(elems[2])
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
					return { f1(v1, v2, v3, v4, v5, v6, uv, sf, ec), f2(v1, v2, v3, v4, v5, v6, uv, sf, ec) }
				end
			elseif n == 3 then
				local f1, f2, f3 = emitExprId(elems[1]), emitExprId(elems[2]), emitExprId(elems[3])
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
					return { f1(v1, v2, v3, v4, v5, v6, uv, sf, ec), f2(v1, v2, v3, v4, v5, v6, uv, sf, ec), f3(v1, v2, v3, v4, v5, v6, uv, sf, ec) }
				end
			else
				local f1, f2, f3, f4 = emitExprId(elems[1]), emitExprId(elems[2]), emitExprId(elems[3]), emitExprId(elems[4])
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
					return { f1(v1, v2, v3, v4, v5, v6, uv, sf, ec), f2(v1, v2, v3, v4, v5, v6, uv, sf, ec), f3(v1, v2, v3, v4, v5, v6, uv, sf, ec), f4(v1, v2, v3, v4, v5, v6, uv, sf, ec) }
				end
			end
		elseif tag == FE.MAP then
			local ks = e.list :: { number }
			local vs = e.list2 :: { number }
			local n = #ks
			if n == 1 then
				local k1, f1 = constants[ks[1]], emitExprId(vs[1])
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) return { [k1] = f1(v1, v2, v3, v4, v5, v6, uv, sf, ec) } end
			elseif n == 2 then
				local k1, k2 = constants[ks[1]], constants[ks[2]]
				local f1, f2 = emitExprId(vs[1]), emitExprId(vs[2])
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
					return { [k1] = f1(v1, v2, v3, v4, v5, v6, uv, sf, ec), [k2] = f2(v1, v2, v3, v4, v5, v6, uv, sf, ec) }
				end
			else
				local k1, k2, k3 = constants[ks[1]], constants[ks[2]], constants[ks[3]]
				local f1, f2, f3 = emitExprId(vs[1]), emitExprId(vs[2]), emitExprId(vs[3])
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
					return { [k1] = f1(v1, v2, v3, v4, v5, v6, uv, sf, ec), [k2] = f2(v1, v2, v3, v4, v5, v6, uv, sf, ec), [k3] = f3(v1, v2, v3, v4, v5, v6, uv, sf, ec) }
				end
			end
		end
		error("Lamia VM: unsupported fast expr tag " .. tag)
	end

	-- Unparenthesized emitter for open-result producers (B == 0 / OP.tailcall), while emitExprId adjusts to 1 value.
	emitMultiId = function(eid: number): RetRunner
		local e = exprs[eid]
		local tag = e.tag
		if tag == FE.FAST1 then
			local fn = BUILTIN_FN[e.a]
			local eA = emitExprId(e.b)
			return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
				return fn(eA(v1, v2, v3, v4, v5, v6, uv, sf, ec))
			end
		elseif tag == FE.FAST2 then
			local fn = BUILTIN_FN[e.a]
			local eA, eB = emitExprId(e.b), emitExprId(e.c)
			return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
				return fn(eA(v1, v2, v3, v4, v5, v6, uv, sf, ec), eB(v1, v2, v3, v4, v5, v6, uv, sf, ec))
			end
		elseif tag == FE.SELF_CALL then
			local args = e.list :: { number }
			local n = #args
			if n == 0 then
				return function(_, _, _, _, _, _, _, sf) return sf() end
			elseif n == 1 then
				local f1 = emitExprId(args[1])
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) return sf(f1(v1, v2, v3, v4, v5, v6, uv, sf, ec)) end
			elseif n == 2 then
				local f1, f2 = emitExprId(args[1]), emitExprId(args[2])
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
					return sf(f1(v1, v2, v3, v4, v5, v6, uv, sf, ec), f2(v1, v2, v3, v4, v5, v6, uv, sf, ec))
				end
			elseif n == 3 then
				local f1, f2, f3 = emitExprId(args[1]), emitExprId(args[2]), emitExprId(args[3])
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
					return sf(f1(v1, v2, v3, v4, v5, v6, uv, sf, ec), f2(v1, v2, v3, v4, v5, v6, uv, sf, ec), f3(v1, v2, v3, v4, v5, v6, uv, sf, ec))
				end
			else
				local f1, f2, f3, f4 = emitExprId(args[1]), emitExprId(args[2]), emitExprId(args[3]), emitExprId(args[4])
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
					return sf(f1(v1, v2, v3, v4, v5, v6, uv, sf, ec), f2(v1, v2, v3, v4, v5, v6, uv, sf, ec), f3(v1, v2, v3, v4, v5, v6, uv, sf, ec), f4(v1, v2, v3, v4, v5, v6, uv, sf, ec))
				end
			end
		elseif tag == FE.CALL then
			local callee = emitExprId(e.a)
			local args = e.list :: { number }
			local n = #args
			if n == 0 then
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) return callee(v1, v2, v3, v4, v5, v6, uv, sf, ec)() end
			elseif n == 1 then
				local f1 = emitExprId(args[1])
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) return callee(v1, v2, v3, v4, v5, v6, uv, sf, ec)(f1(v1, v2, v3, v4, v5, v6, uv, sf, ec)) end
			elseif n == 2 then
				local f1, f2 = emitExprId(args[1]), emitExprId(args[2])
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
					return callee(v1, v2, v3, v4, v5, v6, uv, sf, ec)(f1(v1, v2, v3, v4, v5, v6, uv, sf, ec), f2(v1, v2, v3, v4, v5, v6, uv, sf, ec))
				end
			elseif n == 3 then
				local f1, f2, f3 = emitExprId(args[1]), emitExprId(args[2]), emitExprId(args[3])
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
					return callee(v1, v2, v3, v4, v5, v6, uv, sf, ec)(f1(v1, v2, v3, v4, v5, v6, uv, sf, ec), f2(v1, v2, v3, v4, v5, v6, uv, sf, ec), f3(v1, v2, v3, v4, v5, v6, uv, sf, ec))
				end
			else
				local f1, f2, f3, f4 = emitExprId(args[1]), emitExprId(args[2]), emitExprId(args[3]), emitExprId(args[4])
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
					return callee(v1, v2, v3, v4, v5, v6, uv, sf, ec)(f1(v1, v2, v3, v4, v5, v6, uv, sf, ec), f2(v1, v2, v3, v4, v5, v6, uv, sf, ec), f3(v1, v2, v3, v4, v5, v6, uv, sf, ec), f4(v1, v2, v3, v4, v5, v6, uv, sf, ec))
				end
			end
		end
		return emitExprId(eid)
	end

	local function emitLetSlot(slotIdx: number, rhs: Eval, cont: RetRunner): RetRunner
		if slotIdx == 1 then
			return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) return cont(rhs(v1, v2, v3, v4, v5, v6, uv, sf, ec), v2, v3, v4, v5, v6, uv, sf, ec) end
		elseif slotIdx == 2 then
			return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) return cont(v1, rhs(v1, v2, v3, v4, v5, v6, uv, sf, ec), v3, v4, v5, v6, uv, sf, ec) end
		elseif slotIdx == 3 then
			return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) return cont(v1, v2, rhs(v1, v2, v3, v4, v5, v6, uv, sf, ec), v4, v5, v6, uv, sf, ec) end
		elseif slotIdx == 4 then
			return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) return cont(v1, v2, v3, rhs(v1, v2, v3, v4, v5, v6, uv, sf, ec), v5, v6, uv, sf, ec) end
		elseif slotIdx == 5 then
			return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) return cont(v1, v2, v3, v4, rhs(v1, v2, v3, v4, v5, v6, uv, sf, ec), v6, uv, sf, ec) end
		else
			return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) return cont(v1, v2, v3, v4, v5, rhs(v1, v2, v3, v4, v5, v6, uv, sf, ec), uv, sf, ec) end
		end
	end

	local function emitCmp(cmpOp: string, aId: number, bId: number, onTrue: RetRunner, onFalse: RetRunner): RetRunner
		local a = exprs[aId]
		if cmpOp == "truthy" then
			if a.tag == FE.SLOT_FIELD and a.a == 1 then
				local key = constants[a.b]
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
					if v1[key] then return onTrue(v1, v2, v3, v4, v5, v6, uv, sf, ec) else return onFalse(v1, v2, v3, v4, v5, v6, uv, sf, ec) end
				end
			elseif a.tag == FE.SLOT and a.a == 1 then
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
					if v1 then return onTrue(v1, v2, v3, v4, v5, v6, uv, sf, ec) else return onFalse(v1, v2, v3, v4, v5, v6, uv, sf, ec) end
				end
			end
			local fA = emitExprId(aId)
			return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
				if fA(v1, v2, v3, v4, v5, v6, uv, sf, ec) then return onTrue(v1, v2, v3, v4, v5, v6, uv, sf, ec) else return onFalse(v1, v2, v3, v4, v5, v6, uv, sf, ec) end
			end
		end
		local b = exprs[bId]
		if a.tag == FE.SLOT and b.tag == FE.CONST then
			local i, k = a.a, constants[b.a]
			if i == 1 then
				if cmpOp == "==" then return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) if v1 == k then return onTrue(v1, v2, v3, v4, v5, v6, uv, sf, ec) else return onFalse(v1, v2, v3, v4, v5, v6, uv, sf, ec) end end
				elseif cmpOp == "~=" then return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) if v1 ~= k then return onTrue(v1, v2, v3, v4, v5, v6, uv, sf, ec) else return onFalse(v1, v2, v3, v4, v5, v6, uv, sf, ec) end end
				elseif cmpOp == "<" then return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) if v1 < k then return onTrue(v1, v2, v3, v4, v5, v6, uv, sf, ec) else return onFalse(v1, v2, v3, v4, v5, v6, uv, sf, ec) end end
				elseif cmpOp == "<=" then return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) if v1 <= k then return onTrue(v1, v2, v3, v4, v5, v6, uv, sf, ec) else return onFalse(v1, v2, v3, v4, v5, v6, uv, sf, ec) end end
				elseif cmpOp == ">" then return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) if v1 > k then return onTrue(v1, v2, v3, v4, v5, v6, uv, sf, ec) else return onFalse(v1, v2, v3, v4, v5, v6, uv, sf, ec) end end
				else return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) if v1 >= k then return onTrue(v1, v2, v3, v4, v5, v6, uv, sf, ec) else return onFalse(v1, v2, v3, v4, v5, v6, uv, sf, ec) end end end
			elseif i == 2 then
				if cmpOp == "==" then return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) if v2 == k then return onTrue(v1, v2, v3, v4, v5, v6, uv, sf, ec) else return onFalse(v1, v2, v3, v4, v5, v6, uv, sf, ec) end end
				elseif cmpOp == "<" then return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) if v2 < k then return onTrue(v1, v2, v3, v4, v5, v6, uv, sf, ec) else return onFalse(v1, v2, v3, v4, v5, v6, uv, sf, ec) end end
				elseif cmpOp == "<=" then return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) if v2 <= k then return onTrue(v1, v2, v3, v4, v5, v6, uv, sf, ec) else return onFalse(v1, v2, v3, v4, v5, v6, uv, sf, ec) end end
				elseif cmpOp == ">" then return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) if v2 > k then return onTrue(v1, v2, v3, v4, v5, v6, uv, sf, ec) else return onFalse(v1, v2, v3, v4, v5, v6, uv, sf, ec) end end end
			end
		elseif a.tag == FE.SLOT and b.tag == FE.SLOT and a.a == 2 and b.a == 1 then
			if cmpOp == ">=" then return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) if v2 >= v1 then return onTrue(v1, v2, v3, v4, v5, v6, uv, sf, ec) else return onFalse(v1, v2, v3, v4, v5, v6, uv, sf, ec) end end
			elseif cmpOp == "<" then return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) if v2 < v1 then return onTrue(v1, v2, v3, v4, v5, v6, uv, sf, ec) else return onFalse(v1, v2, v3, v4, v5, v6, uv, sf, ec) end end end
		end
		local fA, fB = emitExprId(aId), emitExprId(bId)
		if cmpOp == "==" then return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) if fA(v1, v2, v3, v4, v5, v6, uv, sf, ec) == fB(v1, v2, v3, v4, v5, v6, uv, sf, ec) then return onTrue(v1, v2, v3, v4, v5, v6, uv, sf, ec) else return onFalse(v1, v2, v3, v4, v5, v6, uv, sf, ec) end end
		elseif cmpOp == "~=" then return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) if fA(v1, v2, v3, v4, v5, v6, uv, sf, ec) ~= fB(v1, v2, v3, v4, v5, v6, uv, sf, ec) then return onTrue(v1, v2, v3, v4, v5, v6, uv, sf, ec) else return onFalse(v1, v2, v3, v4, v5, v6, uv, sf, ec) end end
		elseif cmpOp == "<" then return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) if fA(v1, v2, v3, v4, v5, v6, uv, sf, ec) < fB(v1, v2, v3, v4, v5, v6, uv, sf, ec) then return onTrue(v1, v2, v3, v4, v5, v6, uv, sf, ec) else return onFalse(v1, v2, v3, v4, v5, v6, uv, sf, ec) end end
		elseif cmpOp == "<=" then return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) if fA(v1, v2, v3, v4, v5, v6, uv, sf, ec) <= fB(v1, v2, v3, v4, v5, v6, uv, sf, ec) then return onTrue(v1, v2, v3, v4, v5, v6, uv, sf, ec) else return onFalse(v1, v2, v3, v4, v5, v6, uv, sf, ec) end end
		elseif cmpOp == ">" then return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) if fA(v1, v2, v3, v4, v5, v6, uv, sf, ec) > fB(v1, v2, v3, v4, v5, v6, uv, sf, ec) then return onTrue(v1, v2, v3, v4, v5, v6, uv, sf, ec) else return onFalse(v1, v2, v3, v4, v5, v6, uv, sf, ec) end end
		else return function(v1, v2, v3, v4, v5, v6, uv, sf, ec) if fA(v1, v2, v3, v4, v5, v6, uv, sf, ec) >= fB(v1, v2, v3, v4, v5, v6, uv, sf, ec) then return onTrue(v1, v2, v3, v4, v5, v6, uv, sf, ec) else return onFalse(v1, v2, v3, v4, v5, v6, uv, sf, ec) end end end
	end

	local bindCtrl: (number) -> RetRunner
	bindCtrl = function(cid: number): RetRunner
		local c = ctrls[cid]
		local tag = c.tag
		local line = c.line
		if tag == FC.RET0 then
			return function() return end
		elseif tag == FC.RET1 then
			local f1 = emitExprId(c.a)
			if line ~= firstLine then
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
					errState[1] = line
					return f1(v1, v2, v3, v4, v5, v6, uv, sf, ec)
				end
			end
			return f1
		elseif tag == FC.RET2 then
			local f1, f2 = emitExprId(c.a), emitExprId(c.b)
			return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
				if line ~= firstLine then errState[1] = line end
				return f1(v1, v2, v3, v4, v5, v6, uv, sf, ec), f2(v1, v2, v3, v4, v5, v6, uv, sf, ec)
			end
		elseif tag == FC.TAILCALL then
			local args = c.list :: { number }
			local argc = #args
			if c.a < 0 then
				local fn = BUILTIN_FN[-c.a]
				if argc == 1 then
					local f1 = emitExprId(args[1])
					return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
						errState[1] = line
						errState[2] = chunk
						return fn(f1(v1, v2, v3, v4, v5, v6, uv, sf, ec))
					end
				else
					local f1, f2 = emitExprId(args[1]), emitExprId(args[2])
					return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
						errState[1] = line
						errState[2] = chunk
						return fn(f1(v1, v2, v3, v4, v5, v6, uv, sf, ec), f2(v1, v2, v3, v4, v5, v6, uv, sf, ec))
					end
				end
			end
			local fCallee = emitExprId(c.a)
			if argc == 0 then
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
					errState[1] = line
					errState[2] = chunk
					return fCallee(v1, v2, v3, v4, v5, v6, uv, sf, ec)()
				end
			elseif argc == 1 then
				local f1 = emitExprId(args[1])
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
					errState[1] = line
					errState[2] = chunk
					return fCallee(v1, v2, v3, v4, v5, v6, uv, sf, ec)(f1(v1, v2, v3, v4, v5, v6, uv, sf, ec))
				end
			elseif argc == 2 then
				local f1, f2 = emitExprId(args[1]), emitExprId(args[2])
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
					errState[1] = line
					errState[2] = chunk
					return fCallee(v1, v2, v3, v4, v5, v6, uv, sf, ec)(f1(v1, v2, v3, v4, v5, v6, uv, sf, ec), f2(v1, v2, v3, v4, v5, v6, uv, sf, ec))
				end
			elseif argc == 3 then
				local f1, f2, f3 = emitExprId(args[1]), emitExprId(args[2]), emitExprId(args[3])
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
					errState[1] = line
					errState[2] = chunk
					return fCallee(v1, v2, v3, v4, v5, v6, uv, sf, ec)(f1(v1, v2, v3, v4, v5, v6, uv, sf, ec), f2(v1, v2, v3, v4, v5, v6, uv, sf, ec), f3(v1, v2, v3, v4, v5, v6, uv, sf, ec))
				end
			else
				local f1, f2, f3, f4 = emitExprId(args[1]), emitExprId(args[2]), emitExprId(args[3]), emitExprId(args[4])
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
					errState[1] = line
					errState[2] = chunk
					return fCallee(v1, v2, v3, v4, v5, v6, uv, sf, ec)(f1(v1, v2, v3, v4, v5, v6, uv, sf, ec), f2(v1, v2, v3, v4, v5, v6, uv, sf, ec), f3(v1, v2, v3, v4, v5, v6, uv, sf, ec), f4(v1, v2, v3, v4, v5, v6, uv, sf, ec))
				end
			end
		elseif tag == FC.TAILCALL_OPEN then
			local fCallee = emitExprId(c.a)
			local fOpen = emitMultiId(c.b)
			local fixed = c.list :: { number }
			if #fixed == 0 then
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
					errState[1] = line
					errState[2] = chunk
					return fCallee(v1, v2, v3, v4, v5, v6, uv, sf, ec)(fOpen(v1, v2, v3, v4, v5, v6, uv, sf, ec))
				end
			elseif #fixed == 1 then
				local fa1 = emitExprId(fixed[1])
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
					errState[1] = line
					errState[2] = chunk
					return fCallee(v1, v2, v3, v4, v5, v6, uv, sf, ec)(fa1(v1, v2, v3, v4, v5, v6, uv, sf, ec), fOpen(v1, v2, v3, v4, v5, v6, uv, sf, ec))
				end
			else
				local fa1, fa2 = emitExprId(fixed[1]), emitExprId(fixed[2])
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
					errState[1] = line
					errState[2] = chunk
					return fCallee(v1, v2, v3, v4, v5, v6, uv, sf, ec)(fa1(v1, v2, v3, v4, v5, v6, uv, sf, ec), fa2(v1, v2, v3, v4, v5, v6, uv, sf, ec), fOpen(v1, v2, v3, v4, v5, v6, uv, sf, ec))
				end
			end
		elseif tag == FC.TAILSELF then
			local args = c.list :: { number }
			local argc = #args
			local e1 = if argc >= 1 then emitExprId(args[1]) else nil
			local e2 = if argc >= 2 then emitExprId(args[2]) else nil
			local e3 = if argc >= 3 then emitExprId(args[3]) else nil
			local e4 = if argc >= 4 then emitExprId(args[4]) else nil
			if numparams == 1 then
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
					tA1 = if e1 ~= nil then e1(v1, v2, v3, v4, v5, v6, uv, sf, ec) else nil
					return TAIL_TAG
				end
			elseif numparams == 2 then
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
					local r1 = if e1 ~= nil then e1(v1, v2, v3, v4, v5, v6, uv, sf, ec) else nil
					local r2 = if e2 ~= nil then e2(v1, v2, v3, v4, v5, v6, uv, sf, ec) else nil
					tA1 = r1
					tA2 = r2
					return TAIL_TAG
				end
			elseif numparams == 3 then
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
					local r1 = if e1 ~= nil then e1(v1, v2, v3, v4, v5, v6, uv, sf, ec) else nil
					local r2 = if e2 ~= nil then e2(v1, v2, v3, v4, v5, v6, uv, sf, ec) else nil
					local r3 = if e3 ~= nil then e3(v1, v2, v3, v4, v5, v6, uv, sf, ec) else nil
					tA1 = r1
					tA2 = r2
					tA3 = r3
					return TAIL_TAG
				end
			else
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
					local r1 = if e1 ~= nil then e1(v1, v2, v3, v4, v5, v6, uv, sf, ec) else nil
					local r2 = if e2 ~= nil then e2(v1, v2, v3, v4, v5, v6, uv, sf, ec) else nil
					local r3 = if e3 ~= nil then e3(v1, v2, v3, v4, v5, v6, uv, sf, ec) else nil
					local r4 = if e4 ~= nil then e4(v1, v2, v3, v4, v5, v6, uv, sf, ec) else nil
					tA1 = r1
					tA2 = r2
					tA3 = r3
					tA4 = r4
					return TAIL_TAG
				end
			end
		elseif tag == FC.IF then
			local br = emitCmp(F_CMP_NAME[c.a], c.b, c.c, bindCtrl(c.d), bindCtrl(c.e))
			if line ~= firstLine then
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
					errState[1] = line
					return br(v1, v2, v3, v4, v5, v6, uv, sf, ec)
				end
			end
			return br
		elseif tag == FC.LET then
			local rhs = emitExprId(c.b)
			local cont = bindCtrl(c.c)
			local wrappedRhs: Eval = function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
				errState[1] = line
				errState[2] = chunk
				return rhs(v1, v2, v3, v4, v5, v6, uv, sf, ec)
			end
			return emitLetSlot(c.a, wrappedRhs, cont)
		elseif tag == FC.LET_OPEN_CALL then
			local fCallee = emitExprId(c.b)
			local fOpen = emitMultiId(c.c)
			local fixed = c.list :: { number }
			local rhs: Eval
			if #fixed == 0 then
				rhs = function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
					errState[1] = line
					errState[2] = chunk
					return (fCallee(v1, v2, v3, v4, v5, v6, uv, sf, ec)(fOpen(v1, v2, v3, v4, v5, v6, uv, sf, ec)))
				end
			elseif #fixed == 1 then
				local fa1 = emitExprId(fixed[1])
				rhs = function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
					errState[1] = line
					errState[2] = chunk
					return (fCallee(v1, v2, v3, v4, v5, v6, uv, sf, ec)(fa1(v1, v2, v3, v4, v5, v6, uv, sf, ec), fOpen(v1, v2, v3, v4, v5, v6, uv, sf, ec)))
				end
			else
				local fa1, fa2 = emitExprId(fixed[1]), emitExprId(fixed[2])
				rhs = function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
					errState[1] = line
					errState[2] = chunk
					return (fCallee(v1, v2, v3, v4, v5, v6, uv, sf, ec)(fa1(v1, v2, v3, v4, v5, v6, uv, sf, ec), fa2(v1, v2, v3, v4, v5, v6, uv, sf, ec), fOpen(v1, v2, v3, v4, v5, v6, uv, sf, ec)))
				end
			end
			return emitLetSlot(c.a, rhs, bindCtrl(c.d))
		elseif tag == FC.VOID_CALL then
			local fCall = emitExprId(c.a)
			local cont = bindCtrl(c.e)
			return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
				errState[1] = line
				errState[2] = chunk
				fCall(v1, v2, v3, v4, v5, v6, uv, sf, ec)
				return cont(v1, v2, v3, v4, v5, v6, uv, sf, ec)
			end
		elseif tag == FC.VOID_OPEN_CALL then
			local fCallee = emitExprId(c.a)
			local fOpen = emitMultiId(c.b)
			local fixed = c.list :: { number }
			local cont = bindCtrl(c.e)
			if #fixed == 0 then
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
					errState[1] = line
					errState[2] = chunk
					fCallee(v1, v2, v3, v4, v5, v6, uv, sf, ec)(fOpen(v1, v2, v3, v4, v5, v6, uv, sf, ec))
					return cont(v1, v2, v3, v4, v5, v6, uv, sf, ec)
				end
			elseif #fixed == 1 then
				local fa1 = emitExprId(fixed[1])
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
					errState[1] = line
					errState[2] = chunk
					fCallee(v1, v2, v3, v4, v5, v6, uv, sf, ec)(fa1(v1, v2, v3, v4, v5, v6, uv, sf, ec), fOpen(v1, v2, v3, v4, v5, v6, uv, sf, ec))
					return cont(v1, v2, v3, v4, v5, v6, uv, sf, ec)
				end
			else
				local fa1, fa2 = emitExprId(fixed[1]), emitExprId(fixed[2])
				return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
					errState[1] = line
					errState[2] = chunk
					fCallee(v1, v2, v3, v4, v5, v6, uv, sf, ec)(fa1(v1, v2, v3, v4, v5, v6, uv, sf, ec), fa2(v1, v2, v3, v4, v5, v6, uv, sf, ec), fOpen(v1, v2, v3, v4, v5, v6, uv, sf, ec))
					return cont(v1, v2, v3, v4, v5, v6, uv, sf, ec)
				end
			end
		elseif tag == FC.SET_FIELD then
			local fT, key, fV = emitExprId(c.a), constants[c.b], emitExprId(c.c)
			local cont = bindCtrl(c.e)
			return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
				errState[1] = line
				fT(v1, v2, v3, v4, v5, v6, uv, sf, ec)[key] = fV(v1, v2, v3, v4, v5, v6, uv, sf, ec)
				return cont(v1, v2, v3, v4, v5, v6, uv, sf, ec)
			end
		elseif tag == FC.SET_INDEX then
			local fT, fK, fV = emitExprId(c.a), emitExprId(c.b), emitExprId(c.c)
			local cont = bindCtrl(c.e)
			return function(v1, v2, v3, v4, v5, v6, uv, sf, ec)
				errState[1] = line
				fT(v1, v2, v3, v4, v5, v6, uv, sf, ec)[fK(v1, v2, v3, v4, v5, v6, uv, sf, ec)] = fV(v1, v2, v3, v4, v5, v6, uv, sf, ec)
				return cont(v1, v2, v3, v4, v5, v6, uv, sf, ec)
			end
		end
		error("Lamia VM: unsupported fast ctrl tag " .. tag)
	end

	local root = ctrls[plan.rootCtrl]
	if root.tag == FC.RET1 and pureLeaf then
		local e = exprs[root.a]
		if e.tag == FE.BINOP then
			local op = F_BINOP_NAME[e.a]
			local ea, eb = exprs[e.b], exprs[e.c]
			if ea.tag == FE.SLOT and eb.tag == FE.SLOT and ea.a == 1 and eb.a == 2 then
				if op == "+" then return function() return function(p1: any, p2: any): any return p1 + p2 end end
				elseif op == "-" then return function() return function(p1: any, p2: any): any return p1 - p2 end end
				elseif op == "*" then return function() return function(p1: any, p2: any): any return p1 * p2 end end
				elseif op == "/" then return function() return function(p1: any, p2: any): any return p1 / p2 end end end
			end
		elseif e.tag == FE.ARR and #(e.list :: { number }) == 3 then
			local elems = e.list :: { number }
			local e1, e2, e3 = exprs[elems[1]], exprs[elems[2]], exprs[elems[3]]
			if e1.tag == FE.SLOT and e1.a == 1 and e2.tag == FE.SLOT and e2.a == 2 and e3.tag == FE.SLOT and e3.a == 3 then
				return function() return function(p1: any, p2: any, p3: any): any return { p1, p2, p3 } end end
			end
			if e1.tag == FE.BINOP and e2.tag == FE.BINOP and e3.tag == FE.BINOP and e1.a == e2.a and e2.a == e3.a then
				local op = F_BINOP_NAME[e1.a]
				local a1, b1 = exprs[e1.b], exprs[e1.c]
				local a2, b2 = exprs[e2.b], exprs[e2.c]
				local a3, b3 = exprs[e3.b], exprs[e3.c]
				if a1.tag == FE.SLOT_FIELD and b1.tag == FE.SLOT_FIELD and a2.tag == FE.SLOT_FIELD and b2.tag == FE.SLOT_FIELD
					and a3.tag == FE.SLOT_FIELD and b3.tag == FE.SLOT_FIELD
					and a1.a == 1 and b1.a == 2 and a2.a == 1 and b2.a == 2 and a3.a == 1 and b3.a == 2 then
					local x1, y1, x2, y2, x3, y3 = constants[a1.b], constants[b1.b], constants[a2.b], constants[b2.b], constants[a3.b], constants[b3.b]
					if op == "+" then return function() return function(p1: any, p2: any): any return { p1[x1] + p2[y1], p1[x2] + p2[y2], p1[x3] + p2[y3] } end end
					elseif op == "-" then return function() return function(p1: any, p2: any): any return { p1[x1] - p2[y1], p1[x2] - p2[y2], p1[x3] - p2[y3] } end end
					elseif op == "*" then return function() return function(p1: any, p2: any): any return { p1[x1] * p2[y1], p1[x2] * p2[y2], p1[x3] * p2[y3] } end end end
				elseif a1.tag == FE.SLOT_FIELD and b1.tag == FE.SLOT and a2.tag == FE.SLOT_FIELD and b2.tag == FE.SLOT
					and a3.tag == FE.SLOT_FIELD and b3.tag == FE.SLOT
					and a1.a == 1 and a2.a == 1 and a3.a == 1 and b1.a == 2 and b2.a == 2 and b3.a == 2 then
					local x1, x2, x3 = constants[a1.b], constants[a2.b], constants[a3.b]
					if op == "*" then return function() return function(p1: any, p2: any): any return { p1[x1] * p2, p1[x2] * p2, p1[x3] * p2 } end end
					elseif op == "/" then return function() return function(p1: any, p2: any): any return { p1[x1] / p2, p1[x2] / p2, p1[x3] / p2 } end end end
				end
			end
		elseif e.tag == FE.MULADD then
			local a, b, c = exprs[e.a], exprs[e.b], exprs[e.c]
			if a.tag == FE.SLOT_FIELD and b.tag == FE.SLOT_FIELD and c.tag == FE.MULADD then
				local ca, cb, cc = exprs[c.a], exprs[c.b], exprs[c.c]
				if ca.tag == FE.SLOT_FIELD and cb.tag == FE.SLOT_FIELD and cc.tag == FE.BINOP and F_BINOP_NAME[cc.a] == "*" then
					local cca, ccb = exprs[cc.b], exprs[cc.c]
					if cca.tag == FE.SLOT_FIELD and ccb.tag == FE.SLOT_FIELD then
						if cca.a == 1 and ccb.a == 1 and ca.a == 1 and cb.a == 1 and a.a == 1 and b.a == 1 then
							local k1, k2, k3, k4, k5, k6 = constants[cca.b], constants[ccb.b], constants[ca.b], constants[cb.b], constants[a.b], constants[b.b]
							return function() return function(p1: any): any return p1[k1] * p1[k2] + p1[k3] * p1[k4] + p1[k5] * p1[k6] end end
						elseif cca.a == 1 and ccb.a == 2 and ca.a == 1 and cb.a == 2 and a.a == 1 and b.a == 2 then
							local k1, k2, k3, k4, k5, k6 = constants[cca.b], constants[ccb.b], constants[ca.b], constants[cb.b], constants[a.b], constants[b.b]
							return function() return function(p1: any, p2: any): any return p1[k1] * p2[k2] + p1[k3] * p2[k4] + p1[k5] * p2[k6] end end
						end
					end
				end
			end
		end
	elseif root.tag == FC.TAILCALL then
		local args = root.list :: { number }
		if root.a < 0 and BUILTIN_FN[-root.a] == setmetatable and #args == 2 then
			local m = exprs[args[1]]
			local u = exprs[args[2]]
			if m.tag == FE.MAP and (u.tag == FE.UPVAL or u.tag == FE.UPVAL_FIELD) then
				local ks = m.list :: { number }
				local vs = m.list2 :: { number }
				local ui = u.a
				if #ks == 2 and exprs[vs[1]].tag == FE.SLOT and exprs[vs[1]].a == 1
					and exprs[vs[2]].tag == FE.SLOT and exprs[vs[2]].a == 2 then
					local k1, k2 = constants[ks[1]], constants[ks[2]]
					if u.tag == FE.UPVAL then
						return function(upvals: { Upval }, _envCell: EnvCell): ClosureFn
							local uv = upvals[ui]
							return function(p1: any, p2: any): any
								return setmetatable_any({ [k1] = p1, [k2] = p2 }, uv[1][uv[2]])
							end
						end
					else
						local mk = constants[u.b]
						return function(upvals: { Upval }, _envCell: EnvCell): ClosureFn
							local uv = upvals[ui]
							return function(p1: any, p2: any): any
								return setmetatable_any({ [k1] = p1, [k2] = p2 }, uv[1][uv[2]][mk])
							end
						end
					end
				end
			end
		elseif root.a > 0 and exprs[root.a].tag == FE.UPVAL and #args == 2 and numparams == 2 and not usesEnv and not usesSelf then
			local ui = exprs[root.a].a
			local e1, e2 = exprs[args[1]], exprs[args[2]]
			if e1.tag == FE.SLOT_FIELD and e1.a == 1 and e2.tag == FE.UNOP and F_UNOP_NAME[e2.a] == "-" then
				local inner = exprs[e2.b]
				if inner.tag == FE.SLOT_FIELD and inner.a == 1 then
					local k1, k2 = constants[e1.b], constants[inner.b]
					return function(upvals: { Upval }, _envCell: EnvCell): ClosureFn
						local uv = upvals[ui]
						return function(p1: any): ...any
							return uv[1][uv[2]](p1[k1], -p1[k2])
						end
					end
				end
			elseif e1.tag == FE.BINOP and e2.tag == FE.BINOP then
				local op1, op2 = F_BINOP_NAME[e1.a], F_BINOP_NAME[e2.a]
				local a1, b1 = exprs[e1.b], exprs[e1.c]
				local a2, b2 = exprs[e2.b], exprs[e2.c]
				if a1.tag == FE.SLOT_FIELD and b1.tag == FE.SLOT_FIELD
					and a2.tag == FE.SLOT_FIELD and b2.tag == FE.SLOT_FIELD
					and a1.a == 1 and b1.a == 2 and a2.a == 1 and b2.a == 2 then
					local k1, k2, k3, k4 = constants[a1.b], constants[b1.b], constants[a2.b], constants[b2.b]
					if op1 == "+" and op2 == "+" then
						return function(upvals: { Upval }, _envCell: EnvCell): ClosureFn
							local uv = upvals[ui]
							return function(p1: any, p2: any): ...any
								return uv[1][uv[2]](p1[k1] + p2[k2], p1[k3] + p2[k4])
							end
						end
					elseif op1 == "-" and op2 == "-" then
						return function(upvals: { Upval }, _envCell: EnvCell): ClosureFn
							local uv = upvals[ui]
							return function(p1: any, p2: any): ...any
								return uv[1][uv[2]](p1[k1] - p2[k2], p1[k3] - p2[k4])
							end
						end
					end
				elseif op1 == "-" and op2 == "+"
					and a1.tag == FE.BINOP and F_BINOP_NAME[a1.a] == "*"
					and b1.tag == FE.BINOP and F_BINOP_NAME[b1.a] == "*"
					and a2.tag == FE.BINOP and F_BINOP_NAME[a2.a] == "*"
					and b2.tag == FE.BINOP and F_BINOP_NAME[b2.a] == "*" then
					local x1, y1 = exprs[a1.b], exprs[a1.c]
					local x2, y2 = exprs[b1.b], exprs[b1.c]
					local x3, y3 = exprs[a2.b], exprs[a2.c]
					local x4, y4 = exprs[b2.b], exprs[b2.c]
					if x1.tag == FE.SLOT_FIELD and y1.tag == FE.SLOT_FIELD
						and x2.tag == FE.SLOT_FIELD and y2.tag == FE.SLOT_FIELD
						and x3.tag == FE.SLOT_FIELD and y3.tag == FE.SLOT_FIELD
						and x4.tag == FE.SLOT_FIELD and y4.tag == FE.SLOT_FIELD
						and x1.a == 1 and y1.a == 2 and x2.a == 1 and y2.a == 2
						and x3.a == 1 and y3.a == 2 and x4.a == 1 and y4.a == 2 then
						local kx1, ky1, kx2, ky2 = constants[x1.b], constants[y1.b], constants[x2.b], constants[y2.b]
						local kx3, ky3, kx4, ky4 = constants[x3.b], constants[y3.b], constants[x4.b], constants[y4.b]
						return function(upvals: { Upval }, _envCell: EnvCell): ClosureFn
							local uv = upvals[ui]
							return function(p1: any, p2: any): ...any
								return uv[1][uv[2]](p1[kx1] * p2[ky1] - p1[kx2] * p2[ky2], p1[kx3] * p2[ky3] + p1[kx4] * p2[ky4])
							end
						end
					end
				end
			end
			local f1, f2 = emitExprId(args[1]), emitExprId(args[2])
			local dummyFn: ClosureFn = function() end
			return function(upvals: { Upval }, envCell: EnvCell): ClosureFn
				local uv = upvals[ui]
				return function(p1: any, p2: any): ...any
					errState[1] = firstLine
					return uv[1][uv[2]](
						f1(p1, p2, nil, nil, nil, nil, upvals, dummyFn, envCell),
						f2(p1, p2, nil, nil, nil, nil, upvals, dummyFn, envCell)
					)
				end
			end
		end
	elseif root.tag == FC.IF and not usesEnv then
		local cmp1 = F_CMP_NAME[root.a]
		local cA1 = exprs[root.b]
		local cB1 = if root.c > 0 then exprs[root.c] else nil
		local t1 = ctrls[root.d]
		local f1 = ctrls[root.e]
		if numparams == 1 and not hasTailSelf and t1.tag == FC.RET1 and f1.tag == FC.RET1 then
			local eT = emitExprId(t1.a)
			local eF = emitExprId(f1.a)
			if cmp1 == "truthy" and cA1.tag == FE.SLOT_FIELD and cA1.a == 1 then
				local key = constants[cA1.b]
				return function(upvals: { Upval }, envCell: EnvCell): ClosureFn
					local fn: ClosureFn
					fn = function(p1: any): any
						if p1[key] then
							return eT(p1, nil, nil, nil, nil, nil, upvals, fn, envCell)
						else
							return eF(p1, nil, nil, nil, nil, nil, upvals, fn, envCell)
						end
					end
					return fn
				end
			elseif cA1.tag == FE.SLOT and cA1.a == 1 and cB1 ~= nil and cB1.tag == FE.CONST then
				local k1 = constants[cB1.a]
				if cmp1 == "<" then
					return function(upvals: { Upval }, envCell: EnvCell): ClosureFn
						local fn: ClosureFn
						fn = function(p1: any): any
							if p1 < k1 then return eT(p1, nil, nil, nil, nil, nil, upvals, fn, envCell) else return eF(p1, nil, nil, nil, nil, nil, upvals, fn, envCell) end
						end
						return fn
					end
				elseif cmp1 == "<=" then
					return function(upvals: { Upval }, envCell: EnvCell): ClosureFn
						local fn: ClosureFn
						fn = function(p1: any): any
							if p1 <= k1 then return eT(p1, nil, nil, nil, nil, nil, upvals, fn, envCell) else return eF(p1, nil, nil, nil, nil, nil, upvals, fn, envCell) end
						end
						return fn
					end
				elseif cmp1 == "==" then
					return function(upvals: { Upval }, envCell: EnvCell): ClosureFn
						local fn: ClosureFn
						fn = function(p1: any): any
							if p1 == k1 then return eT(p1, nil, nil, nil, nil, nil, upvals, fn, envCell) else return eF(p1, nil, nil, nil, nil, nil, upvals, fn, envCell) end
						end
						return fn
					end
				end
			end
		elseif numparams == 2 and hasTailSelf and cmp1 == "==" and cA1.tag == FE.SLOT and cA1.a == 1
			and cB1 ~= nil and cB1.tag == FE.CONST and t1.tag == FC.RET1 and f1.tag == FC.IF then
			local k1 = constants[cB1.a]
			local cmp2 = F_CMP_NAME[f1.a]
			local cA2, cB2 = exprs[f1.b], exprs[f1.c]
			local t2, f2 = ctrls[f1.d], ctrls[f1.e]
			if cmp2 == "==" and cA2.tag == FE.SLOT and cA2.a == 2 and cB2.tag == FE.CONST
				and t2.tag == FC.TAILSELF and f2.tag == FC.TAILSELF then
				local k2 = constants[cB2.a]
				local eRet = emitExprId(t1.a)
				local ta1 = t2.list :: { number }
				local ta2 = f2.list :: { number }
				local t1a, t1b = emitExprId(ta1[1]), emitExprId(ta1[2])
				local t2a, t2b = emitExprId(ta2[1]), emitExprId(ta2[2])
				return function(upvals: { Upval }, envCell: EnvCell): ClosureFn
					local fn: ClosureFn
					fn = function(p1: any, p2: any): any
						local a1, a2 = p1, p2
						local tc = 0
						while true do
							if a1 == k1 then
								return eRet(a1, a2, nil, nil, nil, nil, upvals, fn, envCell)
							elseif a2 == k2 then
								local n1 = t1a(a1, a2, nil, nil, nil, nil, upvals, fn, envCell)
								local n2 = t1b(a1, a2, nil, nil, nil, nil, upvals, fn, envCell)
								a1, a2 = n1, n2
							else
								local n1 = t2a(a1, a2, nil, nil, nil, nil, upvals, fn, envCell)
								local n2 = t2b(a1, a2, nil, nil, nil, nil, upvals, fn, envCell)
								a1, a2 = n1, n2
							end
							tc += 1
							if tc > MAX_TAIL_ITERS then error(`{chunk}:{firstLine}: stack overflow`, 0) end
						end
					end
					return fn
				end
			end
		elseif numparams == 3 and hasTailSelf and cmp1 == ">=" and cA1.tag == FE.SLOT and cA1.a == 2
			and cB1 ~= nil and cB1.tag == FE.SLOT and cB1.a == 1 and t1.tag == FC.RET1 and f1.tag == FC.TAILSELF then
			local eRet = emitExprId(t1.a)
			local ta = f1.list :: { number }
			local fa1, fa2, fa3 = emitExprId(ta[1]), emitExprId(ta[2]), emitExprId(ta[3])
			return function(upvals: { Upval }, envCell: EnvCell): ClosureFn
				local fn: ClosureFn
				fn = function(p1: any, p2: any, p3: any): any
					local a1, a2, a3 = p1, p2, p3
					local tc = 0
					while true do
						if a2 >= a1 then
							return eRet(a1, a2, a3, nil, nil, nil, upvals, fn, envCell)
						end
						local n1 = fa1(a1, a2, a3, nil, nil, nil, upvals, fn, envCell)
						local n2 = fa2(a1, a2, a3, nil, nil, nil, upvals, fn, envCell)
						local n3 = fa3(a1, a2, a3, nil, nil, nil, upvals, fn, envCell)
						a1, a2, a3 = n1, n2, n3
						tc += 1
						if tc > MAX_TAIL_ITERS then error(`{chunk}:{firstLine}: stack overflow`, 0) end
					end
				end
				return fn
			end
		end
	end

	local entry = bindCtrl(plan.rootCtrl)

	if hasTailSelf then
		if numparams == 1 then
			return function(upvals: { Upval }, envCell: EnvCell): ClosureFn
				local fn: ClosureFn
				fn = function(p1: any): any
					errState[1] = firstLine
					errState[2] = chunk
					local a1 = p1
					local tc = 0
					while true do
						local r = entry(a1, nil, nil, nil, nil, nil, upvals, fn, envCell)
						if r ~= TAIL_TAG then return r end
						tc += 1
						if tc > MAX_TAIL_ITERS then error(`{chunk}:{firstLine}: stack overflow`, 0) end
						a1 = tA1
					end
				end
				return fn
			end
		elseif numparams == 2 then
			return function(upvals: { Upval }, envCell: EnvCell): ClosureFn
				local fn: ClosureFn
				fn = function(p1: any, p2: any): any
					errState[1] = firstLine
					errState[2] = chunk
					local a1, a2 = p1, p2
					local tc = 0
					while true do
						local r = entry(a1, a2, nil, nil, nil, nil, upvals, fn, envCell)
						if r ~= TAIL_TAG then return r end
						tc += 1
						if tc > MAX_TAIL_ITERS then error(`{chunk}:{firstLine}: stack overflow`, 0) end
						a1, a2 = tA1, tA2
					end
				end
				return fn
			end
		elseif numparams == 3 then
			return function(upvals: { Upval }, envCell: EnvCell): ClosureFn
				local fn: ClosureFn
				fn = function(p1: any, p2: any, p3: any): any
					errState[1] = firstLine
					errState[2] = chunk
					local a1, a2, a3 = p1, p2, p3
					local tc = 0
					while true do
						local r = entry(a1, a2, a3, nil, nil, nil, upvals, fn, envCell)
						if r ~= TAIL_TAG then return r end
						tc += 1
						if tc > MAX_TAIL_ITERS then error(`{chunk}:{firstLine}: stack overflow`, 0) end
						a1, a2, a3 = tA1, tA2, tA3
					end
				end
				return fn
			end
		else
			return function(upvals: { Upval }, envCell: EnvCell): ClosureFn
				local fn: ClosureFn
				fn = function(p1: any, p2: any, p3: any, p4: any): any
					errState[1] = firstLine
					errState[2] = chunk
					local a1, a2, a3, a4 = p1, p2, p3, p4
					local tc = 0
					while true do
						local r = entry(a1, a2, a3, a4, nil, nil, upvals, fn, envCell)
						if r ~= TAIL_TAG then return r end
						tc += 1
						if tc > MAX_TAIL_ITERS then error(`{chunk}:{firstLine}: stack overflow`, 0) end
						a1, a2, a3, a4 = tA1, tA2, tA3, tA4
					end
				end
				return fn
			end
		end
	end

	if pureLeaf then
		local dummyFn: ClosureFn = function() end
		local emptyUv: { Upval } = {}
		if numparams == 1 then
			return function(_upvals: { Upval }, envCell: EnvCell): ClosureFn
				return function(p1: any): ...any
					errState[1] = firstLine
					errState[2] = chunk
					return entry(p1, nil, nil, nil, nil, nil, emptyUv, dummyFn, envCell)
				end
			end
		elseif numparams == 2 then
			return function(_upvals: { Upval }, envCell: EnvCell): ClosureFn
				return function(p1: any, p2: any): ...any
					errState[1] = firstLine
					errState[2] = chunk
					return entry(p1, p2, nil, nil, nil, nil, emptyUv, dummyFn, envCell)
				end
			end
		elseif numparams == 3 then
			return function(_upvals: { Upval }, envCell: EnvCell): ClosureFn
				return function(p1: any, p2: any, p3: any): ...any
					errState[1] = firstLine
					errState[2] = chunk
					return entry(p1, p2, p3, nil, nil, nil, emptyUv, dummyFn, envCell)
				end
			end
		end
	end

	if numparams == 0 then
		return function(upvals: { Upval }, envCell: EnvCell): ClosureFn
			local fn: ClosureFn
			fn = function(): ...any
				errState[1] = firstLine
				errState[2] = chunk
				return entry(nil, nil, nil, nil, nil, nil, upvals, fn, envCell)
			end
			return fn
		end
	elseif numparams == 1 then
		return function(upvals: { Upval }, envCell: EnvCell): ClosureFn
			local fn: ClosureFn
			fn = function(p1: any): ...any
				errState[1] = firstLine
				errState[2] = chunk
				return entry(p1, nil, nil, nil, nil, nil, upvals, fn, envCell)
			end
			return fn
		end
	elseif numparams == 2 then
		return function(upvals: { Upval }, envCell: EnvCell): ClosureFn
			local fn: ClosureFn
			fn = function(p1: any, p2: any): ...any
				errState[1] = firstLine
				errState[2] = chunk
				return entry(p1, p2, nil, nil, nil, nil, upvals, fn, envCell)
			end
			return fn
		end
	elseif numparams == 3 then
		return function(upvals: { Upval }, envCell: EnvCell): ClosureFn
			local fn: ClosureFn
			fn = function(p1: any, p2: any, p3: any): ...any
				errState[1] = firstLine
				errState[2] = chunk
				return entry(p1, p2, p3, nil, nil, nil, upvals, fn, envCell)
			end
			return fn
		end
	else
		return function(upvals: { Upval }, envCell: EnvCell): ClosureFn
			local fn: ClosureFn
			fn = function(p1: any, p2: any, p3: any, p4: any): ...any
				errState[1] = firstLine
				errState[2] = chunk
				return entry(p1, p2, p3, p4, nil, nil, upvals, fn, envCell)
			end
			return fn
		end
	end
end

local loopExitHandler: Handler? = nil
local loopExitPc: number = 0

-- Positional upvalue cell { backingTable, index, closedValue? }, closing redirects [1]=self and [2]=3.
local function closeUpvalue(uv: Upval)
	uv[3] = uv[1][uv[2]]
	uv[1] = uv
	uv[2] = 3
end

local function captureSlot(S: Stack, slot: number): Upval
	local pending: { [number]: Upval }? = S[4]
	if pending == nil then
		local t: { [number]: Upval } = {}
		S[4] = t
		local uv: Upval = { S, slot, false }
		t[slot] = uv
		return uv
	end
	local existing = pending[slot]
	if existing == nil then
		local uv: Upval = { S, slot, false }
		pending[slot] = uv
		return uv
	end
	return existing
end

local function closeAllUpvalues(S: Stack)
	local pending: { [number]: Upval }? = S[4]
	if pending ~= nil then
		for _, uv in pending do
			closeUpvalue(uv)
		end
		S[4] = nil
	end
end

local BRANCH_OPS: { [number]: boolean } = {
	[OP.jumpif] = true, [OP.jumpifnot] = true,
	[OP.jumpifnoteq] = true, [OP.jumpifnotne] = true, [OP.jumpifnotlt] = true,
	[OP.jumpifnotle] = true, [OP.jumpifnotgt] = true, [OP.jumpifnotge] = true,
	[OP.jumpifnoteqk] = true, [OP.jumpifnotnek] = true, [OP.jumpifnotltk] = true,
	[OP.jumpifnotlek] = true, [OP.jumpifnotgtk] = true, [OP.jumpifnotgek] = true,
	[OP.jumpnumifnoteq] = true, [OP.jumpnumifnotne] = true, [OP.jumpnumifnotlt] = true,
	[OP.jumpnumifnotle] = true, [OP.jumpnumifnotgt] = true, [OP.jumpnumifnotge] = true,
	[OP.jumpnumifnoteqk] = true, [OP.jumpnumifnotnek] = true, [OP.jumpnumifnotltk] = true,
	[OP.jumpnumifnotlek] = true, [OP.jumpnumifnotgtk] = true, [OP.jumpnumifnotgek] = true,
	[OP.gettable_jlt] = true, [OP.gettable_jeqk] = true,
}

local BOUNCED_OPS: { [number]: boolean } = {
	[OP.call] = true, [OP.callinternal] = true, [OP.callself] = true,
	[OP.callnative0] = true, [OP.callnative1] = true, [OP.callnative2] = true, [OP.callnative3] = true,
	[OP.subk_callself1] = true, [OP.getimport_call1] = true, [OP.getimport_call2] = true,
	[OP.forprep1] = true, [OP.forprep] = true, [OP.forgprep] = true,
}

local function makeCallHandler(mode: number, onNext: Handler, sA: number, b: number, c: number, line: number, chunk: string, isSelf: boolean): (Handler, Linker)
	local nextFn = onNext
	local function link(n: Handler, _t: Handler) nextFn = n end
	local function wrapCall(body: (Stack) -> ()): (Handler, Linker)
		if mode == 1 then
			return function(S: Stack): any
				body(S)
				return onNext(S)
			end, UNLINKED
		elseif mode == 2 then
			return function(S: Stack): any
				body(S)
				return false
			end, UNLINKED
		end
		return function(S: Stack): any
			body(S)
			return nextFn
		end, link
	end

	if b == 1 then
		if c == 2 then
			if mode == 1 then
				return function(S: Stack): any
					errState[1] = line
					errState[2] = chunk
					S[sA] = (if isSelf then S[7] else S[sA])()
					return onNext(S)
				end, UNLINKED
			elseif mode == 2 then
				return function(S: Stack): any
					errState[1] = line
					errState[2] = chunk
					S[sA] = (if isSelf then S[7] else S[sA])()
					return false
				end, UNLINKED
			end
			return function(S: Stack): any
				errState[1] = line
				errState[2] = chunk
				S[sA] = (if isSelf then S[7] else S[sA])()
				return nextFn
			end, link
		elseif c == 1 then
			return wrapCall(function(S: Stack)
				errState[1] = line
				errState[2] = chunk
				local callee = if isSelf then S[7] else S[sA]
				callee()
			end)
		elseif c == 3 then
			local s1 = sA + 1
			return wrapCall(function(S: Stack)
				errState[1] = line
				errState[2] = chunk
				S[sA], S[s1] = (if isSelf then S[7] else S[sA])()
			end)
		end
	elseif b == 2 then
		local s1 = sA + 1
		if c == 2 then
			if mode == 1 then
				return function(S: Stack): any
					errState[1] = line
					errState[2] = chunk
					S[sA] = (if isSelf then S[7] else S[sA])(S[s1])
					return onNext(S)
				end, UNLINKED
			elseif mode == 2 then
				return function(S: Stack): any
					errState[1] = line
					errState[2] = chunk
					S[sA] = (if isSelf then S[7] else S[sA])(S[s1])
					return false
				end, UNLINKED
			end
			return function(S: Stack): any
				errState[1] = line
				errState[2] = chunk
				S[sA] = (if isSelf then S[7] else S[sA])(S[s1])
				return nextFn
			end, link
		elseif c == 1 then
			return wrapCall(function(S: Stack)
				errState[1] = line
				errState[2] = chunk
				local callee = if isSelf then S[7] else S[sA]
				callee(S[s1])
			end)
		elseif c == 3 then
			return wrapCall(function(S: Stack)
				errState[1] = line
				errState[2] = chunk
				S[sA], S[s1] = (if isSelf then S[7] else S[sA])(S[s1])
			end)
		elseif c == 4 then
			local s2 = sA + 2
			return wrapCall(function(S: Stack)
				errState[1] = line
				errState[2] = chunk
				S[sA], S[s1], S[s2] = (if isSelf then S[7] else S[sA])(S[s1])
			end)
		end
	elseif b == 3 then
		local s1, s2 = sA + 1, sA + 2
		if c == 2 then
			if mode == 1 then
				return function(S: Stack): any
					errState[1] = line
					errState[2] = chunk
					S[sA] = (if isSelf then S[7] else S[sA])(S[s1], S[s2])
					return onNext(S)
				end, UNLINKED
			elseif mode == 2 then
				return function(S: Stack): any
					errState[1] = line
					errState[2] = chunk
					S[sA] = (if isSelf then S[7] else S[sA])(S[s1], S[s2])
					return false
				end, UNLINKED
			end
			return function(S: Stack): any
				errState[1] = line
				errState[2] = chunk
				S[sA] = (if isSelf then S[7] else S[sA])(S[s1], S[s2])
				return nextFn
			end, link
		elseif c == 1 then
			return wrapCall(function(S: Stack)
				errState[1] = line
				errState[2] = chunk
				local callee = if isSelf then S[7] else S[sA]
				callee(S[s1], S[s2])
			end)
		elseif c == 3 then
			return wrapCall(function(S: Stack)
				errState[1] = line
				errState[2] = chunk
				S[sA], S[s1] = (if isSelf then S[7] else S[sA])(S[s1], S[s2])
			end)
		end
	elseif b == 4 then
		local s1, s2, s3 = sA + 1, sA + 2, sA + 3
		if c == 2 then
			return wrapCall(function(S: Stack)
				errState[1] = line
				errState[2] = chunk
				S[sA] = (if isSelf then S[7] else S[sA])(S[s1], S[s2], S[s3])
			end)
		elseif c == 1 then
			return wrapCall(function(S: Stack)
				errState[1] = line
				errState[2] = chunk
				local callee = if isSelf then S[7] else S[sA]
				callee(S[s1], S[s2], S[s3])
			end)
		elseif c == 5 then
			return wrapCall(function(S: Stack)
				errState[1] = line
				errState[2] = chunk
				S[sA], S[s1], S[s2], S[s3] = (if isSelf then S[7] else S[sA])(S[s1], S[s2], S[s3])
			end)
		end
	elseif b == 5 then
		local s1, s2, s3, s4 = sA + 1, sA + 2, sA + 3, sA + 4
		if c == 2 then
			return wrapCall(function(S: Stack)
				errState[1] = line
				errState[2] = chunk
				S[sA] = (if isSelf then S[7] else S[sA])(S[s1], S[s2], S[s3], S[s4])
			end)
		elseif c == 1 then
			return wrapCall(function(S: Stack)
				errState[1] = line
				errState[2] = chunk
				local callee = if isSelf then S[7] else S[sA]
				callee(S[s1], S[s2], S[s3], S[s4])
			end)
		end
	elseif b == 6 then
		local s1, s2, s3, s4, s5 = sA + 1, sA + 2, sA + 3, sA + 4, sA + 5
		if c == 2 then
			return wrapCall(function(S: Stack)
				errState[1] = line
				errState[2] = chunk
				S[sA] = (if isSelf then S[7] else S[sA])(S[s1], S[s2], S[s3], S[s4], S[s5])
			end)
		elseif c == 1 then
			return wrapCall(function(S: Stack)
				errState[1] = line
				errState[2] = chunk
				local callee = if isSelf then S[7] else S[sA]
				callee(S[s1], S[s2], S[s3], S[s4], S[s5])
			end)
		end
	end

	local function exec(S: Stack)
		errState[1] = line
		errState[2] = chunk
		local fn = if isSelf then S[7] else S[sA]
		local lastArg = if b == 0 then (S[5] :: number) - 1 else sA + b - 1
		if c == 1 then
			fn(table_unpack(S, sA + 1, lastArg))
		elseif c == 2 then
			S[sA] = fn(table_unpack(S, sA + 1, lastArg))
		elseif c == 3 then
			S[sA], S[sA + 1] = fn(table_unpack(S, sA + 1, lastArg))
		elseif c == 4 then
			S[sA], S[sA + 1], S[sA + 2] = fn(table_unpack(S, sA + 1, lastArg))
		elseif c == 5 then
			S[sA], S[sA + 1], S[sA + 2], S[sA + 3] = fn(table_unpack(S, sA + 1, lastArg))
		elseif c == 0 then
			local rets = table_pack(fn(table_unpack(S, sA + 1, lastArg)))
			local n = rets.n
			for i = 1, n do S[sA + i - 1] = rets[i] end
			S[5] = sA + n
		else
			local want = c - 1
			local rets = table_pack(fn(table_unpack(S, sA + 1, lastArg)))
			for i = 1, want do S[sA + i - 1] = rets[i] end
		end
	end
	if mode == 1 then
		return function(S: Stack): any
			exec(S)
			return onNext(S)
		end, UNLINKED
	elseif mode == 2 then
		return function(S: Stack): any
			exec(S)
			return false
		end, UNLINKED
	end
	return function(S: Stack): any
		exec(S)
		return nextFn
	end, link
end

-- mode bit 1 = fallthrough chained, bit 2 = target chained.
local function makeBranch(mode: number, onNext: Handler, onTarget: Handler, pred: (Stack) -> boolean): (Handler, Linker)
	local nextFn = onNext
	local targetFn = onTarget
	local function link(n: Handler, t: Handler)
		nextFn = n
		targetFn = t
	end
	if mode == 3 then
		return function(S: Stack): any
			return if pred(S) then onTarget(S) else onNext(S)
		end, UNLINKED
	elseif mode == 2 then
		return function(S: Stack): any
			return if pred(S) then onTarget(S) else nextFn
		end, link
	elseif mode == 1 then
		return function(S: Stack): any
			return if pred(S) then targetFn else onNext(S)
		end, link
	end
	return function(S: Stack): any
		return if pred(S) then targetFn else nextFn
	end, link
end

local function makeCmpBranch(
		op: number,
		mode: number,
		onNext: Handler,
		onTarget: Handler,
		sB: number,
		sC: number,
		kVal: any,
		line: number,
		trackLine: boolean
	): (Handler, Linker)
	local nextFn = onNext
	local targetFn = onTarget
	local function link(n: Handler, t: Handler)
		nextFn = n
		targetFn = t
	end

	if op == OP.jumpifnoteq or op == OP.jumpnumifnoteq then
		if mode == 3 then
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] == S[sC] then onNext(S) else onTarget(S)
			end, UNLINKED
		elseif mode == 1 then
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] == S[sC] then onNext(S) else targetFn
			end, link
		elseif mode == 2 then
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] == S[sC] then nextFn else onTarget(S)
			end, link
		else
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] == S[sC] then nextFn else targetFn
			end, link
		end
	elseif op == OP.jumpifnotne or op == OP.jumpnumifnotne then
		if mode == 3 then
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] ~= S[sC] then onNext(S) else onTarget(S)
			end, UNLINKED
		elseif mode == 1 then
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] ~= S[sC] then onNext(S) else targetFn
			end, link
		elseif mode == 2 then
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] ~= S[sC] then nextFn else onTarget(S)
			end, link
		else
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] ~= S[sC] then nextFn else targetFn
			end, link
		end
	elseif op == OP.jumpifnotlt or op == OP.jumpnumifnotlt then
		if mode == 3 then
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] < S[sC] then onNext(S) else onTarget(S)
			end, UNLINKED
		elseif mode == 1 then
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] < S[sC] then onNext(S) else targetFn
			end, link
		elseif mode == 2 then
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] < S[sC] then nextFn else onTarget(S)
			end, link
		else
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] < S[sC] then nextFn else targetFn
			end, link
		end
	elseif op == OP.jumpifnotle or op == OP.jumpnumifnotle then
		if mode == 3 then
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] <= S[sC] then onNext(S) else onTarget(S)
			end, UNLINKED
		elseif mode == 1 then
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] <= S[sC] then onNext(S) else targetFn
			end, link
		elseif mode == 2 then
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] <= S[sC] then nextFn else onTarget(S)
			end, link
		else
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] <= S[sC] then nextFn else targetFn
			end, link
		end
	elseif op == OP.jumpifnotgt or op == OP.jumpnumifnotgt then
		if mode == 3 then
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] > S[sC] then onNext(S) else onTarget(S)
			end, UNLINKED
		elseif mode == 1 then
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] > S[sC] then onNext(S) else targetFn
			end, link
		elseif mode == 2 then
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] > S[sC] then nextFn else onTarget(S)
			end, link
		else
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] > S[sC] then nextFn else targetFn
			end, link
		end
	elseif op == OP.jumpifnotge or op == OP.jumpnumifnotge then
		if mode == 3 then
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] >= S[sC] then onNext(S) else onTarget(S)
			end, UNLINKED
		elseif mode == 1 then
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] >= S[sC] then onNext(S) else targetFn
			end, link
		elseif mode == 2 then
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] >= S[sC] then nextFn else onTarget(S)
			end, link
		else
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] >= S[sC] then nextFn else targetFn
			end, link
		end
	elseif op == OP.jumpifnoteqk or op == OP.jumpnumifnoteqk then
		if mode == 3 then
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] == kVal then onNext(S) else onTarget(S)
			end, UNLINKED
		elseif mode == 1 then
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] == kVal then onNext(S) else targetFn
			end, link
		elseif mode == 2 then
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] == kVal then nextFn else onTarget(S)
			end, link
		else
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] == kVal then nextFn else targetFn
			end, link
		end
	elseif op == OP.jumpifnotnek or op == OP.jumpnumifnotnek then
		if mode == 3 then
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] ~= kVal then onNext(S) else onTarget(S)
			end, UNLINKED
		elseif mode == 1 then
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] ~= kVal then onNext(S) else targetFn
			end, link
		elseif mode == 2 then
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] ~= kVal then nextFn else onTarget(S)
			end, link
		else
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] ~= kVal then nextFn else targetFn
			end, link
		end
	elseif op == OP.jumpifnotltk or op == OP.jumpnumifnotltk then
		if mode == 3 then
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] < kVal then onNext(S) else onTarget(S)
			end, UNLINKED
		elseif mode == 1 then
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] < kVal then onNext(S) else targetFn
			end, link
		elseif mode == 2 then
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] < kVal then nextFn else onTarget(S)
			end, link
		else
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] < kVal then nextFn else targetFn
			end, link
		end
	elseif op == OP.jumpifnotlek or op == OP.jumpnumifnotlek then
		if mode == 3 then
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] <= kVal then onNext(S) else onTarget(S)
			end, UNLINKED
		elseif mode == 1 then
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] <= kVal then onNext(S) else targetFn
			end, link
		elseif mode == 2 then
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] <= kVal then nextFn else onTarget(S)
			end, link
		else
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] <= kVal then nextFn else targetFn
			end, link
		end
	elseif op == OP.jumpifnotgtk or op == OP.jumpnumifnotgtk then
		if mode == 3 then
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] > kVal then onNext(S) else onTarget(S)
			end, UNLINKED
		elseif mode == 1 then
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] > kVal then onNext(S) else targetFn
			end, link
		elseif mode == 2 then
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] > kVal then nextFn else onTarget(S)
			end, link
		else
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] > kVal then nextFn else targetFn
			end, link
		end
	elseif op == OP.jumpifnotgek or op == OP.jumpnumifnotgek then
		if mode == 3 then
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] >= kVal then onNext(S) else onTarget(S)
			end, UNLINKED
		elseif mode == 1 then
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] >= kVal then onNext(S) else targetFn
			end, link
		elseif mode == 2 then
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] >= kVal then nextFn else onTarget(S)
			end, link
		else
			return function(S: Stack): any
				if trackLine then errState[1] = line end
				return if S[sB] >= kVal then nextFn else targetFn
			end, link
		end
	elseif op == OP.gettable_jlt then
		local sKey: number = kVal
		if mode == 3 then
			return function(S: Stack): any
				errState[1] = line
				return if S[sB] < S[sC][S[sKey]] then onNext(S) else onTarget(S)
			end, UNLINKED
		elseif mode == 1 then
			return function(S: Stack): any
				errState[1] = line
				return if S[sB] < S[sC][S[sKey]] then onNext(S) else targetFn
			end, link
		elseif mode == 2 then
			return function(S: Stack): any
				errState[1] = line
				return if S[sB] < S[sC][S[sKey]] then nextFn else onTarget(S)
			end, link
		else
			return function(S: Stack): any
				errState[1] = line
				return if S[sB] < S[sC][S[sKey]] then nextFn else targetFn
			end, link
		end
	elseif op == OP.gettable_jeqk then
		if mode == 3 then
			return function(S: Stack): any
				errState[1] = line
				return if S[sB][S[sC]] == kVal then onNext(S) else onTarget(S)
			end, UNLINKED
		elseif mode == 1 then
			return function(S: Stack): any
				errState[1] = line
				return if S[sB][S[sC]] == kVal then onNext(S) else targetFn
			end, link
		elseif mode == 2 then
			return function(S: Stack): any
				errState[1] = line
				return if S[sB][S[sC]] == kVal then nextFn else onTarget(S)
			end, link
		else
			return function(S: Stack): any
				errState[1] = line
				return if S[sB][S[sC]] == kVal then nextFn else targetFn
			end, link
		end
	end
	error(`Vm: unexpected branch op {OP_NAME[op]}`)
end

type CompiledProto = {
	proto: DProto,
	factory: FactoryFn,
	slowFactory: FactoryFn?,
	expectedUpvalFns: { [number]: any }?,
	buildSlow: (() -> FactoryFn)?,
}

local function makeFactory(
		proto: DProto,
		first: Handler,
		retShape: string,
		hasLocalCaptures: boolean,
		usesEnv: boolean,
		usesSelf: boolean,
		usesFenv: boolean,
		tailSlot: number?,
		chunk: string
	): (upvals: { Upval }, envCell: EnvCell) -> ClosureFn
	local maxSlot = if tailSlot ~= nil then tailSlot else proto.maxstack + REG_BASE
	local numparams = proto.numparams
	local isvararg = proto.isvararg
	local spare: Stack? = nil
	local head: Stack? = nil

	local function acquireSlow(): Stack
		local p = head
		if p ~= nil then
			head = p[5]
			return p
		end
		return table_create(maxSlot) :: Stack
	end

	local function releaseSlow(S: Stack)
		S[5] = head
		head = S
	end

	if not usesFenv and not isvararg and numparams <= 6 and tailSlot == nil then
		if retShape == "one" then
			if numparams == 0 then
				return function(upvals: { Upval }, envCell: EnvCell): ClosureFn
					local fn: ClosureFn
					fn = function(): any
						local S: Stack
						if spare ~= nil then
							S = spare
							spare = nil
						else
							S = acquireSlow()
						end
						S[1] = upvals
						if usesEnv then S[6] = envCell end
						if usesSelf then S[7] = fn end
						local nextH: any = first(S)
						while nextH do nextH = (nextH :: Handler)(S) end
						if hasLocalCaptures and S[4] ~= nil then closeAllUpvalues(S) end
						if spare == nil then spare = S else releaseSlow(S) end
						return S[1]
					end
					return fn
				end
			elseif numparams == 1 then
				return function(upvals: { Upval }, envCell: EnvCell): ClosureFn
					local fn: ClosureFn
					fn = function(p1: any): any
						local S: Stack
						if spare ~= nil then
							S = spare
							spare = nil
						else
							S = acquireSlow()
						end
						S[1] = upvals
						if usesEnv then S[6] = envCell end
						if usesSelf then S[7] = fn end
						S[8] = p1
						local nextH: any = first(S)
						while nextH do nextH = (nextH :: Handler)(S) end
						if hasLocalCaptures and S[4] ~= nil then closeAllUpvalues(S) end
						if spare == nil then spare = S else releaseSlow(S) end
						return S[1]
					end
					return fn
				end
			elseif numparams == 2 then
				return function(upvals: { Upval }, envCell: EnvCell): ClosureFn
					local fn: ClosureFn
					fn = function(p1: any, p2: any): any
						local S: Stack
						if spare ~= nil then
							S = spare
							spare = nil
						else
							S = acquireSlow()
						end
						S[1] = upvals
						if usesEnv then S[6] = envCell end
						if usesSelf then S[7] = fn end
						S[8] = p1
						S[9] = p2
						local nextH: any = first(S)
						while nextH do nextH = (nextH :: Handler)(S) end
						if hasLocalCaptures and S[4] ~= nil then closeAllUpvalues(S) end
						if spare == nil then spare = S else releaseSlow(S) end
						return S[1]
					end
					return fn
				end
			else
				return function(upvals: { Upval }, envCell: EnvCell): ClosureFn
					local fn: ClosureFn
					fn = function(p1: any, p2: any, p3: any, p4: any, p5: any, p6: any): any
						local S: Stack
						if spare ~= nil then
							S = spare
							spare = nil
						else
							S = acquireSlow()
						end
						S[1] = upvals
						if usesEnv then S[6] = envCell end
						if usesSelf then S[7] = fn end
						S[8] = p1
						S[9] = p2
						S[10] = p3
						if numparams >= 4 then S[11] = p4 end
						if numparams >= 5 then S[12] = p5 end
						if numparams >= 6 then S[13] = p6 end
						local nextH: any = first(S)
						while nextH do nextH = (nextH :: Handler)(S) end
						if hasLocalCaptures and S[4] ~= nil then closeAllUpvalues(S) end
						if spare == nil then spare = S else releaseSlow(S) end
						return S[1]
					end
					return fn
				end
			end
		elseif retShape == "none" then
			if numparams == 0 then
				return function(upvals: { Upval }, envCell: EnvCell): ClosureFn
					local fn: ClosureFn
					fn = function()
						local S: Stack
						if spare ~= nil then
							S = spare
							spare = nil
						else
							S = acquireSlow()
						end
						S[1] = upvals
						if usesEnv then S[6] = envCell end
						if usesSelf then S[7] = fn end
						local nextH: any = first(S)
						while nextH do nextH = (nextH :: Handler)(S) end
						if hasLocalCaptures and S[4] ~= nil then closeAllUpvalues(S) end
						if spare == nil then spare = S else releaseSlow(S) end
					end
					return fn
				end
			elseif numparams == 1 then
				return function(upvals: { Upval }, envCell: EnvCell): ClosureFn
					local fn: ClosureFn
					fn = function(p1: any)
						local S: Stack
						if spare ~= nil then
							S = spare
							spare = nil
						else
							S = acquireSlow()
						end
						S[1] = upvals
						if usesEnv then S[6] = envCell end
						if usesSelf then S[7] = fn end
						S[8] = p1
						local nextH: any = first(S)
						while nextH do nextH = (nextH :: Handler)(S) end
						if hasLocalCaptures and S[4] ~= nil then closeAllUpvalues(S) end
						if spare == nil then spare = S else releaseSlow(S) end
					end
					return fn
				end
			elseif numparams == 2 then
				return function(upvals: { Upval }, envCell: EnvCell): ClosureFn
					local fn: ClosureFn
					fn = function(p1: any, p2: any)
						local S: Stack
						if spare ~= nil then
							S = spare
							spare = nil
						else
							S = acquireSlow()
						end
						S[1] = upvals
						if usesEnv then S[6] = envCell end
						if usesSelf then S[7] = fn end
						S[8] = p1
						S[9] = p2
						local nextH: any = first(S)
						while nextH do nextH = (nextH :: Handler)(S) end
						if hasLocalCaptures and S[4] ~= nil then closeAllUpvalues(S) end
						if spare == nil then spare = S else releaseSlow(S) end
					end
					return fn
				end
			else
				return function(upvals: { Upval }, envCell: EnvCell): ClosureFn
					local fn: ClosureFn
					fn = function(p1: any, p2: any, p3: any, p4: any, p5: any, p6: any)
						local S: Stack
						if spare ~= nil then
							S = spare
							spare = nil
						else
							S = acquireSlow()
						end
						S[1] = upvals
						if usesEnv then S[6] = envCell end
						if usesSelf then S[7] = fn end
						S[8] = p1
						S[9] = p2
						S[10] = p3
						if numparams >= 4 then S[11] = p4 end
						if numparams >= 5 then S[12] = p5 end
						if numparams >= 6 then S[13] = p6 end
						local nextH: any = first(S)
						while nextH do nextH = (nextH :: Handler)(S) end
						if hasLocalCaptures and S[4] ~= nil then closeAllUpvalues(S) end
						if spare == nil then spare = S else releaseSlow(S) end
					end
					return fn
				end
			end
		elseif retShape == "two" then
			return function(upvals: { Upval }, envCell: EnvCell): ClosureFn
				local fn: ClosureFn
				fn = function(p1: any, p2: any, p3: any, p4: any, p5: any, p6: any): (any, any)
					local S: Stack
					if spare ~= nil then
						S = spare
						spare = nil
					else
						S = acquireSlow()
					end
					S[1] = upvals
					if usesEnv then S[6] = envCell end
					if usesSelf then S[7] = fn end
					if numparams >= 1 then S[8] = p1 end
					if numparams >= 2 then S[9] = p2 end
					if numparams >= 3 then S[10] = p3 end
					if numparams >= 4 then S[11] = p4 end
					if numparams >= 5 then S[12] = p5 end
					if numparams >= 6 then S[13] = p6 end
					local nextH: any = first(S)
					while nextH do nextH = (nextH :: Handler)(S) end
					if hasLocalCaptures and S[4] ~= nil then closeAllUpvalues(S) end
					if spare == nil then spare = S else releaseSlow(S) end
					return S[1], S[2]
				end
				return fn
			end
		elseif retShape == "tail" then
			return function(upvals: { Upval }, envCell: EnvCell): ClosureFn
				local fn: ClosureFn
				fn = function(p1: any, p2: any, p3: any, p4: any, p5: any, p6: any): ...any
					local S: Stack
					if spare ~= nil then
						S = spare
						spare = nil
					else
						S = acquireSlow()
					end
					S[1] = upvals
					if usesEnv then S[6] = envCell end
					if usesSelf then S[7] = fn end
					if numparams >= 1 then S[8] = p1 end
					if numparams >= 2 then S[9] = p2 end
					if numparams >= 3 then S[10] = p3 end
					if numparams >= 4 then S[11] = p4 end
					if numparams >= 5 then S[12] = p5 end
					if numparams >= 6 then S[13] = p6 end
					local nextH: any = first(S)
					while nextH do nextH = (nextH :: Handler)(S) end
					local kind = S[3]
					if kind < 0 then
						local callee = S[1]
						if kind == -2 then
							local a1 = S[2]
							if spare == nil then spare = S else releaseSlow(S) end
							return callee(a1)
						elseif kind == -3 then
							local a1, a2 = S[2], S[4]
							S[4] = nil
							if spare == nil then spare = S else releaseSlow(S) end
							return callee(a1, a2)
						elseif kind == -1 then
							if spare == nil then spare = S else releaseSlow(S) end
							return callee()
						elseif kind == -4 then
							local a1, a2, a3 = S[2], S[4], S[6]
							S[4] = nil
							if spare == nil then spare = S else releaseSlow(S) end
							return callee(a1, a2, a3)
						else
							local a1, a2, a3, a4 = S[2], S[4], S[6], S[7]
							S[4] = nil
							if spare == nil then spare = S else releaseSlow(S) end
							return callee(a1, a2, a3, a4)
						end
					end
					if hasLocalCaptures and S[4] ~= nil then closeAllUpvalues(S) end
					if spare == nil then spare = S else releaseSlow(S) end
					if kind == 1 then
						return S[1]
					elseif kind == 0 then
						return
					elseif kind == 2 then
						return S[1], S[2]
					end
					return table_unpack(S, S[1], S[2])
				end
				return fn
			end
		end
	end

	return function(upvals: { Upval }, envCell: EnvCell): ClosureFn
		local fn: ClosureFn
		fn = function(...: any): ...any
			local S: Stack
			if spare ~= nil then
				S = spare
				spare = nil
			else
				S = acquireSlow()
			end
			local argc = select("#", ...)
			S[1] = upvals
			S[6] = envCell
			S[7] = fn
			if tailSlot ~= nil then S[tailSlot] = 0 end
			if isvararg then
				if numparams == 0 then
					S[2] = if argc == 0 then EMPTY_VARARGS else { ... }
					S[3] = argc
				else
					local args = { ... }
					for i = 1, numparams do S[REG_BASE + i] = args[i] end
					local nv = argc - numparams
					if nv > 0 then
						local va = table_create(nv)
						for i = 1, nv do va[i] = args[numparams + i] end
						S[2] = va
						S[3] = nv
					else
						S[2] = EMPTY_VARARGS
						S[3] = 0
					end
				end
			else
				if numparams == 1 then
					S[8] = ...
				elseif numparams == 2 then
					local p1, p2 = ...
					S[8] = p1
					S[9] = p2
				elseif numparams == 3 then
					local p1, p2, p3 = ...
					S[8] = p1
					S[9] = p2
					S[10] = p3
				elseif numparams == 4 then
					local p1, p2, p3, p4 = ...
					S[8] = p1
					S[9] = p2
					S[10] = p3
					S[11] = p4
				elseif numparams > 4 then
					local args = { ... }
					for i = 1, numparams do S[REG_BASE + i] = args[i] end
				end
			end

			local prevEnv: EnvCell? = nil
			if usesFenv then
				envStackTop += 1
				envStack[envStackTop] = envCell
				prevEnv = currentEnvCell
				currentEnvCell = envCell
			end

			errState[2] = chunk
			local nextH: any = first(S)
			while nextH do nextH = (nextH :: Handler)(S) end

			if usesFenv then
				envStack[envStackTop] = nil
				envStackTop -= 1
				currentEnvCell = prevEnv
			end

			if retShape == "one" then
				if hasLocalCaptures and S[4] ~= nil then closeAllUpvalues(S) end
				if spare == nil then spare = S else releaseSlow(S) end
				return S[1]
			elseif retShape == "none" then
				if hasLocalCaptures and S[4] ~= nil then closeAllUpvalues(S) end
				if spare == nil then spare = S else releaseSlow(S) end
				return
			elseif retShape == "two" then
				if hasLocalCaptures and S[4] ~= nil then closeAllUpvalues(S) end
				if spare == nil then spare = S else releaseSlow(S) end
				return S[1], S[2]
			end
			local kind = S[3]
			if kind < 0 then
				local callee = S[1]
				if kind == -2 then
					local a1 = S[2]
					if spare == nil then spare = S else releaseSlow(S) end
					return callee(a1)
				elseif kind == -3 then
					local a1, a2 = S[2], S[4]
					S[4] = nil
					if spare == nil then spare = S else releaseSlow(S) end
					return callee(a1, a2)
				elseif kind == -1 then
					if spare == nil then spare = S else releaseSlow(S) end
					return callee()
				elseif kind == -4 then
					local a1, a2, a3 = S[2], S[4], S[6]
					S[4] = nil
					if spare == nil then spare = S else releaseSlow(S) end
					return callee(a1, a2, a3)
				else
					local a1, a2, a3, a4 = S[2], S[4], S[6], S[7]
					S[4] = nil
					if spare == nil then spare = S else releaseSlow(S) end
					return callee(a1, a2, a3, a4)
				end
			end
			if hasLocalCaptures and S[4] ~= nil then closeAllUpvalues(S) end
			if spare == nil then spare = S else releaseSlow(S) end
			if kind == 1 then
				return S[1]
			elseif kind == 0 then
				return
			elseif kind == 2 then
				return S[1], S[2]
			end
			return table_unpack(S, S[1], S[2])
		end
		if usesFenv then closureEnvMap[fn] = envCell end
		return fn
	end
end

local function checkForBounds(init: any, limit: any, step: any, line: number, chunk: string): (number, number, number)
	if type(init) ~= "number" then
		init = tonumber(init)
		if init == nil then
			errState[1] = line
			errState[2] = chunk
			error("'for' initial value must be a number", 0)
		end
	end
	if type(limit) ~= "number" then
		limit = tonumber(limit)
		if limit == nil then
			errState[1] = line
			errState[2] = chunk
			error("'for' limit must be a number", 0)
		end
	end
	if type(step) ~= "number" then
		step = tonumber(step)
		if step == nil then
			errState[1] = line
			errState[2] = chunk
			error("'for' step must be a number", 0)
		end
	end
	return init, limit, step
end

local function lookupEnvBuiltin(env: EnvTable, bid: number): any
	local root = BUILTIN_ROOT[bid]
	local field = BUILTIN_FIELD[bid]
	if root == "" then
		return env[field]
	end
	return env[root][field]
end

local RET_SHAPES = { [0] = "none", [1] = "one", [2] = "two", [3] = "any" }

function Vm.loadModule(module: Module, env: EnvTable, chunkname: string?): ClosureFn
	if not module.resolved then
		resolveModuleConstants(module)
	end
	local chunk = chunkname or module.chunkname or '[string "..."]'
	module.chunkname = chunk

	local modFlags = module.flags or 0
	local usesFenv = bit32_btest(modFlags, 2) or (getmetatable(env) ~= nil)
	local stdlibClean = isStdlibEnvClean(env, module.usedStdlibRoots)
	local rootCell: EnvCell = { env }
	local compiled: { FactoryFn } = table_create(#module.protos) :: { FactoryFn }

	local function bindProto(pid: number): FactoryFn
		local proto = module.protos[pid]
		local fastPlan = proto.fastPlan
		if fastPlan ~= nil and not usesFenv and (stdlibClean or not bit32_btest(fastPlan.flags, 16)) then
			return bindFastPlan(proto, fastPlan, module.constants, chunk)
		end

		local ops = proto.ops
		local insA = proto.insA
		local insB = proto.insB
		local insC = proto.insC
		local insAux = proto.insAux
		local insLine = proto.insLine
		local insJump = proto.insJump
		local count = proto.count

		local pflags = proto.flags or 0
		local hasLocalCaptures = bit32_btest(pflags, 1)
		local usesEnv = bit32_btest(pflags, 2)
		local usesSelf = bit32_btest(pflags, 4)
		local hasTailSelf = bit32_btest(pflags, 8)
		local retShape = RET_SHAPES[bit32_extract(pflags, 5, 2)] or "any"
		local tailSlot: number? = if hasTailSelf then proto.maxstack + REG_BASE + 1 else nil

		local loopEnd: { [number]: number } = {}
		local loopKind: { [number]: number } = {}
		local loopOfEnd: { [number]: number } = {}
		local region: { [number]: number } = {}
		local parentLoop: { [number]: number } = {}
		local loopReadsA: { [number]: boolean } = {}
		local acyclicLoop: { [number]: boolean } = {}
		for _, entry in proto.loops do
			local lp = entry.lp
			local le = entry.le
			local lf = entry.flags
			loopEnd[lp] = le
			loopKind[lp] = bit32_band(lf, 3)
			loopOfEnd[le] = lp
			if entry.parentLp > 0 then parentLoop[lp] = entry.parentLp end
			if bit32_btest(lf, 4) then acyclicLoop[lp] = true end
			if bit32_btest(lf, 8) then loopReadsA[lp] = true end
		end
		for lp, le in loopEnd do
			local span = le - lp
			for i = lp + 1, le - 1 do
				local prev = region[i]
				if prev == nil or span < (loopEnd[prev] - prev) then
					region[i] = lp
				end
			end
		end

		local function resolveDest(dst: number): number
			local cur = dst
			local hops = 0
			local visited: { [number]: boolean }? = nil
			while cur <= count do
				local op = ops[cur]
				if op == OP.nop then
					cur += 1
				elseif op == OP.jump then
					if hops >= 32 then
						if visited == nil then
							visited = {}
						end
						if (visited :: { [number]: boolean })[cur] then
							return cur
						end
						(visited :: { [number]: boolean })[cur] = true
					end
					cur = cur + 1 + insJump[cur]
				else
					break
				end
				hops += 1
			end
			return cur
		end

		local handlers: { [number]: Handler } = {}
		local linkers: { [number]: Linker } = {}
		local chainDepth: { [number]: number } = {}
		local pendingLinks: { { pc: number, nextDst: number?, targetDst: number?, loopCtx: number? } } = {}

		local implicitReturn: Handler = function(S: Stack): any
			if retShape == "any" then S[3] = 0 end
			return nil
		end
		handlers[count + 1] = implicitReturn

		local function makeLoopExitThunk(targetPc: number, resolvedHandler: Handler?): (Handler, ((Handler) -> ())?)
			local h = resolvedHandler
			if h ~= nil then
				return function(_S: Stack): any
					loopExitHandler = h
					loopExitPc = targetPc
					return nil
				end, nil
			end
			return function(_S: Stack): any
				loopExitHandler = h
				loopExitPc = targetPc
				return nil
			end, function(target: Handler) h = target end
		end

		local exitPatchList: { { patch: (Handler) -> (), dst: number } } = {}

		local function classifyEdge(srcPc: number, rawDst: number, srcLoop: number?): (Handler, boolean, boolean, number)
			local dst = resolveDest(rawDst)
			if srcLoop ~= nil then
				local le = loopEnd[srcLoop]
				if dst == le then
					return LATCH, true, false, 0
				elseif dst < srcLoop or dst > le then
					local targetH = handlers[dst]
					local thunk, patch = makeLoopExitThunk(dst, targetH)
					if patch ~= nil then
						exitPatchList[#exitPatchList + 1] = { patch = patch, dst = dst }
					end
					return thunk, true, false, 0
				end
			end
			if dst > count then
				return implicitReturn, true, false, 0
			end
			local dstOp = ops[dst]
			local isBounced = BOUNCED_OPS[dstOp] == true
			local targetH = handlers[dst]
			if targetH ~= nil and dst > srcPc and not isBounced and (chainDepth[dst] or 0) < CHAIN_LIMIT then
				return targetH, true, false, dst
			end
			return targetH or implicitReturn, false, true, dst
		end

		local function wrapSingle(mode: number, onNext: Handler, body: (Stack) -> ()): (Handler, Linker)
			if mode == 1 then
				return function(S: Stack): any
					body(S)
					return onNext(S)
				end, UNLINKED
			elseif mode == 2 then
				return function(S: Stack): any
					body(S)
					return false
				end, UNLINKED
			end
			local n = onNext
			return function(S: Stack): any
				body(S)
				return n
			end, function(x: Handler, _t: Handler) n = x end
		end

		for pc = count, 1, -1 do
			local op = ops[pc]
			if op == OP.nop or op == OP.jump or loopOfEnd[pc] ~= nil then continue end

			local a = insA[pc]
			local b = insB[pc]
			local c = insC[pc]
			local aux = insAux[pc]
			local line = insLine[pc]
			local sA = a + REG_BASE
			local srcLoop = region[pc]

			local h: Handler
			local lnk: Linker = UNLINKED
			local cDepth = 0

			if loopEnd[pc] ~= nil then
				local le = loopEnd[pc]
				local lk = loopKind[pc]
				local afterH, _afterChain, afterPatch, afterDst = classifyEdge(pc, le + 1, srcLoop)
				local afterLink = afterH
				if lk == 1 or lk == 2 then
					local bodyDst = resolveDest(pc + 1)
					local bodyFn: Handler = if bodyDst == le then LATCH else (handlers[bodyDst] or LATCH)
					local sLim = sA + 1
					local sStep = sA + 2
					local sVis = if lk == 1 then sA + 2 else sA + 3
					local writeA = loopReadsA[pc] == true
					local isAcyclic = acyclicLoop[pc] == true
					local outerLp = parentLoop[pc]
					local outerEnd = if outerLp ~= nil then loopEnd[outerLp] else nil

					local function takeExit(): any
						local ex = loopExitHandler
						if ex == nil then return nil end
						if outerLp ~= nil then
							local epc = loopExitPc
							if epc == outerEnd then
								loopExitHandler = nil
								return false
							elseif epc < outerLp or epc > (outerEnd :: number) then
								return nil
							end
						end
						loopExitHandler = nil
						return ex
					end

					if lk == 1 then
						if isAcyclic and bodyFn ~= LATCH and not writeA then
							h = function(S: Stack): any
								local init, limit = S[sA], S[sLim]
								if type(init) ~= "number" then
									init = tonumber(init)
									if init == nil then
										errState[1] = line
										error("'for' initial value must be a number", 0)
									end
								end
								if type(limit) ~= "number" then
									limit = tonumber(limit)
									if limit == nil then
										errState[1] = line
										error("'for' limit must be a number", 0)
									end
								end
								for idx = init, limit do
									S[sVis] = idx
									bodyFn(S)
								end
								return afterLink
							end
						else
							h = function(S: Stack): any
								local init, limit = S[sA], S[sLim]
								if type(init) ~= "number" then
									init = tonumber(init)
									if init == nil then
										errState[1] = line
										error("'for' initial value must be a number", 0)
									end
								end
								if type(limit) ~= "number" then
									limit = tonumber(limit)
									if limit == nil then
										errState[1] = line
										error("'for' limit must be a number", 0)
									end
								end
								for idx = init, limit do
									if writeA then S[sA] = idx end
									S[sVis] = idx
									local fn: any = bodyFn(S)
									while fn do fn = (fn :: Handler)(S) end
									if fn == nil then return takeExit() end
								end
								return afterLink
							end
						end
					else
						if isAcyclic and bodyFn ~= LATCH and not writeA then
							h = function(S: Stack): any
								local init, limit, step = S[sA], S[sLim], S[sStep]
								if type(init) ~= "number" then
									init = tonumber(init)
									if init == nil then
										errState[1] = line
										error("'for' initial value must be a number", 0)
									end
								end
								if type(limit) ~= "number" then
									limit = tonumber(limit)
									if limit == nil then
										errState[1] = line
										error("'for' limit must be a number", 0)
									end
								end
								if type(step) ~= "number" then
									step = tonumber(step)
									if step == nil then
										errState[1] = line
										error("'for' step must be a number", 0)
									end
								end
								for idx = init, limit, step do
									S[sVis] = idx
									bodyFn(S)
								end
								return afterLink
							end
						else
							h = function(S: Stack): any
								local init, limit, step = S[sA], S[sLim], S[sStep]
								if type(init) ~= "number" then
									init = tonumber(init)
									if init == nil then
										errState[1] = line
										error("'for' initial value must be a number", 0)
									end
								end
								if type(limit) ~= "number" then
									limit = tonumber(limit)
									if limit == nil then
										errState[1] = line
										error("'for' limit must be a number", 0)
									end
								end
								if type(step) ~= "number" then
									step = tonumber(step)
									if step == nil then
										errState[1] = line
										error("'for' step must be a number", 0)
									end
								end
								for idx = init, limit, step do
									if writeA then S[sA] = idx end
									S[sVis] = idx
									local fn: any = bodyFn(S)
									while fn do fn = (fn :: Handler)(S) end
									if fn == nil then return takeExit() end
								end
								return afterLink
							end
						end
					end
					lnk = function(bFn: Handler, tFn: Handler)
						if bodyDst ~= le then bodyFn = bFn end
						afterLink = tFn
					end
					if afterPatch or (bodyDst ~= le and handlers[bodyDst] == nil) then
						pendingLinks[#pendingLinks + 1] = {
							pc = pc,
							nextDst = if bodyDst ~= le then bodyDst else nil,
							targetDst = if afterPatch then afterDst else nil,
						}
					end
				else
					local eop = ops[le]
					local nvars = if eop == OP.forgloop1 then 1 elseif eop == OP.forgloop2 then 2 else insAux[le]
					local bodyDst = resolveDest(pc + 1)
					local bodyFn: Handler = if bodyDst == le then LATCH else (handlers[bodyDst] or LATCH)
					local sState = sA + 1
					local sCtrl = sA + 2
					local sV1 = sA + 3
					local sV2 = sA + 4
					local outerLp = parentLoop[pc]
					local outerEnd = if outerLp ~= nil then loopEnd[outerLp] else nil

					local function takeExit(): any
						local ex = loopExitHandler
						if ex == nil then return nil end
						if outerLp ~= nil then
							local epc = loopExitPc
							if epc == outerEnd then
								loopExitHandler = nil
								return false
							elseif epc < outerLp or epc > (outerEnd :: number) then
								return nil
							end
						end
						loopExitHandler = nil
						return ex
					end

					if nvars == 2 then
						h = function(S: Stack): any
							errState[1] = line
							errState[2] = chunk
							for k, v in S[sA], S[sState], S[sCtrl] do
								S[sCtrl] = k
								S[sV1] = k
								S[sV2] = v
								local fn: any = bodyFn(S)
								while fn do fn = (fn :: Handler)(S) end
								if fn == nil then return takeExit() end
							end
							return afterLink
						end
					elseif nvars == 1 then
						h = function(S: Stack): any
							errState[1] = line
							errState[2] = chunk
							for k in S[sA], S[sState], S[sCtrl] do
								S[sCtrl] = k
								S[sV1] = k
								local fn: any = bodyFn(S)
								while fn do fn = (fn :: Handler)(S) end
								if fn == nil then return takeExit() end
							end
							return afterLink
						end
					else
						h = function(S: Stack): any
							errState[1] = line
							errState[2] = chunk
							local iterfn = S[sA]
							local state = S[sState]
							local ctrl = S[sCtrl]
							if type(iterfn) ~= "function" then
								local mt: any = getmetatable(iterfn)
								local iterMeta: ((any) -> ...any)? = if mt ~= nil then mt.__iter else nil
								if iterMeta ~= nil then
									iterfn, state, ctrl = iterMeta(iterfn)
								elseif mt ~= nil and mt.__call ~= nil then
								elseif type(iterfn) == "table" then
									state = iterfn
									iterfn = next
									ctrl = nil
								else
									error(`attempt to iterate over a {type(iterfn)} value`, 0)
								end
							end
							while true do
								errState[1] = line
								errState[2] = chunk
								local rets = table_pack(iterfn(state, ctrl))
								local first = rets[1]
								if first == nil then break end
								ctrl = first
								S[sCtrl] = first
								for i = 1, nvars do S[sCtrl + i] = rets[i] end
								local fn: any = bodyFn(S)
								while fn do fn = (fn :: Handler)(S) end
								if fn == nil then return takeExit() end
							end
							return afterLink
						end
					end
					lnk = function(bFn: Handler, tFn: Handler)
						if bodyDst ~= le then bodyFn = bFn end
						afterLink = tFn
					end
					if afterPatch or (bodyDst ~= le and handlers[bodyDst] == nil) then
						pendingLinks[#pendingLinks + 1] = {
							pc = pc,
							nextDst = if bodyDst ~= le then bodyDst else nil,
							targetDst = if afterPatch then afterDst else nil,
						}
					end
				end
			elseif op == OP["return"] then
				local rs: string = retShape
				if rs == "one" then
					h = function(S: Stack): any
						S[1] = S[sA]
						return nil
					end
				elseif rs == "none" then
					h = function(_S: Stack): any
						return nil
					end
				elseif rs == "two" then
					local sA1 = sA + 1
					h = function(S: Stack): any
						S[1] = S[sA]
						S[2] = S[sA1]
						return nil
					end
				else
					if b == 1 then
						h = function(S: Stack): any
							S[3] = 0
							return nil
						end
					elseif b == 2 then
						h = function(S: Stack): any
							S[1] = S[sA]
							S[3] = 1
							return nil
						end
					elseif b == 3 then
						local sA1 = sA + 1
						h = function(S: Stack): any
							S[1] = S[sA]
							S[2] = S[sA1]
							S[3] = 2
							return nil
						end
					elseif b == 0 then
						h = function(S: Stack): any
							S[1] = sA
							S[2] = (S[5] :: number) - 1
							S[3] = 3
							return nil
						end
					else
						local lastSlot = sA + b - 2
						h = function(S: Stack): any
							S[1] = sA
							S[2] = lastSlot
							S[3] = 3
							return nil
						end
					end
				end
			elseif op == OP.tailcall then
				if b == 1 then
					h = function(S: Stack): any
						errState[1] = line
						errState[2] = chunk
						if hasLocalCaptures and S[4] ~= nil then closeAllUpvalues(S) end
						S[1] = S[sA]
						S[3] = -1
						return nil
					end
				elseif b == 2 then
					local s1 = sA + 1
					h = function(S: Stack): any
						errState[1] = line
						errState[2] = chunk
						if hasLocalCaptures and S[4] ~= nil then closeAllUpvalues(S) end
						S[1] = S[sA]
						S[2] = S[s1]
						S[3] = -2
						return nil
					end
				elseif b == 3 then
					local s1, s2 = sA + 1, sA + 2
					h = function(S: Stack): any
						errState[1] = line
						errState[2] = chunk
						if hasLocalCaptures and S[4] ~= nil then closeAllUpvalues(S) end
						S[1] = S[sA]
						S[2] = S[s1]
						S[4] = S[s2]
						S[3] = -3
						return nil
					end
				elseif b == 4 then
					local s1, s2, s3 = sA + 1, sA + 2, sA + 3
					h = function(S: Stack): any
						errState[1] = line
						errState[2] = chunk
						if hasLocalCaptures and S[4] ~= nil then closeAllUpvalues(S) end
						S[1] = S[sA]
						S[2] = S[s1]
						S[4] = S[s2]
						S[6] = S[s3]
						S[3] = -4
						return nil
					end
				elseif b == 5 then
					local s1, s2, s3, s4 = sA + 1, sA + 2, sA + 3, sA + 4
					h = function(S: Stack): any
						errState[1] = line
						errState[2] = chunk
						if hasLocalCaptures and S[4] ~= nil then closeAllUpvalues(S) end
						S[1] = S[sA]
						S[2] = S[s1]
						S[4] = S[s2]
						S[6] = S[s3]
						S[7] = S[s4]
						S[3] = -5
						return nil
					end
				else
					h = function(S: Stack): any
						errState[1] = line
						errState[2] = chunk
						if hasLocalCaptures and S[4] ~= nil then closeAllUpvalues(S) end
						local lastArg = if b == 0 then (S[5] :: number) - 1 else sA + b - 1
						local rets = table_pack(S[sA](table_unpack(S, sA + 1, lastArg)))
						local n = rets.n
						if n == 0 then
							S[3] = 0
						elseif n == 1 then
							S[1] = rets[1]
							S[3] = 1
						elseif n == 2 then
							S[1] = rets[1]
							S[2] = rets[2]
							S[3] = 2
						else
							for i = 1, n do S[REG_BASE + i] = rets[i] end
							S[1] = REG_BASE + 1
							S[2] = REG_BASE + n
							S[3] = 3
						end
						return nil
					end
				end
			elseif op == OP.tailself then
				local numparams = proto.numparams
				local isvararg = proto.isvararg
				local entryFn: Handler = implicitReturn
				local tSlot = tailSlot :: number
				h = function(S: Stack): any
					local tc = (S[tSlot] :: number) + 1
					if tc > MAX_TAIL_ITERS then
						errState[1] = line
						error(`{chunk}:{line}: stack overflow`, 0)
					end
					S[tSlot] = tc
					if hasLocalCaptures and S[4] ~= nil then
						closeAllUpvalues(S)
					end
					local argc = if b == 0 then (S[5] :: number) - sA - 1 else b - 1
					if numparams == 1 then
						S[8] = if argc >= 1 then S[sA + 1] else nil
					elseif numparams == 2 then
						local v1 = if argc >= 1 then S[sA + 1] else nil
						local v2 = if argc >= 2 then S[sA + 2] else nil
						S[8] = v1
						S[9] = v2
					elseif numparams == 3 then
						local v1 = if argc >= 1 then S[sA + 1] else nil
						local v2 = if argc >= 2 then S[sA + 2] else nil
						local v3 = if argc >= 3 then S[sA + 3] else nil
						S[8] = v1
						S[9] = v2
						S[10] = v3
					elseif numparams > 3 then
						local tmp = table_create(numparams)
						for i = 1, numparams do tmp[i] = if i <= argc then S[sA + i] else nil end
						for i = 1, numparams do S[REG_BASE + i] = tmp[i] end
					end
					if isvararg then
						local nv = argc - numparams
						if nv > 0 then
							local va = table_create(nv)
							for i = 1, nv do va[i] = S[sA + numparams + i] end
							S[2] = va
							S[3] = nv
						else
							S[2] = EMPTY_VARARGS
							S[3] = 0
						end
					end
					return entryFn
				end
				lnk = function(eFn: Handler, _t: Handler) entryFn = eFn end
				pendingLinks[#pendingLinks + 1] = { pc = pc, nextDst = resolveDest(1) }
			elseif BRANCH_OPS[op] then
				local onNext, chainNext, patchNext, nextDst = classifyEdge(pc, pc + 1, srcLoop)
				local onTarget, chainTarget, patchTarget, targetDst = classifyEdge(pc, (pc + 1 + insJump[pc]), srcLoop)
				local mode = (if chainNext then 1 else 0) + (if chainTarget then 2 else 0)
				local dN = if chainNext and onNext ~= LATCH then (chainDepth[nextDst] or 0) else 0
				local dT = if chainTarget and onTarget ~= LATCH then (chainDepth[targetDst] or 0) else 0
				cDepth = (if dN > dT then dN else dT) + 1
				if op == OP.jumpif then
					h, lnk = makeBranch(mode, onNext, onTarget, function(S: Stack): boolean return S[sA] ~= nil and S[sA] ~= false end)
				elseif op == OP.jumpifnot then
					h, lnk = makeBranch(mode, onNext, onTarget, function(S: Stack): boolean return not S[sA] end)
				elseif op == OP.gettable_jlt then
					h, lnk = makeCmpBranch(op, mode, onNext, onTarget, sA, b + REG_BASE, c + REG_BASE, line, true)
				elseif op == OP.gettable_jeqk then
					h, lnk = makeCmpBranch(op, mode, onNext, onTarget, sA, b + REG_BASE, c, line, true)
				else
					local isK = op == OP.jumpifnoteqk or op == OP.jumpifnotnek or op == OP.jumpifnotltk
						or op == OP.jumpifnotlek or op == OP.jumpifnotgtk or op == OP.jumpifnotgek
						or op == OP.jumpnumifnoteqk or op == OP.jumpnumifnotnek or op == OP.jumpnumifnotltk
						or op == OP.jumpnumifnotlek or op == OP.jumpnumifnotgtk or op == OP.jumpnumifnotgek
					local isNum = op == OP.jumpnumifnoteq or op == OP.jumpnumifnotne or op == OP.jumpnumifnotlt
						or op == OP.jumpnumifnotle or op == OP.jumpnumifnotgt or op == OP.jumpnumifnotge
						or op == OP.jumpnumifnoteqk or op == OP.jumpnumifnotnek or op == OP.jumpnumifnotltk
						or op == OP.jumpnumifnotlek or op == OP.jumpnumifnotgtk or op == OP.jumpnumifnotgek
					h, lnk = makeCmpBranch(op, mode, onNext, onTarget, b + REG_BASE, if isK then 0 else c + REG_BASE, c, line, not isNum)
				end
				if patchNext or patchTarget then
					pendingLinks[#pendingLinks + 1] = {
						pc = pc,
						nextDst = if patchNext then nextDst else nil,
						targetDst = if patchTarget then targetDst else nil,
					}
				end
			elseif op == OP.addk_jump then
				local onTarget, chainTarget, patchTarget, targetDst = classifyEdge(pc, (pc + 1 + insJump[pc]), srcLoop)
				local mode = if onTarget == LATCH then 2 elseif chainTarget then 1 else 0
				if chainTarget and onTarget ~= LATCH then cDepth = (chainDepth[targetDst] or 0) + 1 end
				local sB = b + REG_BASE
				if mode == 1 then
					h = function(S: Stack): any
						errState[1] = line
						S[sA] = S[sB] + c
						return onTarget(S)
					end
				elseif mode == 2 then
					h = function(S: Stack): any
						errState[1] = line
						S[sA] = S[sB] + c
						return false
					end
				else
					local t = onTarget
					h = function(S: Stack): any
						errState[1] = line
						S[sA] = S[sB] + c
						return t
					end
					lnk = function(x: Handler, _t: Handler) t = x end
				end
				if patchTarget then
					pendingLinks[#pendingLinks + 1] = { pc = pc, nextDst = targetDst }
				end
			elseif op == OP.forprep1 or op == OP.forprep or op == OP.forgprep then
				local onTarget, chainTarget, patchTarget, targetDst = classifyEdge(pc, (pc + 1 + insJump[pc]), srcLoop)
				local mode = if onTarget == LATCH then 2 elseif chainTarget then 1 else 0
				if op == OP.forprep1 then
					local s1 = sA + 1
					h, lnk = wrapSingle(mode, onTarget, function(S: Stack)
							errState[1] = line
							local i = tonumber(S[sA])
							if i == nil then error("'for' initial value must be a number", 0) end
							local l = tonumber(S[s1])
							if l == nil then error("'for' limit must be a number", 0) end
							S[sA] = i - 1
							S[s1] = l
						end)
				elseif op == OP.forprep then
					local s1, s2 = sA + 1, sA + 2
					h, lnk = wrapSingle(mode, onTarget, function(S: Stack)
							errState[1] = line
							local i = tonumber(S[sA])
							if i == nil then error("'for' initial value must be a number", 0) end
							local l = tonumber(S[s1])
							if l == nil then error("'for' limit must be a number", 0) end
							local st = tonumber(S[s2])
							if st == nil then error("'for' step must be a number", 0) end
							S[sA] = i - st
							S[s1] = l
							S[s2] = st
						end)
				else
					local s1, s2 = sA + 1, sA + 2
					h, lnk = wrapSingle(mode, onTarget, function(S: Stack)
							errState[1] = line
							errState[2] = chunk
							local iterand = S[sA]
							if type(iterand) ~= "function" then
								local mt: any = getmetatable(iterand)
								local iterMeta: ((any) -> ...any)? = if mt ~= nil then mt.__iter else nil
								if iterMeta ~= nil then
									S[sA], S[s1], S[s2] = iterMeta(iterand)
								elseif mt ~= nil and mt.__call ~= nil then
								elseif type(iterand) == "table" then
									S[sA] = next
									S[s1] = iterand
									S[s2] = nil
								else
									error(`attempt to iterate over a {type(iterand)} value`, 0)
								end
							end
						end)
				end
				if patchTarget then pendingLinks[#pendingLinks + 1] = { pc = pc, nextDst = targetDst } end
			elseif op == OP.forloop1 or op == OP.forloop or op == OP.forgloop1 or op == OP.forgloop2 or op == OP.forgloop then
				local onNext, chainNext, patchNext, nextDst = classifyEdge(pc, pc + 1, srcLoop)
				local onTarget, chainTarget, patchTarget, targetDst = classifyEdge(pc, (pc + 1 + insJump[pc]), srcLoop)
				local mode = (if chainNext then 1 else 0) + (if chainTarget then 2 else 0)
				if op == OP.forloop1 then
					local s1, s2 = sA + 1, sA + 2
					h, lnk = makeBranch(mode, onNext, onTarget, function(S: Stack): boolean
							local idx = S[sA] + 1
							if idx <= S[s1] then
								S[sA] = idx
								S[s2] = idx
								return true
							end
							return false
						end)
				elseif op == OP.forloop then
					local s1, s2, s3 = sA + 1, sA + 2, sA + 3
					h, lnk = makeBranch(mode, onNext, onTarget, function(S: Stack): boolean
							local step = S[s2]
							local idx = S[sA] + step
							if (if step >= 0 then idx <= S[s1] else idx >= S[s1]) then
								S[sA] = idx
								S[s3] = idx
								return true
							end
							return false
						end)
				elseif op == OP.forgloop1 then
					local s1, s2, s3 = sA + 1, sA + 2, sA + 3
					h, lnk = makeBranch(mode, onNext, onTarget, function(S: Stack): boolean
							errState[1] = line
							errState[2] = chunk
							local v1 = S[sA](S[s1], S[s2])
							if v1 ~= nil then
								S[s2] = v1
								S[s3] = v1
								return true
							end
							return false
						end)
				elseif op == OP.forgloop2 then
					local s1, s2, s3, s4 = sA + 1, sA + 2, sA + 3, sA + 4
					h, lnk = makeBranch(mode, onNext, onTarget, function(S: Stack): boolean
							errState[1] = line
							errState[2] = chunk
							local v1, v2 = S[sA](S[s1], S[s2])
							if v1 ~= nil then
								S[s2] = v1
								S[s3] = v1
								S[s4] = v2
								return true
							end
							return false
						end)
				else
					local s1, s2 = sA + 1, sA + 2
					local nv = aux
					h, lnk = makeBranch(mode, onNext, onTarget, function(S: Stack): boolean
							errState[1] = line
							errState[2] = chunk
							local rets = table_pack(S[sA](S[s1], S[s2]))
							local v1 = rets[1]
							if v1 ~= nil then
								S[s2] = v1
								for i = 1, nv do S[s2 + i] = rets[i] end
								return true
							end
							return false
						end)
				end
				if patchNext or patchTarget then
					pendingLinks[#pendingLinks + 1] = {
						pc = pc,
						nextDst = if patchNext then nextDst else nil,
						targetDst = if patchTarget then targetDst else nil,
					}
				end
			else
				local onNext, canChain, needsPatch, nextDst = classifyEdge(pc, pc + 1, srcLoop)
				local mode = if onNext == LATCH then 2 elseif canChain then 1 else 0
				if canChain and onNext ~= LATCH then cDepth = (chainDepth[nextDst] or 0) + 1 end

				if op == OP.move then
					local sB = b + REG_BASE
					if mode == 1 then
						h = function(S: Stack): any
							S[sA] = S[sB]
							return onNext(S)
						end
					elseif mode == 2 then
						h = function(S: Stack): any
							S[sA] = S[sB]
							return false
						end
					else
						local n = onNext
						h = function(S: Stack): any
							S[sA] = S[sB]
							return n
						end
						lnk = function(x: Handler, _t: Handler) n = x end
					end
				elseif op == OP.loadn then
					if mode == 1 then
						h = function(S: Stack): any
							S[sA] = c
							return onNext(S)
						end
					elseif mode == 2 then
						h = function(S: Stack): any
							S[sA] = c
							return false
						end
					else
						local n = onNext
						h = function(S: Stack): any
							S[sA] = c
							return n
						end
						lnk = function(x: Handler, _t: Handler) n = x end
					end
				elseif op == OP.move2 then
					local sB, sC, sX = b + REG_BASE, c + REG_BASE, aux + REG_BASE
					if mode == 1 then
						h = function(S: Stack): any
							S[sA] = S[sB]
							S[sC] = S[sX]
							return onNext(S)
						end
					elseif mode == 2 then
						h = function(S: Stack): any
							S[sA] = S[sB]
							S[sC] = S[sX]
							return false
						end
					else
						local n = onNext
						h = function(S: Stack): any
							S[sA] = S[sB]
							S[sC] = S[sX]
							return n
						end
						lnk = function(x: Handler, _t: Handler) n = x end
					end
				elseif op == OP.move3 then
					local sA1, sA2, sB, sC, sX = sA + 1, sA + 2, b + REG_BASE, c + REG_BASE, aux + REG_BASE
					if mode == 1 then
						h = function(S: Stack): any
							S[sA] = S[sB]
							S[sA1] = S[sC]
							S[sA2] = S[sX]
							return onNext(S)
						end
					elseif mode == 2 then
						h = function(S: Stack): any
							S[sA] = S[sB]
							S[sA1] = S[sC]
							S[sA2] = S[sX]
							return false
						end
					else
						local n = onNext
						h = function(S: Stack): any
							S[sA] = S[sB]
							S[sA1] = S[sC]
							S[sA2] = S[sX]
							return n
						end
						lnk = function(x: Handler, _t: Handler) n = x end
					end
				elseif op == OP.loadv2 then
					local sC = c + REG_BASE
					if mode == 1 then
						h = function(S: Stack): any
							S[sA] = b
							S[sC] = aux
							return onNext(S)
						end
					elseif mode == 2 then
						h = function(S: Stack): any
							S[sA] = b
							S[sC] = aux
							return false
						end
					else
						local n = onNext
						h = function(S: Stack): any
							S[sA] = b
							S[sC] = aux
							return n
						end
						lnk = function(x: Handler, _t: Handler) n = x end
					end
				elseif op == OP.add or op == OP.addnum then
					local sB, sC = b + REG_BASE, c + REG_BASE
					local tl = op == OP.add
					if mode == 1 then
						h = function(S: Stack): any
							if tl then errState[1] = line end
							S[sA] = S[sB] + S[sC]
							return onNext(S)
						end
					elseif mode == 2 then
						h = function(S: Stack): any
							if tl then errState[1] = line end
							S[sA] = S[sB] + S[sC]
							return false
						end
					else
						local n = onNext
						h = function(S: Stack): any
							if tl then errState[1] = line end
							S[sA] = S[sB] + S[sC]
							return n
						end
						lnk = function(x: Handler, _t: Handler) n = x end
					end
				elseif op == OP.sub or op == OP.subnum then
					local sB, sC = b + REG_BASE, c + REG_BASE
					local tl = op == OP.sub
					if mode == 1 then
						h = function(S: Stack): any
							if tl then errState[1] = line end
							S[sA] = S[sB] - S[sC]
							return onNext(S)
						end
					elseif mode == 2 then
						h = function(S: Stack): any
							if tl then errState[1] = line end
							S[sA] = S[sB] - S[sC]
							return false
						end
					else
						local n = onNext
						h = function(S: Stack): any
							if tl then errState[1] = line end
							S[sA] = S[sB] - S[sC]
							return n
						end
						lnk = function(x: Handler, _t: Handler) n = x end
					end
				elseif op == OP.mul or op == OP.mulnum then
					local sB, sC = b + REG_BASE, c + REG_BASE
					local tl = op == OP.mul
					if mode == 1 then
						h = function(S: Stack): any
							if tl then errState[1] = line end
							S[sA] = S[sB] * S[sC]
							return onNext(S)
						end
					elseif mode == 2 then
						h = function(S: Stack): any
							if tl then errState[1] = line end
							S[sA] = S[sB] * S[sC]
							return false
						end
					else
						local n = onNext
						h = function(S: Stack): any
							if tl then errState[1] = line end
							S[sA] = S[sB] * S[sC]
							return n
						end
						lnk = function(x: Handler, _t: Handler) n = x end
					end
				elseif op == OP.div or op == OP.divnum then
					local sB, sC = b + REG_BASE, c + REG_BASE
					local tl = op == OP.div
					if mode == 1 then
						h = function(S: Stack): any
							if tl then errState[1] = line end
							S[sA] = S[sB] / S[sC]
							return onNext(S)
						end
					elseif mode == 2 then
						h = function(S: Stack): any
							if tl then errState[1] = line end
							S[sA] = S[sB] / S[sC]
							return false
						end
					else
						local n = onNext
						h = function(S: Stack): any
							if tl then errState[1] = line end
							S[sA] = S[sB] / S[sC]
							return n
						end
						lnk = function(x: Handler, _t: Handler) n = x end
					end
				elseif op == OP.idiv or op == OP.idivnum then
					local sB, sC = b + REG_BASE, c + REG_BASE
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
						errState[1] = line
						S[sA] = S[sB] // S[sC]
					end)
				elseif op == OP.mod or op == OP.modnum then
					local sB, sC = b + REG_BASE, c + REG_BASE
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
						errState[1] = line
						S[sA] = S[sB] % S[sC]
					end)
				elseif op == OP.pow or op == OP.pownum then
					local sB, sC = b + REG_BASE, c + REG_BASE
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
						errState[1] = line
						S[sA] = S[sB] ^ S[sC]
					end)
				elseif op == OP.addk or op == OP.addnumk then
					local sB = b + REG_BASE
					local tl = op == OP.addk
					if mode == 1 then
						h = function(S: Stack): any
							if tl then errState[1] = line end
							S[sA] = S[sB] + c
							return onNext(S)
						end
					elseif mode == 2 then
						h = function(S: Stack): any
							if tl then errState[1] = line end
							S[sA] = S[sB] + c
							return false
						end
					else
						local n = onNext
						h = function(S: Stack): any
							if tl then errState[1] = line end
							S[sA] = S[sB] + c
							return n
						end
						lnk = function(x: Handler, _t: Handler) n = x end
					end
				elseif op == OP.subk or op == OP.subnumk then
					local sB = b + REG_BASE
					local tl = op == OP.subk
					if mode == 1 then
						h = function(S: Stack): any
							if tl then errState[1] = line end
							S[sA] = S[sB] - c
							return onNext(S)
						end
					elseif mode == 2 then
						h = function(S: Stack): any
							if tl then errState[1] = line end
							S[sA] = S[sB] - c
							return false
						end
					else
						local n = onNext
						h = function(S: Stack): any
							if tl then errState[1] = line end
							S[sA] = S[sB] - c
							return n
						end
						lnk = function(x: Handler, _t: Handler) n = x end
					end
				elseif op == OP.mulk or op == OP.mulnumk then
					local sB = b + REG_BASE
					local tl = op == OP.mulk
					if mode == 1 then
						h = function(S: Stack): any
							if tl then errState[1] = line end
							S[sA] = S[sB] * c
							return onNext(S)
						end
					elseif mode == 2 then
						h = function(S: Stack): any
							if tl then errState[1] = line end
							S[sA] = S[sB] * c
							return false
						end
					else
						local n = onNext
						h = function(S: Stack): any
							if tl then errState[1] = line end
							S[sA] = S[sB] * c
							return n
						end
						lnk = function(x: Handler, _t: Handler) n = x end
					end
				elseif op == OP.divk or op == OP.divnumk then
					local sB = b + REG_BASE
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
						errState[1] = line
						S[sA] = S[sB] / c
					end)
				elseif op == OP.idivk or op == OP.idivnumk then
					local sB = b + REG_BASE
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
						errState[1] = line
						S[sA] = S[sB] // c
					end)
				elseif op == OP.modk or op == OP.modnumk then
					local sB = b + REG_BASE
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
						errState[1] = line
						S[sA] = S[sB] % c
					end)
				elseif op == OP.powk or op == OP.pownumk then
					local sB = b + REG_BASE
					if c == 2 then
						h, lnk = wrapSingle(mode, onNext, function(S: Stack)
							errState[1] = line
							local v = S[sB]
							S[sA] = v * v
						end)
					else
						h, lnk = wrapSingle(mode, onNext, function(S: Stack)
							errState[1] = line
							S[sA] = S[sB] ^ c
						end)
					end
				elseif op == OP.subrk then
					local sC = c + REG_BASE
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
						errState[1] = line
						S[sA] = b - S[sC]
					end)
				elseif op == OP.divrk then
					local sC = c + REG_BASE
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
						errState[1] = line
						S[sA] = b / S[sC]
					end)
				elseif op == OP.neg then
					local sB = b + REG_BASE
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
						errState[1] = line
						S[sA] = -S[sB]
					end)
				elseif op == OP["not"] then
					local sB = b + REG_BASE
					if mode == 1 then
						h = function(S: Stack): any
							S[sA] = not S[sB]
							return onNext(S)
						end
					elseif mode == 2 then
						h = function(S: Stack): any
							S[sA] = not S[sB]
							return false
						end
					else
						local n = onNext
						h = function(S: Stack): any
							S[sA] = not S[sB]
							return n
						end
						lnk = function(x: Handler, _t: Handler) n = x end
					end
				elseif op == OP.len then
					local sB = b + REG_BASE
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
						errState[1] = line
						S[sA] = #S[sB]
					end)
				elseif op == OP.eq or op == OP.eqnum then
					local sB, sC = b + REG_BASE, c + REG_BASE
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
						errState[1] = line
						S[sA] = S[sB] == S[sC]
					end)
				elseif op == OP.ne or op == OP.nenum then
					local sB, sC = b + REG_BASE, c + REG_BASE
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
						errState[1] = line
						S[sA] = S[sB] ~= S[sC]
					end)
				elseif op == OP.lt or op == OP.ltnum then
					local sB, sC = b + REG_BASE, c + REG_BASE
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
						errState[1] = line
						S[sA] = S[sB] < S[sC]
					end)
				elseif op == OP.le or op == OP.lenum then
					local sB, sC = b + REG_BASE, c + REG_BASE
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
						errState[1] = line
						S[sA] = S[sB] <= S[sC]
					end)
				elseif op == OP.gt or op == OP.gtnum then
					local sB, sC = b + REG_BASE, c + REG_BASE
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
						errState[1] = line
						S[sA] = S[sB] > S[sC]
					end)
				elseif op == OP.ge or op == OP.genum then
					local sB, sC = b + REG_BASE, c + REG_BASE
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
						errState[1] = line
						S[sA] = S[sB] >= S[sC]
					end)
				elseif op == OP.gettable then
					local sB, sC = b + REG_BASE, c + REG_BASE
					if mode == 1 then
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB][S[sC]]
							return onNext(S)
						end
					elseif mode == 2 then
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB][S[sC]]
							return false
						end
					else
						local n = onNext
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB][S[sC]]
							return n
						end
						lnk = function(x: Handler, _t: Handler) n = x end
					end
				elseif op == OP.settable then
					local sB, sC = b + REG_BASE, c + REG_BASE
					if mode == 1 then
						h = function(S: Stack): any
							errState[1] = line
							S[sB][S[sC]] = S[sA]
							return onNext(S)
						end
					elseif mode == 2 then
						h = function(S: Stack): any
							errState[1] = line
							S[sB][S[sC]] = S[sA]
							return false
						end
					else
						local n = onNext
						h = function(S: Stack): any
							errState[1] = line
							S[sB][S[sC]] = S[sA]
							return n
						end
						lnk = function(x: Handler, _t: Handler) n = x end
					end
				elseif op == OP.gettablek or op == OP.gettablen then
					local sB = b + REG_BASE
					if mode == 1 then
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB][c]
							return onNext(S)
						end
					elseif mode == 2 then
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB][c]
							return false
						end
					else
						local n = onNext
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB][c]
							return n
						end
						lnk = function(x: Handler, _t: Handler) n = x end
					end
				elseif op == OP.settablek or op == OP.settablen then
					local sB = b + REG_BASE
					if mode == 1 then
						h = function(S: Stack): any
							errState[1] = line
							S[sB][c] = S[sA]
							return onNext(S)
						end
					elseif mode == 2 then
						h = function(S: Stack): any
							errState[1] = line
							S[sB][c] = S[sA]
							return false
						end
					else
						local n = onNext
						h = function(S: Stack): any
							errState[1] = line
							S[sB][c] = S[sA]
							return n
						end
						lnk = function(x: Handler, _t: Handler) n = x end
					end
				elseif op == OP.newtable then
					if b == 0 then
						h, lnk = wrapSingle(mode, onNext, function(S: Stack)
							S[sA] = {}
						end)
					else
						h, lnk = wrapSingle(mode, onNext, function(S: Stack)
							S[sA] = table_create(b)
						end)
					end
				elseif op == OP.duptable then
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
						S[sA] = table_clone(aux)
					end)
				elseif op == OP.setlist then
					local sB = b + REG_BASE
					if c == 0 then
						h, lnk = wrapSingle(mode, onNext, function(S: Stack)
								errState[1] = line
								local list = S[sA]
								local n = (S[5] :: number) - sB
								for i = 0, n - 1 do list[aux + i] = S[sB + i] end
							end)
					elseif c == 2 and aux == 1 then
						h, lnk = wrapSingle(mode, onNext, function(S: Stack)
							S[sA][1] = S[sB]
						end)
					elseif c == 3 and aux == 1 then
						local sB1 = sB + 1
						h, lnk = wrapSingle(mode, onNext, function(S: Stack)
							local l = S[sA]
							l[1] = S[sB]
							l[2] = S[sB1]
						end)
					elseif c == 4 and aux == 1 then
						local sB1, sB2 = sB + 1, sB + 2
						h, lnk = wrapSingle(mode, onNext, function(S: Stack)
							local l = S[sA]
							l[1] = S[sB]
							l[2] = S[sB1]
							l[3] = S[sB2]
						end)
					else
						local cnt = c - 1
						h, lnk = wrapSingle(mode, onNext, function(S: Stack)
								errState[1] = line
								local list = S[sA]
								for i = 0, cnt - 1 do list[aux + i] = S[sB + i] end
							end)
					end
				elseif op == OP.self then
					local sB = b + REG_BASE
					local sA1 = sA + 1
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
						errState[1] = line
						local o = S[sB]
						S[sA1] = o
						S[sA] = o[c]
					end)
				elseif op == OP.getupval then
					if mode == 1 then
						h = function(S: Stack): any
							local uv = S[1][b]
							S[sA] = uv[1][uv[2]]
							return onNext(S)
						end
					elseif mode == 2 then
						h = function(S: Stack): any
							local uv = S[1][b]
							S[sA] = uv[1][uv[2]]
							return false
						end
					else
						local n = onNext
						h = function(S: Stack): any
							local uv = S[1][b]
							S[sA] = uv[1][uv[2]]
							return n
						end
						lnk = function(x: Handler, _t: Handler) n = x end
					end
				elseif op == OP.setupval then
					if mode == 1 then
						h = function(S: Stack): any
							local uv = S[1][b]
							uv[1][uv[2]] = S[sA]
							return onNext(S)
						end
					elseif mode == 2 then
						h = function(S: Stack): any
							local uv = S[1][b]
							uv[1][uv[2]] = S[sA]
							return false
						end
					else
						local n = onNext
						h = function(S: Stack): any
							local uv = S[1][b]
							uv[1][uv[2]] = S[sA]
							return n
						end
						lnk = function(x: Handler, _t: Handler) n = x end
					end
				elseif op == OP.closeupvals then
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
							local pending: { [number]: Upval }? = S[4]
							if pending ~= nil then
								for slot, uv in pending do
									if slot >= sA then
										closeUpvalue(uv)
										pending[slot] = nil
									end
								end
							end
						end)
				elseif op == OP.getglobal then
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
						errState[1] = line
						S[sA] = S[6][1][c]
					end)
				elseif op == OP.getglobalreuse then
					local sB = b + REG_BASE
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
							errState[1] = line
							local curEnv = S[6][1]
							if curEnv == env and getmetatable(curEnv) == nil then S[sA] = S[sB] else S[sA] = curEnv[aux] end
						end)
				elseif op == OP.setglobal then
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
						errState[1] = line
						S[6][1][c] = S[sA]
					end)
				elseif op == OP.getimport then
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
						errState[1] = line
						S[sA] = S[6][1][b][c]
					end)
				elseif op == OP.getimport3 then
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
						errState[1] = line
						S[sA] = S[6][1][b][c][aux]
					end)
				elseif op == OP.getimport_call1 then
					local sC = c + REG_BASE
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
						errState[1] = line
						errState[2] = chunk
						S[sA] = S[6][1][b][aux](S[sC])
					end)
				elseif op == OP.getimport_call2 then
					local s1, s2 = sA + 1, sA + 2
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
						errState[1] = line
						errState[2] = chunk
						S[sA] = S[6][1][b][c](S[s1], S[s2])
					end)
				elseif op == OP.call or op == OP.callinternal then
					h, lnk = makeCallHandler(mode, onNext, sA, b, c, line, chunk, false)
				elseif op == OP.callself then
					h, lnk = makeCallHandler(mode, onNext, sA, b, c, line, chunk, true)
				elseif op == OP.callnative0 then
					h, lnk = makeCallHandler(mode, onNext, sA, 1, c, line, chunk, false)
				elseif op == OP.callnative1 then
					h, lnk = makeCallHandler(mode, onNext, sA, 2, c, line, chunk, false)
				elseif op == OP.callnative2 then
					h, lnk = makeCallHandler(mode, onNext, sA, 3, c, line, chunk, false)
				elseif op == OP.callnative3 then
					h, lnk = makeCallHandler(mode, onNext, sA, 4, c, line, chunk, false)
				elseif op == OP.subk_callself1 then
					local sB = b + REG_BASE
					local s1 = sA + 1
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
						errState[1] = line
						errState[2] = chunk
						local arg = S[sB] - c
						S[s1] = arg
						S[sA] = S[7](arg)
					end)
				elseif op == OP.closure then
					local childId = c
					local childProto = module.protos[childId]
					local nup = childProto.numupvals
					local upDescs = childProto.upvals
					if nup == 0 then
						h, lnk = wrapSingle(mode, onNext, function(S: Stack)
							local childCell: EnvCell = if usesFenv then { S[6][1] } else S[6]
							S[sA] = compiled[childId](NO_UPVALS, childCell)
						end)
					else
						h, lnk = wrapSingle(mode, onNext, function(S: Stack)
							local inherited = S[1]
							local cu: { Upval } = table_create(nup) :: { Upval }
							for i = 1, nup do
								local d = upDescs[i]
								if d.kind == 0 then
									cu[i] = captureSlot(S, d.index + REG_BASE)
								else
									cu[i] = inherited[d.index + 1]
								end
							end
							local childCell: EnvCell = if usesFenv then { S[6][1] } else S[6]
							S[sA] = compiled[childId](cu, childCell)
						end)
					end
				elseif op == OP.concat then
					local sFirst = b + REG_BASE
					local sLast = c + REG_BASE
					local span = c - b
					if span == 1 then
						local s2 = sFirst + 1
						h, lnk = wrapSingle(mode, onNext, function(S: Stack)
							errState[1] = line
							S[sA] = S[sFirst] .. S[s2]
						end)
					elseif span == 2 then
						local s2, s3 = sFirst + 1, sFirst + 2
						h, lnk = wrapSingle(mode, onNext, function(S: Stack)
							errState[1] = line
							S[sA] = S[sFirst] .. S[s2] .. S[s3]
						end)
					elseif span == 3 then
						local s2, s3, s4 = sFirst + 1, sFirst + 2, sFirst + 3
						h, lnk = wrapSingle(mode, onNext, function(S: Stack)
							errState[1] = line
							S[sA] = S[sFirst] .. S[s2] .. S[s3] .. S[s4]
						end)
					else
						h, lnk = wrapSingle(mode, onNext, function(S: Stack)
								errState[1] = line
								local acc = S[sLast]
								for i = sLast - 1, sFirst, -1 do acc = S[i] .. acc end
								S[sA] = acc
							end)
					end
				elseif op == OP.newvararg then
					if b == 0 then
						h, lnk = wrapSingle(mode, onNext, function(S: Stack)
								local va = S[2]
								local nv: number = S[3]
								for i = 1, nv do S[sA + i - 1] = va[i] end
								S[5] = sA + nv
							end)
					else
						local want = b - 1
						h, lnk = wrapSingle(mode, onNext, function(S: Stack)
								local va = S[2]
								for i = 1, want do S[sA + i - 1] = va[i] end
							end)
					end
				elseif op == OP.muladd then
					local sB, sC, sX = b + REG_BASE, c + REG_BASE, aux + REG_BASE
					if mode == 1 then
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sX] + S[sB] * S[sC]
							return onNext(S)
						end
					elseif mode == 2 then
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sX] + S[sB] * S[sC]
							return false
						end
					else
						local n = onNext
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sX] + S[sB] * S[sC]
							return n
						end
						lnk = function(x: Handler, _t: Handler) n = x end
					end
				elseif op == OP.mulsub then
					local sB, sC, sX = b + REG_BASE, c + REG_BASE, aux + REG_BASE
					if mode == 1 then
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sX] - S[sB] * S[sC]
							return onNext(S)
						end
					elseif mode == 2 then
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sX] - S[sB] * S[sC]
							return false
						end
					else
						local n = onNext
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sX] - S[sB] * S[sC]
							return n
						end
						lnk = function(x: Handler, _t: Handler) n = x end
					end
				elseif op == OP.muladdnumk then
					local sB = b + REG_BASE
					if mode == 1 then
						h = function(S: Stack): any
							S[sA] = S[sA] + S[sB] * c
							return onNext(S)
						end
					elseif mode == 2 then
						h = function(S: Stack): any
							S[sA] = S[sA] + S[sB] * c
							return false
						end
					else
						local n = onNext
						h = function(S: Stack): any
							S[sA] = S[sA] + S[sB] * c
							return n
						end
						lnk = function(x: Handler, _t: Handler) n = x end
					end
				elseif op == OP.muladdk then
					local sB, sC = b + REG_BASE, c + REG_BASE
					if mode == 1 then
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB] * aux + S[sC]
							return onNext(S)
						end
					elseif mode == 2 then
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB] * aux + S[sC]
							return false
						end
					else
						local n = onNext
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB] * aux + S[sC]
							return n
						end
						lnk = function(x: Handler, _t: Handler) n = x end
					end
				elseif op == OP.mulk_addk then
					local sB = b + REG_BASE
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
						errState[1] = line
						S[sA] = S[sB] * c + aux
					end)
				elseif op == OP.add3 then
					local sB, sC, sX = b + REG_BASE, c + REG_BASE, aux + REG_BASE
					if mode == 1 then
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB] + S[sC] + S[sX]
							return onNext(S)
						end
					elseif mode == 2 then
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB] + S[sC] + S[sX]
							return false
						end
					else
						local n = onNext
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB] + S[sC] + S[sX]
							return n
						end
						lnk = function(x: Handler, _t: Handler) n = x end
					end
				elseif op == OP.mul3 then
					local sB, sC, sX = b + REG_BASE, c + REG_BASE, aux + REG_BASE
					if mode == 1 then
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB] * S[sC] * S[sX]
							return onNext(S)
						end
					elseif mode == 2 then
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB] * S[sC] * S[sX]
							return false
						end
					else
						local n = onNext
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB] * S[sC] * S[sX]
							return n
						end
						lnk = function(x: Handler, _t: Handler) n = x end
					end
				elseif op == OP.gettable2 then
					local sB, sC, sX = b + REG_BASE, c + REG_BASE, aux + REG_BASE
					if mode == 1 then
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB][S[sC]][S[sX]]
							return onNext(S)
						end
					elseif mode == 2 then
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB][S[sC]][S[sX]]
							return false
						end
					else
						local n = onNext
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB][S[sC]][S[sX]]
							return n
						end
						lnk = function(x: Handler, _t: Handler) n = x end
					end
				elseif op == OP.gettablek2 then
					local sB = b + REG_BASE
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
						errState[1] = line
						S[sA] = S[sB][c][aux]
					end)
				elseif op == OP.addk_gettable then
					local sB, sC = b + REG_BASE, c + REG_BASE
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
						errState[1] = line
						S[sA] = S[sB][S[sC] + aux]
					end)
				elseif op == OP.gettable_settable then
					local sB, sC, sX = b + REG_BASE, c + REG_BASE, aux + REG_BASE
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
						errState[1] = line
						S[sA][S[sB]] = S[sC][S[sX]]
					end)
				elseif op == OP.getupval_gettablek then
					if mode == 1 then
						h = function(S: Stack): any
							errState[1] = line
							local uv = S[1][b]
							S[sA] = uv[1][uv[2]][c]
							return onNext(S)
						end
					elseif mode == 2 then
						h = function(S: Stack): any
							errState[1] = line
							local uv = S[1][b]
							S[sA] = uv[1][uv[2]][c]
							return false
						end
					else
						local n = onNext
						h = function(S: Stack): any
							errState[1] = line
							local uv = S[1][b]
							S[sA] = uv[1][uv[2]][c]
							return n
						end
						lnk = function(x: Handler, _t: Handler) n = x end
					end
				elseif op == OP.getupval_move then
					local sC, sX = c + REG_BASE, aux + REG_BASE
					if mode == 1 then
						h = function(S: Stack): any
							local uv = S[1][b]
							S[sA] = uv[1][uv[2]]
							S[sC] = S[sX]
							return onNext(S)
						end
					elseif mode == 2 then
						h = function(S: Stack): any
							local uv = S[1][b]
							S[sA] = uv[1][uv[2]]
							S[sC] = S[sX]
							return false
						end
					else
						local n = onNext
						h = function(S: Stack): any
							local uv = S[1][b]
							S[sA] = uv[1][uv[2]]
							S[sC] = S[sX]
							return n
						end
						lnk = function(x: Handler, _t: Handler) n = x end
					end
				elseif op == OP.getupval_move2 then
					local sA1, sA2, sC, sX = sA + 1, sA + 2, c + REG_BASE, aux + REG_BASE
					if mode == 1 then
						h = function(S: Stack): any
							local uv = S[1][b]
							S[sA] = uv[1][uv[2]]
							S[sA1] = S[sC]
							S[sA2] = S[sX]
							return onNext(S)
						end
					elseif mode == 2 then
						h = function(S: Stack): any
							local uv = S[1][b]
							S[sA] = uv[1][uv[2]]
							S[sA1] = S[sC]
							S[sA2] = S[sX]
							return false
						end
					else
						local n = onNext
						h = function(S: Stack): any
							local uv = S[1][b]
							S[sA] = uv[1][uv[2]]
							S[sA1] = S[sC]
							S[sA2] = S[sX]
							return n
						end
						lnk = function(x: Handler, _t: Handler) n = x end
					end
				elseif op == OP.getupval_move_load then
					local sA1, sA2, sC = sA + 1, sA + 2, c + REG_BASE
					if mode == 1 then
						h = function(S: Stack): any
							local uv = S[1][b]
							S[sA] = uv[1][uv[2]]
							S[sA1] = S[sC]
							S[sA2] = aux
							return onNext(S)
						end
					elseif mode == 2 then
						h = function(S: Stack): any
							local uv = S[1][b]
							S[sA] = uv[1][uv[2]]
							S[sA1] = S[sC]
							S[sA2] = aux
							return false
						end
					else
						local n = onNext
						h = function(S: Stack): any
							local uv = S[1][b]
							S[sA] = uv[1][uv[2]]
							S[sA1] = S[sC]
							S[sA2] = aux
							return n
						end
						lnk = function(x: Handler, _t: Handler) n = x end
					end
				elseif op == OP.add_gettable then
					local sB, sC, sX = b + REG_BASE, c + REG_BASE, aux + REG_BASE
					if mode == 1 then
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB] + S[sC][S[sX]]
							return onNext(S)
						end
					elseif mode == 2 then
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB] + S[sC][S[sX]]
							return false
						end
					else
						local n = onNext
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB] + S[sC][S[sX]]
							return n
						end
						lnk = function(x: Handler, _t: Handler) n = x end
					end
				elseif op == OP.mul_gettable then
					local sB, sC, sX = b + REG_BASE, c + REG_BASE, aux + REG_BASE
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
						errState[1] = line
						S[sA] = S[sB] * S[sC][S[sX]]
					end)
				elseif op == OP.add_gettablek then
					local sB, sC = b + REG_BASE, c + REG_BASE
					if mode == 1 then
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB] + S[sC][aux]
							return onNext(S)
						end
					elseif mode == 2 then
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB] + S[sC][aux]
							return false
						end
					else
						local n = onNext
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB] + S[sC][aux]
							return n
						end
						lnk = function(x: Handler, _t: Handler) n = x end
					end
				elseif op == OP.sub_gettablek then
					local sB, sC = b + REG_BASE, c + REG_BASE
					if mode == 1 then
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB] - S[sC][aux]
							return onNext(S)
						end
					elseif mode == 2 then
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB] - S[sC][aux]
							return false
						end
					else
						local n = onNext
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB] - S[sC][aux]
							return n
						end
						lnk = function(x: Handler, _t: Handler) n = x end
					end
				elseif op == OP.mul_gettablek then
					local sB, sC = b + REG_BASE, c + REG_BASE
					if mode == 1 then
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB] * S[sC][aux]
							return onNext(S)
						end
					elseif mode == 2 then
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB] * S[sC][aux]
							return false
						end
					else
						local n = onNext
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB] * S[sC][aux]
							return n
						end
						lnk = function(x: Handler, _t: Handler) n = x end
					end
				elseif op == OP.gettablek_mul then
					local sB, sC = b + REG_BASE, c + REG_BASE
					if mode == 1 then
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB][aux] * S[sC]
							return onNext(S)
						end
					elseif mode == 2 then
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB][aux] * S[sC]
							return false
						end
					else
						local n = onNext
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB][aux] * S[sC]
							return n
						end
						lnk = function(x: Handler, _t: Handler) n = x end
					end
				elseif op == OP.add_settablek then
					local sB, sC = b + REG_BASE, c + REG_BASE
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
						errState[1] = line
						S[sA][aux] = S[sB] + S[sC]
					end)
				elseif op == OP.add_gettable2 then
					local sB, sC, sX = b + REG_BASE, c + REG_BASE, aux + REG_BASE
					if mode == 1 then
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sA] + S[sB][S[sC]][S[sX]]
							return onNext(S)
						end
					elseif mode == 2 then
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sA] + S[sB][S[sC]][S[sX]]
							return false
						end
					else
						local n = onNext
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sA] + S[sB][S[sC]][S[sX]]
							return n
						end
						lnk = function(x: Handler, _t: Handler) n = x end
					end
				elseif op == OP.mul_gettablek2 then
					local sB, sC = b + REG_BASE, c + REG_BASE
					if mode == 1 then
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB][aux] * S[sC][aux]
							return onNext(S)
						end
					elseif mode == 2 then
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB][aux] * S[sC][aux]
							return false
						end
					else
						local n = onNext
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB][aux] * S[sC][aux]
							return n
						end
						lnk = function(x: Handler, _t: Handler) n = x end
					end
				elseif op == OP.sub_gettablek2 then
					local sB, sC = b + REG_BASE, c + REG_BASE
					if mode == 1 then
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB][aux] - S[sC][aux]
							return onNext(S)
						end
					elseif mode == 2 then
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB][aux] - S[sC][aux]
							return false
						end
					else
						local n = onNext
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB][aux] - S[sC][aux]
							return n
						end
						lnk = function(x: Handler, _t: Handler) n = x end
					end
				elseif op == OP.add_gettablek2 then
					local sB, sC = b + REG_BASE, c + REG_BASE
					if mode == 1 then
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB][aux] + S[sC][aux]
							return onNext(S)
						end
					elseif mode == 2 then
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB][aux] + S[sC][aux]
							return false
						end
					else
						local n = onNext
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB][aux] + S[sC][aux]
							return n
						end
						lnk = function(x: Handler, _t: Handler) n = x end
					end
				elseif op == OP.mulsub_settable then
					local sB, sC, sX = b + REG_BASE, c + REG_BASE, aux + REG_BASE
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
						errState[1] = line
						local t, idx = S[sA], S[sB]
						t[idx] = t[idx] - S[sC] * S[sX][idx]
					end)
				elseif op == OP.mul_settable then
					local sB, sC, sX = b + REG_BASE, c + REG_BASE, aux + REG_BASE
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
						errState[1] = line
						S[sA][S[sB]] = S[sC] * S[sX]
					end)
				elseif op == OP.sub_settable then
					local sB, sC, sX = b + REG_BASE, c + REG_BASE, aux + REG_BASE
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
						errState[1] = line
						S[sA][S[sB]] = S[sC] - S[sX]
					end)
				elseif op == OP.subk_move then
					local sB, sC, sA1 = b + REG_BASE, c + REG_BASE, sA + 1
					if mode == 1 then
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB] - aux
							S[sA1] = S[sC]
							return onNext(S)
						end
					elseif mode == 2 then
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB] - aux
							S[sA1] = S[sC]
							return false
						end
					else
						local n = onNext
						h = function(S: Stack): any
							errState[1] = line
							S[sA] = S[sB] - aux
							S[sA1] = S[sC]
							return n
						end
						lnk = function(x: Handler, _t: Handler) n = x end
					end
				elseif op == OP.gettablek_pair then
					local sB, sA1 = b + REG_BASE, sA + 1
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
						errState[1] = line
						local t = S[sB]
						S[sA] = t[c]
						S[sA1] = t[aux]
					end)
				elseif op == OP.fastcall1 then
					local sB = b + REG_BASE
					if stdlibClean then
						local maker = FAST1[c]
						if maker ~= nil then
							h, lnk = maker(mode, onNext, sA, sB)
						else
							local fn = BUILTIN_FN[c]
							h, lnk = wrapSingle(mode, onNext, function(S: Stack)
								S[sA] = fn(S[sB])
							end)
						end
					else
						local bid = c
						h, lnk = wrapSingle(mode, onNext, function(S: Stack)
							errState[1] = line
							errState[2] = chunk
							S[sA] = lookupEnvBuiltin(S[6][1], bid)(S[sB])
						end)
					end
				elseif op == OP.fastcall2 then
					local sB, sC = b + REG_BASE, c + REG_BASE
					if stdlibClean then
						local maker = FAST2[aux]
						if maker ~= nil then
							h, lnk = maker(mode, onNext, sA, sB, sC)
						else
							local fn = BUILTIN_FN[aux]
							h, lnk = wrapSingle(mode, onNext, function(S: Stack)
								S[sA] = fn(S[sB], S[sC])
							end)
						end
					else
						local bid = aux
						h, lnk = wrapSingle(mode, onNext, function(S: Stack)
							errState[1] = line
							errState[2] = chunk
							S[sA] = lookupEnvBuiltin(S[6][1], bid)(S[sB], S[sC])
						end)
					end
				elseif op == OP.fastcall2k then
					local sB = b + REG_BASE
					if stdlibClean then
						local maker = FAST2K[aux]
						if maker ~= nil then
							h, lnk = maker(mode, onNext, sA, sB, c)
						else
							local fn = BUILTIN_FN[aux]
							h, lnk = wrapSingle(mode, onNext, function(S: Stack)
								S[sA] = fn(S[sB], c)
							end)
						end
					else
						local bid = aux
						h, lnk = wrapSingle(mode, onNext, function(S: Stack)
							errState[1] = line
							errState[2] = chunk
							S[sA] = lookupEnvBuiltin(S[6][1], bid)(S[sB], c)
						end)
					end
				elseif op == OP.fastcall3 then
					local sB = b + REG_BASE
					local sB1, sB2 = sB + 1, sB + 2
					if stdlibClean then
						if aux == 4 then
							local maker = FAST3_RET4[c]
							if maker ~= nil then
								h, lnk = maker(mode, onNext, sA, sB, sB1, sB2)
							else
								local fn = BUILTIN_FN[c]
								local sA1, sA2, sA3 = sA + 1, sA + 2, sA + 3
								h, lnk = wrapSingle(mode, onNext, function(S: Stack)
									S[sA], S[sA1], S[sA2], S[sA3] = fn(S[sB], S[sB1], S[sB2])
								end)
							end
						else
							local maker = FAST3[c]
							if maker ~= nil then
								h, lnk = maker(mode, onNext, sA, sB, sB1, sB2)
							else
								local fn = BUILTIN_FN[c]
								h, lnk = wrapSingle(mode, onNext, function(S: Stack)
									S[sA] = fn(S[sB], S[sB1], S[sB2])
								end)
							end
						end
					else
						local bid = c
						if aux == 4 then
							local sA1, sA2, sA3 = sA + 1, sA + 2, sA + 3
							h, lnk = wrapSingle(mode, onNext, function(S: Stack)
								errState[1] = line
								errState[2] = chunk
								S[sA], S[sA1], S[sA2], S[sA3] = lookupEnvBuiltin(S[6][1], bid)(S[sB], S[sB1], S[sB2])
							end)
						else
							h, lnk = wrapSingle(mode, onNext, function(S: Stack)
								errState[1] = line
								errState[2] = chunk
								S[sA] = lookupEnvBuiltin(S[6][1], bid)(S[sB], S[sB1], S[sB2])
							end)
						end
					end
				elseif op == OP.fastcall_void2 then
					local sB = b + REG_BASE
					if stdlibClean then
						local maker = FAST_VOID2[c]
						if maker ~= nil then
							h, lnk = maker(mode, onNext, sA, sB)
						else
							local fn = BUILTIN_FN[c]
							h, lnk = wrapSingle(mode, onNext, function(S: Stack)
								fn(S[sA], S[sB])
							end)
						end
					else
						local bid = c
						h, lnk = wrapSingle(mode, onNext, function(S: Stack)
							errState[1] = line
							errState[2] = chunk
							lookupEnvBuiltin(S[6][1], bid)(S[sA], S[sB])
						end)
					end
				elseif op == OP.fastcall_void3 then
					local sA1, sA2 = sA + 1, sA + 2
					if stdlibClean then
						local maker = FAST_VOID3[b]
						if maker ~= nil then
							h, lnk = maker(mode, onNext, sA, sA1, sA2)
						else
							local fn = BUILTIN_FN[b]
							h, lnk = wrapSingle(mode, onNext, function(S: Stack)
								fn(S[sA], S[sA1], S[sA2])
							end)
						end
					else
						local bid = b
						h, lnk = wrapSingle(mode, onNext, function(S: Stack)
							errState[1] = line
							errState[2] = chunk
							lookupEnvBuiltin(S[6][1], bid)(S[sA], S[sA1], S[sA2])
						end)
					end
				elseif op == OP.for_sum_table then
					local sLim, sStep, sAcc, sTbl = sA + 1, sA + 2, b + REG_BASE, c + REG_BASE
					local stepped = aux ~= 1
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
						local init, limit, step = checkForBounds(S[sA], S[sLim], if stepped then S[sStep] else 1, line, chunk)
						local acc, t = S[sAcc], S[sTbl]
						if stepped then
							for idx = init, limit, step do acc += t[idx] end
						else
							for idx = init, limit do acc += t[idx] end
						end
						S[sAcc] = acc
					end)
				elseif op == OP.for_fill_const then
					local sLim, sStep, sTbl = sA + 1, sA + 2, b + REG_BASE
					local val = c
					local stepped = aux ~= 1
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
						local init, limit, step = checkForBounds(S[sA], S[sLim], if stepped then S[sStep] else 1, line, chunk)
						local t = S[sTbl]
						if stepped then
							for idx = init, limit, step do t[idx] = val end
						else
							for idx = init, limit do t[idx] = val end
						end
					end)
				elseif op == OP.for_fill_reg then
					local sLim, sStep, sTbl, sVal = sA + 1, sA + 2, b + REG_BASE, c + REG_BASE
					local stepped = aux ~= 1
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
						local init, limit, step = checkForBounds(S[sA], S[sLim], if stepped then S[sStep] else 1, line, chunk)
						local t, val = S[sTbl], S[sVal]
						if stepped then
							for idx = init, limit, step do t[idx] = val end
						else
							for idx = init, limit do t[idx] = val end
						end
					end)
				elseif op == OP.for_copy_table then
					local sLim, sStep, sDst, sSrc = sA + 1, sA + 2, b + REG_BASE, c + REG_BASE
					local stepped = aux ~= 1
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
						local init, limit, step = checkForBounds(S[sA], S[sLim], if stepped then S[sStep] else 1, line, chunk)
						local dst, src = S[sDst], S[sSrc]
						if stepped then
							for idx = init, limit, step do dst[idx] = src[idx] end
						else
							for idx = init, limit do dst[idx] = src[idx] end
						end
					end)
				elseif op == OP.for_vec_dot then
					local sLim, sAcc, sT1, sT2 = sA + 1, b + REG_BASE, c + REG_BASE, aux + REG_BASE
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
						local init, limit = checkForBounds(S[sA], S[sLim], 1, line, chunk)
						local acc, t1, t2 = S[sAcc], S[sT1], S[sT2]
						for idx = init, limit do acc += t1[idx] * t2[idx] end
						S[sAcc] = acc
					end)
				elseif op == OP.for_mulsub_settable then
					local sLim, sDst, sSc, sSrc = sA + 1, b + REG_BASE, c + REG_BASE, aux + REG_BASE
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
						local init, limit = checkForBounds(S[sA], S[sLim], 1, line, chunk)
						errState[1] = line
						local dst, sc, src = S[sDst], S[sSc], S[sSrc]
						for idx = init, limit do dst[idx] = dst[idx] - sc * src[idx] end
					end)
				elseif op == OP.for_mul_settable or op == OP.for_sub_settable then
					local sLim, sStep, sDst, sV1 = sA + 1, sA + 2, b + REG_BASE, c + REG_BASE
					local sV2 = bit32_band(aux, 255) + 1 + REG_BASE
					local stepped = bit32_rshift(aux, 8) ~= 1
					local isMul = op == OP.for_mul_settable
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
						local init, limit, step = checkForBounds(S[sA], S[sLim], if stepped then S[sStep] else 1, line, chunk)
						errState[1] = line
						local dst, v1, v2 = S[sDst], S[sV1], S[sV2]
						if isMul then
							if stepped then
								for idx = init, limit, step do dst[idx] = v1 * v2 end
							else
								for idx = init, limit do dst[idx] = v1 * v2 end
							end
						else
							if stepped then
								for idx = init, limit, step do dst[idx] = v1 - v2 end
							else
								for idx = init, limit do dst[idx] = v1 - v2 end
							end
						end
					end)
				elseif op == OP.for_matmul_dot then
					local sLim, sAcc = sA + 1, b + REG_BASE
					local sMatA = bit32_extract(aux, 0, 8) + 1 + REG_BASE
					local sIdxI = bit32_extract(aux, 8, 8) + 1 + REG_BASE
					local sMatB = bit32_extract(aux, 16, 8) + 1 + REG_BASE
					local sIdxJ = bit32_extract(aux, 24, 8) + 1 + REG_BASE
					h, lnk = wrapSingle(mode, onNext, function(S: Stack)
						local init, limit = checkForBounds(S[sA], S[sLim], 1, line, chunk)
						if init <= limit then
							errState[1] = line
							local acc, matA, ii, matB, jj = S[sAcc], S[sMatA], S[sIdxI], S[sMatB], S[sIdxJ]
							if getmetatable(matA) == nil then
								local rowA = matA[ii]
								for idx = init, limit do acc += rowA[idx] * matB[idx][jj] end
							else
								for idx = init, limit do acc += matA[ii][idx] * matB[idx][jj] end
							end
							S[sAcc] = acc
						end
					end)
				else
					error(`Lamia VM: unhandled opcode {op} ('{OP_NAME[op]}') at pc {pc}`)
				end

				if needsPatch then
					pendingLinks[#pendingLinks + 1] = { pc = pc, nextDst = nextDst }
				end
			end

			handlers[pc] = h
			linkers[pc] = lnk
			chainDepth[pc] = cDepth
		end

		for _, item in pendingLinks do
			local nextH = if item.nextDst ~= nil then (handlers[item.nextDst] or implicitReturn) else implicitReturn
			local targetH = if item.targetDst ~= nil then (handlers[item.targetDst] or implicitReturn) else implicitReturn
			linkers[item.pc](nextH, targetH)
		end
		for _, ep in exitPatchList do
			ep.patch(handlers[ep.dst] or implicitReturn)
		end

		local firstPc = resolveDest(1)
		local firstH = handlers[firstPc] or implicitReturn
		return makeFactory(proto, firstH, retShape, hasLocalCaptures, usesEnv, usesSelf, usesFenv, tailSlot, chunk)
	end

	for pid = 1, #module.protos do
		compiled[pid] = bindProto(pid)
	end

	local mainFn = compiled[module.mainId](NO_UPVALS, rootCell)
	closureEnvMap[mainFn] = rootCell
	return mainFn
end

function Vm.load(bc: buffer, env: EnvTable, chunkname: string?): ClosureFn
	return Vm.loadModule(Vm.deserialize(bc, true), env, chunkname)
end

return Vm
