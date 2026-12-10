--!strict

local Constants = require("@lamia/Constants")
local Buffer = require("@lamia/Buffer")

local Vm = {}

local OP = Constants.OP

type DProto = {
	numparams: number,
	isvararg: boolean,
	maxstack: number,
	numupvals: number,
	upvals: { { kind: number, index: number } },
	ops: { number },
	insA: { number },
	insB: { any },
	insC: { any },
	insAux: { any },
	insLine: { number },
	insJump: { number },
	count: number,
	stackPool: { { any } },
}

export type Module = {
	constants: { any },
	protos: { DProto },
	mainId: number,
	chunkname: string?,
	resolved: boolean?,
}

type Upval = { stack: { any }, index: number, closed: boolean, value: any }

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

local o_move = 0 -- OP.move
local o_forloop1 = 1 -- OP.forloop1
local o_add = 2 -- OP.add
local o_loadn = 3 -- OP.loadn
local o_call = 4 -- OP.call
local o_getupval = 5 -- OP.getupval
local o_gettable = 6 -- OP.gettable
local o_return = 7 -- OP.return
local o_muladd = 8 -- OP.muladd
local o_gettablek = 9 -- OP.gettablek
local o_subk = 10 -- OP.subk
local o_gettablen = 11 -- OP.gettablen
local o_gettable2 = 12 -- OP.gettable2
local o_mul = 13 -- OP.mul
local o_getimport = 14 -- OP.getimport
local o_settable = 15 -- OP.settable
local o_settablek = 16 -- OP.settablek
local o_sub = 17 -- OP.sub
local o_jumpifnoteqk = 18 -- OP.jumpifnoteqk
local o_addk_gettable = 19 -- OP.addk_gettable
local o_addnumk = 20 -- OP.addnumk
local o_addk = 21 -- OP.addk
local o_jump = 22 -- OP.jump
local o_move2 = 23 -- OP.move2
local o_jumpifnotlt = 24 -- OP.jumpifnotlt
local o_callself = 25 -- OP.callself
local o_getimport_call1 = 26 -- OP.getimport_call1
local o_addk_jump = 27 -- OP.addk_jump
local o_tailcall = 28 -- OP.tailcall
local o_jumpifnot = 29 -- OP.jumpifnot
local o_callnative2 = 30 -- OP.callnative2
local o_mul_gettablek = 31 -- OP.mul_gettablek
local o_getupval_move_load = 32 -- OP.getupval_move_load
local o_mulk_addk = 33 -- OP.mulk_addk
local o_mulsub_settable = 34 -- OP.mulsub_settable
local o_mulsub = 35 -- OP.mulsub
local o_gettable_settable = 36 -- OP.gettable_settable
local o_jumpifnoteq = 37 -- OP.jumpifnoteq
local o_jumpifnotge = 38 -- OP.jumpifnotge
local o_divrk = 39 -- OP.divrk
local o_callinternal = 40 -- OP.callinternal
local o_getupval_gettablek = 41 -- OP.getupval_gettablek
local o_muladdk = 42 -- OP.muladdk
local o_subnumk = 43 -- OP.subnumk
local o_forgloop2 = 44 -- OP.forgloop2
local o_neg = 45 -- OP.neg
local o_mul_settable = 46 -- OP.mul_settable
local o_getupval_move2 = 47 -- OP.getupval_move2
local o_newtable = 48 -- OP.newtable
local o_jumpif = 49 -- OP.jumpif
local o_jumpifnotle = 50 -- OP.jumpifnotle
local o_jumpifnotne = 51 -- OP.jumpifnotne
local o_jumpifnotnek = 52 -- OP.jumpifnotnek
local o_getglobal = 53 -- OP.getglobal
local o_callnative1 = 54 -- OP.callnative1
local o_gettable_jeqk = 55 -- OP.gettable_jeqk
local o_jumpifnotgtk = 56 -- OP.jumpifnotgtk
local o_add_gettable = 57 -- OP.add_gettable
local o_mul3 = 58 -- OP.mul3
local o_gettablek2 = 59 -- OP.gettablek2
local o_sub_gettablek2 = 60 -- OP.sub_gettablek2
local o_jumpifnotltk = 61 -- OP.jumpifnotltk
local o_tailself = 62 -- OP.tailself
local o_loadv2 = 63 -- OP.loadv2
local o_div = 64 -- OP.div
local o_addnum = 65 -- OP.addnum
local o_forprep1 = 66 -- OP.forprep1
local o_settablen = 67 -- OP.settablen
local o_getimport_call2 = 68 -- OP.getimport_call2
local o_jumpifnotgt = 69 -- OP.jumpifnotgt
local o_closure = 70 -- OP.closure
local o_mod = 71 -- OP.mod
local o_add_gettablek = 72 -- OP.add_gettablek
local o_mulnumk = 73 -- OP.mulnumk
local o_jumpnumifnoteqk = 74 -- OP.jumpnumifnoteqk
local o_subk_callself1 = 75 -- OP.subk_callself1
local o_mulnum = 76 -- OP.mulnum
local o_sub_gettablek = 77 -- OP.sub_gettablek
local o_getupval_move = 78 -- OP.getupval_move
local o_eq = 79 -- OP.eq
local o_divk = 80 -- OP.divk
local o_mulk = 81 -- OP.mulk
local o_move3 = 82 -- OP.move3
local o_gettable_jlt = 83 -- OP.gettable_jlt
local o_setlist = 84 -- OP.setlist
local o_self = 85 -- OP.self
local o_add_settablek = 86 -- OP.add_settablek
local o_callnative3 = 87 -- OP.callnative3
local o_mul_gettablek2 = 88 -- OP.mul_gettablek2
local o_forloop = 89 -- OP.forloop
local o_divnum = 90 -- OP.divnum
local o_gettablek_mul = 91 -- OP.gettablek_mul
local o_lt = 92 -- OP.lt
local o_gettablek_pair = 93 -- OP.gettablek_pair
local o_divnumk = 94 -- OP.divnumk
local o_subk_move = 95 -- OP.subk_move
local o_add_gettablek2 = 96 -- OP.add_gettablek2
local o_modk = 97 -- OP.modk
local o_jumpifnotgek = 98 -- OP.jumpifnotgek
local o_gt = 99 -- OP.gt
local o_forgprep = 100 -- OP.forgprep
local o_add_gettable2 = 101 -- OP.add_gettable2
local o_subrk = 102 -- OP.subrk
local o_mul_gettable = 103 -- OP.mul_gettable
local o_add3 = 104 -- OP.add3
local o_jumpnumifnotgt = 105 -- OP.jumpnumifnotgt
local o_len = 106 -- OP.len
local o_jumpnumifnotgtk = 107 -- OP.jumpnumifnotgtk
local o_setupval = 108 -- OP.setupval
local o_le = 109 -- OP.le
local o_ge = 110 -- OP.ge
local o_sub_settable = 111 -- OP.sub_settable
local o_powk = 112 -- OP.powk
local o_subnum = 113 -- OP.subnum
local o_jumpnumifnotltk = 114 -- OP.jumpnumifnotltk
local o_concat = 115 -- OP.concat
local o_callnative0 = 116 -- OP.callnative0
local o_pow = 117 -- OP.pow
local o_eqnum = 118 -- OP.eqnum
local o_modnumk = 119 -- OP.modnumk
local o_forprep = 120 -- OP.forprep
local o_jumpifnotlek = 121 -- OP.jumpifnotlek
local o_setglobal = 122 -- OP.setglobal
local o_modnum = 123 -- OP.modnum
local o_jumpnumifnotne = 124 -- OP.jumpnumifnotne
local o_forgloop1 = 125 -- OP.forgloop1
local o_jumpnumifnotlek = 126 -- OP.jumpnumifnotlek
local o_ne = 127 -- OP.ne
local o_duptable = 128 -- OP.duptable
local o_closeupvals = 129 -- OP.closeupvals
local o_newvararg = 130 -- OP.newvararg
local o_getglobalreuse = 131 -- OP.getglobalreuse
local o_not = 132 -- OP.not
local o_jumpnumifnotge = 133 -- OP.jumpnumifnotge
local o_muladdnumk = 134 -- OP.muladdnumk
local o_jumpnumifnotlt = 135 -- OP.jumpnumifnotlt
local o_jumpnumifnotle = 136 -- OP.jumpnumifnotle
local o_jumpnumifnotgek = 137 -- OP.jumpnumifnotgek
local o_idivk = 138 -- OP.idivk
local o_forgloop = 139 -- OP.forgloop
local o_idiv = 140 -- OP.idiv
local o_getimport3 = 141 -- OP.getimport3
local o_jumpnumifnoteq = 142 -- OP.jumpnumifnoteq
local o_jumpnumifnotnek = 143 -- OP.jumpnumifnotnek
local o_nenum = 144 -- OP.nenum
local o_ltnum = 145 -- OP.ltnum
local o_lenum = 146 -- OP.lenum
local o_gtnum = 147 -- OP.gtnum
local o_genum = 148 -- OP.genum
local o_idivnum = 149 -- OP.idivnum
local o_pownum = 150 -- OP.pownum
local o_idivnumk = 151 -- OP.idivnumk
local o_pownumk = 152 -- OP.pownumk
local o_loadnil = 153 -- OP.loadnil
local o_loadbool = 154 -- OP.loadbool
local o_loadk = 155 -- OP.loadk
local o_loadkx = 156 -- OP.loadkx
local o_getglobalx = 157 -- OP.getglobalx
local o_setglobalx = 158 -- OP.setglobalx
local o_gettablekx = 159 -- OP.gettablekx
local o_settablekx = 160 -- OP.settablekx
local o_selfx = 161 -- OP.selfx
local o_getimportx = 162 -- OP.getimportx
local o_gettablen2 = 163 -- OP.gettablen2
local o_nop = 164 -- OP.nop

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
			if op == o_loadk then
				ops[i] = o_loadn
				insC[i] = constants[insC[i]]
			elseif op == o_loadkx then
				ops[i] = o_loadn
				insC[i] = constants[insAux[i]]
				insAux[i] = -1
			elseif op == o_loadnil then
				ops[i] = o_loadn
				insC[i] = nil
			elseif op == o_loadbool then
				ops[i] = o_loadn
				insC[i] = insB[i] ~= 0
			elseif op == o_getglobalx then
				ops[i] = o_getglobal
				insC[i] = constants[insAux[i]]
				insAux[i] = -1
			elseif op == o_setglobalx then
				ops[i] = o_setglobal
				insC[i] = constants[insAux[i]]
				insAux[i] = -1
			elseif op == o_gettablekx then
				ops[i] = o_gettablek
				insC[i] = constants[insAux[i]]
				insAux[i] = -1
			elseif op == o_settablekx then
				ops[i] = o_settablek
				insC[i] = constants[insAux[i]]
				insAux[i] = -1
			elseif op == o_selfx then
				ops[i] = o_self
				insC[i] = constants[insAux[i]]
				insAux[i] = -1
			elseif op == o_getimportx then
				ops[i] = o_getimport
				insB[i] = constants[insB[i]]
				insC[i] = constants[insAux[i]]
				insAux[i] = -1
			elseif op == o_gettablen2 then
				ops[i] = o_gettablek2
			else
				if CONST_B[op] then insB[i] = constants[insB[i]] end
				if CONST_C[op] then insC[i] = constants[insC[i]] end
				if AUX_FMT[op] == "k" then insAux[i] = constants[insAux[i]] end
			end
		end
	end
	module.resolved = true
end

function Vm.deserialize(bc: buffer, resolve: boolean?): Module
	local buf = Buffer.reader(bc)

	local magic = Buffer.readu32(buf)
	assert(magic == Constants.MAGIC, "Lamia: bad bytecode magic")
	local version = Buffer.readu8(buf)
	assert(version == Constants.VERSION, "Lamia: unsupported bytecode version")

	local nconsts = Buffer.readu32(buf)
	local constants = table.create(nconsts) :: {any}
	local function readScalar(tag: number): any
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
		end
	end
	for i = 1, nconsts do
		local tag = Buffer.readu8(buf)
		if tag == Constants.K_TABLE then
			local template = {}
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
	local protos = table.create(nprotos)

	for p = 1, nprotos do
		local numparams = Buffer.readu32(buf)
		local isvararg = Buffer.readu8(buf) ~= 0
		local maxstack = Buffer.readu32(buf)

		local numupvals = Buffer.readu32(buf)
		local upvals = table.create(numupvals)
		for u = 1, numupvals do
			local kind = Buffer.readu8(buf)
			local index = Buffer.readu32(buf)
			if kind == 0 then index += 1 end
			upvals[u] = { kind = kind, index = index }
		end

		local totalWords = Buffer.readu32(buf)
		local instructionCount = math.min(totalWords, buffer.readu32(bc, buf.cursor + totalWords * 4))
		local ops = table.create(instructionCount)
		local insA = table.create(instructionCount)
		local insB = table.create(instructionCount)
		local insC = table.create(instructionCount)
		local insAux = table.create(instructionCount)
		local count = 0
		local cursor = buf.cursor
		local wordsEnd = cursor + totalWords * 4
		if resolve then
			while cursor < wordsEnd do
				local word = buffer.readu32(bc, cursor)
				cursor += 4
				local op = bit32.band(word, 255)
				count += 1
				insA[count] = bit32.extract(word, 8, 8) + 1
				if op == o_loadk then
					ops[count] = o_loadn
					insB[count] = 0
					insC[count] = constants[bit32.extract(word, 16, 16) + 1]
					insAux[count] = -1
				elseif op == o_loadkx then
					local aux = buffer.readu32(bc, cursor)
					cursor += 4
					ops[count] = o_loadn
					insB[count] = 0
					insC[count] = constants[aux + 1]
					insAux[count] = -1
				elseif op == o_loadnil then
					ops[count] = o_loadn
					insB[count] = 0
					insC[count] = nil
					insAux[count] = -1
				elseif op == o_loadbool then
					ops[count] = o_loadn
					insB[count] = 0
					insC[count] = bit32.extract(word, 16, 8) ~= 0
					insAux[count] = -1
				elseif op == o_getglobalx then
					local aux = buffer.readu32(bc, cursor)
					cursor += 4
					ops[count] = o_getglobal
					insB[count] = 0
					insC[count] = constants[aux + 1]
					insAux[count] = -1
				elseif op == o_setglobalx then
					local aux = buffer.readu32(bc, cursor)
					cursor += 4
					ops[count] = o_setglobal
					insB[count] = 0
					insC[count] = constants[aux + 1]
					insAux[count] = -1
				elseif op == o_gettablekx then
					local aux = buffer.readu32(bc, cursor)
					cursor += 4
					ops[count] = o_gettablek
					insB[count] = bit32.extract(word, 16, 8) + 1
					insC[count] = constants[aux + 1]
					insAux[count] = -1
				elseif op == o_settablekx then
					local aux = buffer.readu32(bc, cursor)
					cursor += 4
					ops[count] = o_settablek
					insB[count] = bit32.extract(word, 16, 8) + 1
					insC[count] = constants[aux + 1]
					insAux[count] = -1
				elseif op == o_selfx then
					local aux = buffer.readu32(bc, cursor)
					cursor += 4
					ops[count] = o_self
					insB[count] = bit32.extract(word, 16, 8) + 1
					insC[count] = constants[aux + 1]
					insAux[count] = -1
				elseif op == o_getimportx then
					local aux = buffer.readu32(bc, cursor)
					cursor += 4
					ops[count] = o_getimport
					insB[count] = constants[bit32.extract(word, 16, 8) + 1]
					insC[count] = constants[aux + 1]
					insAux[count] = -1
				else
					ops[count] = if op == o_gettablen2 then o_gettablek2 else op
					local b: any
					local c: any
					if AD_FORM[op] then
						local d = bit32.extract(word, 16, 16)
						if d >= 32768 then
							d -= 65536
						end
						b = 0
						if CONST_C[op] then
							c = constants[d + 1]
						elseif SHIFT_C[op] then
							c = d + 1
						else
							c = d
						end
					else
						b = bit32.extract(word, 16, 8)
						c = bit32.extract(word, 24, 8)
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
						local aux = buffer.readu32(bc, cursor)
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
				local word = buffer.readu32(bc, cursor)
				cursor += 4
				local op = bit32.band(word, 255)
				count += 1
				ops[count] = op
				local b: number
				local c: number
				if AD_FORM[op] then
					local d = bit32.extract(word, 16, 16)
					if d >= 32768 then
						d -= 65536
					end
					b = 0
					c = if SHIFT_C[op] then d + 1 else d
				else
					b = bit32.extract(word, 16, 8)
					c = bit32.extract(word, 24, 8)
					if SHIFT_B[op] then b += 1 end
					if SHIFT_C[op] then c += 1 end
				end
				insA[count] = bit32.extract(word, 8, 8) + 1
				insB[count] = b
				insC[count] = c
				local fmt = AUX_FMT[op]
				if fmt ~= nil then
					local aux = buffer.readu32(bc, cursor)
					cursor += 4
					insAux[count] = if fmt == "k" or fmt == "r" or fmt == "i" then aux + 1 else aux
				else
					insAux[count] = -1
				end
			end
		end

		local nlines = buffer.readu32(bc, cursor)
		cursor += 4
		local insLine = table.create(nlines)
		local runs = buffer.readu32(bc, cursor)
		cursor += 4
		local at = 0
		for _ = 1, runs do
			local line = buffer.readu32(bc, cursor)
			local length = buffer.readu32(bc, cursor + 4)
			cursor += 8
			for j = at + 1, math.min(at + length, nlines) do
				insLine[j] = line
			end
			at += length
		end

		local insJump = table.create(nlines, 0)
		local jumps = buffer.readu32(bc, cursor)
		cursor += 4
		for _ = 1, jumps do
			local index = buffer.readu32(bc, cursor)
			insJump[index] = buffer.readi32(bc, cursor + 4)
			cursor += 8
		end
		buf.cursor = cursor

		protos[p] = {
			numparams = numparams,
			isvararg = isvararg,
			maxstack = maxstack,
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
			stackPool = {},
		}
	end

	return {
		constants = constants,
		protos = protos,
		mainId = mainId,
		resolved = resolve == true,
	}
end

function Vm.loadModule(module: Module, env: any, chunkname: string?)
	if not module.resolved then
		resolveModuleConstants(module)
	end
	module.chunkname = chunkname or module.chunkname or '[string "..."]'
	local mainProto = module.protos[module.mainId]
	return Vm.wrapClosure(module, mainProto, {}, env)
end

function Vm.load(bc: buffer, env: any, chunkname: string?)
	return Vm.loadModule(Vm.deserialize(bc, true), env, chunkname)
end

-- Weak keys prevent retaining closures and captured frames; positional slots avoid hash lookups on call.
local closureInfo: { [any]: any } = setmetatable({}, { __mode = "k" })

local runProto: (Module, DProto, { Upval }, any, { any }, number) -> ...any

local function wrapClosure(module: Module, proto: DProto, upvals: { Upval }, env: any, envCell: any?)
	local cell = envCell or { env }
	local fn = function(...)
		return runProto(module, proto, upvals, cell, { ... }, select("#", ...))
	end
	closureInfo[fn] = { module, proto, upvals, cell }
	return fn
end
Vm.wrapClosure = wrapClosure

local envStack: { any } = {}
local envStackTop = 0

function Vm.envCellAtLevel(level: number): any
	local idx = envStackTop - (level - 1)
	if idx >= 1 and idx <= envStackTop then
		return envStack[idx]
	end
	return nil
end

function Vm.getClosureEnv(fn: any): any
	local info = closureInfo[fn]
	if info then
		return info[4][1]
	end
	return nil
end
function Vm.setClosureEnv(fn: any, newenv: any): boolean
	local info = closureInfo[fn]
	if info then
		info[4][1] = newenv
		return true
	end
	return false
end

local EMPTY_VARARGS: { any } = table.freeze({})

local MAX_CALL_DEPTH = 5000
local MAX_TAIL_ITERS = 20000
local callDepth = 0

-- Hot interpreter state kept in module upvalues rather than Vm fields to avoid keyed table writes.
local EMPTY_LINES: { number } = table.freeze({})
local lineTable: { number } = EMPTY_LINES
local linePc = 1
local currentChunkname = '[string "?"]'
local userErrorFlag = false
local currentEnvCell: any = nil
local function currentLine(): number
	return lineTable[linePc] or 0
end
Vm.currentLine = currentLine
function Vm.currentEnv(): any
	return currentEnvCell and currentEnvCell[1] or nil
end
function Vm.setChunkname(name: string)
	currentChunkname = name
end

function Vm.positionString(): string
	return `{currentChunkname}:{currentLine()}: `
end

function Vm.markUserError()
	userErrorFlag = true
end

function Vm.resetDepth(depthSnapshot: number, envSnapshot: number)
	callDepth = depthSnapshot
	for i = envSnapshot + 1, envStackTop do
		envStack[i] = nil
	end
	envStackTop = envSnapshot
end
function Vm.depthSnapshot(): (number, number)
	return callDepth, envStackTop
end

function Vm.decorateError(msg: any): any
	if userErrorFlag then
		return msg
	end
	if type(msg) ~= "string" then
		return msg
	end
	local cn = currentChunkname
	if string.sub(msg, 1, #cn + 1) == cn .. ":" then
		return msg
	end

	local attemptPos = string.find(msg, "attempt to ", 1, true)
	if attemptPos ~= nil then
		return `{cn}:{currentLine()}: {string.sub(msg, attemptPos)}`
	end
	if string.sub(msg, 1, 5) == "'for'" or msg == "stack overflow" then
		return `{cn}:{currentLine()}: {msg}`
	end
	return msg
end

-- Bound as an upvalue so internal calls skip a keyed Vm.runProtoInner lookup.
local runInner: (Module, DProto, { Upval }, any, { any }, number, number?) -> ...any

local function finishProto(prevLines: { number }, prevChunk: string, prevEnv: any, ...)
	lineTable = prevLines
	currentChunkname = prevChunk
	currentEnvCell = prevEnv
	envStack[envStackTop] = nil
	envStackTop -= 1
	callDepth -= 1
	return ...
end

function Vm.runProto(
	module: Module,
	proto: DProto,
	upvals: { Upval },
	env: any,
	args: { any },
	nargs: number
)
	callDepth += 1
	if callDepth > MAX_CALL_DEPTH then
		callDepth -= 1
		error(`{module.chunkname or currentChunkname}:{currentLine()}: stack overflow`, 0)
	end
	envStackTop += 1
	envStack[envStackTop] = env
	local prevLines = lineTable
	local prevChunk = currentChunkname
	local prevEnv = currentEnvCell

	return finishProto(prevLines, prevChunk, prevEnv, runInner(module, proto, upvals, env, args, nargs))
end
runProto = Vm.runProto

function Vm.runProtoInner(
	module: Module,
	proto: DProto,
	upvals: { Upval },
	envCell: any,
	args: { any },
	nargs: number,
	argBase: number?
)
	local firstArg = argBase or 1
	local protos = module.protos
	local tailCount = 0
	local pendingStack: { any }? = nil
	local pendingPool: { { any } }? = nil
	while true do
		local ops = proto.ops
		local insA = proto.insA
		local insB = proto.insB
		local insC = proto.insC
		local insAux = proto.insAux

		local stackPool = proto.stackPool
		local poolIndex = #stackPool
		local stack: { any }
		if poolIndex == 0 then
			stack = table.create(proto.maxstack)
		else
			stack = stackPool[poolIndex]
			stackPool[poolIndex] = nil
		end
		local initialEnv: any = nil
		local numparams = proto.numparams

		if nargs >= numparams then
			if numparams == 1 then
				stack[1] = args[firstArg]
			elseif numparams == 2 then
				stack[1] = args[firstArg]
				stack[2] = args[firstArg + 1]
			elseif numparams == 3 then
				stack[1] = args[firstArg]
				stack[2] = args[firstArg + 1]
				stack[3] = args[firstArg + 2]
			elseif numparams > 3 then
				for i = 1, numparams do
					stack[i] = args[firstArg + i - 1]
				end
			end
		else
			for i = 1, numparams do
				stack[i] = if i <= nargs then args[firstArg + i - 1] else nil
			end
		end

		local varargs: { any }
		local nvarargs = 0
		if proto.isvararg and nargs > numparams then
			varargs = table.create(nargs - numparams)
			nvarargs = nargs - numparams
			for i = numparams + 1, nargs do
				varargs[i - numparams] = args[firstArg + i - 1]
			end
		else
			varargs = EMPTY_VARARGS
		end

		if pendingStack ~= nil then
			table.clear(pendingStack)
			local pool = pendingPool :: { { any } }
			pool[#pool + 1] = pendingStack
			pendingStack = nil
			pendingPool = nil
		end

		local top = 0
		local pc = 1
		local tailcalled = false
		local openUpvals: { [number]: any }? = nil

		local insLine = proto.insLine
		local insJump = proto.insJump
		lineTable = insLine
		if module.chunkname ~= nil then
			currentChunkname = module.chunkname
		end
		userErrorFlag = false
		currentEnvCell = envCell

		while true do
			local op = ops[pc]
			local a = insA[pc]

			-- @dispatch begin
			if op < 18 then
				if op < 6 then
					if op == o_move then
						-- @opcode 1 move
						stack[a] = stack[insB[pc]]
						-- @endopcode
					elseif op == o_forloop1 then
						-- @opcode 37 forloop1
						local index = stack[a] + 1
						if index <= stack[a + 1] then
							stack[a] = index
							stack[a + 2] = index
							pc += insJump[pc]
						end
						-- @endopcode
					elseif op == o_add then
						-- @opcode 4 add
						linePc = pc
						stack[a] = stack[insB[pc]] + stack[insC[pc]]
						-- @endopcode
					elseif op == o_loadn then
						-- @opcode 81 loadn
						stack[a] = insC[pc]
						-- @endopcode
					elseif op == o_call then
						-- @opcode 104 call
						linePc = pc
						local b = insB[pc]
						local c = insC[pc]
						local fn = stack[a]
						local info = closureInfo[fn]
						if info ~= nil then
							local targetModule = info[1]
							local targetProto = info[2]
							local targetUpvals = info[3]
							local targetEnv = info[4]
							local argc = if b == 0 then top - a - 1 else b - 1
							callDepth += 1
							if callDepth > MAX_CALL_DEPTH then
								callDepth -= 1
								error(`{targetModule.chunkname or currentChunkname}:{currentLine()}: stack overflow`, 0)
							end
							envStackTop += 1
							envStack[envStackTop] = targetEnv
						
							if c == 2 then
								stack[a] = runInner(targetModule, targetProto, targetUpvals, targetEnv, stack, argc, a + 1)
							elseif c == 1 then
								runInner(targetModule, targetProto, targetUpvals, targetEnv, stack, argc, a + 1)
							elseif c == 3 then
								stack[a], stack[a + 1] = runInner(
									targetModule, targetProto, targetUpvals, targetEnv, stack, argc, a + 1
								)
							elseif c == 4 then
								stack[a], stack[a + 1], stack[a + 2] = runInner(
									targetModule, targetProto, targetUpvals, targetEnv, stack, argc, a + 1
								)
							elseif c == 5 then
								stack[a], stack[a + 1], stack[a + 2], stack[a + 3] = runInner(
									targetModule, targetProto, targetUpvals, targetEnv, stack, argc, a + 1
								)
							elseif c == 6 then
								stack[a], stack[a + 1], stack[a + 2], stack[a + 3], stack[a + 4] = runInner(targetModule, targetProto, targetUpvals, targetEnv, stack, argc, a + 1)
							elseif c == 7 then
								stack[a], stack[a + 1], stack[a + 2], stack[a + 3], stack[a + 4], stack[a + 5] = runInner(targetModule, targetProto, targetUpvals, targetEnv, stack, argc, a + 1)
							else
								local rets = table.pack(
									runInner(targetModule, targetProto, targetUpvals, targetEnv, stack, argc, a + 1)
								)
								local resultCount = if c == 0 then rets.n else c - 1
								for i = 1, resultCount do
									stack[a + i - 1] = rets[i]
								end
								if c == 0 then
									top = a + resultCount
								end
							end
						
							envStack[envStackTop] = nil
							envStackTop -= 1
							callDepth -= 1
							lineTable = insLine
							currentEnvCell = envCell
							if module.chunkname ~= nil then
								currentChunkname = module.chunkname
							end
						elseif c == 1 and b == 1 then
							fn()
							lineTable = insLine
						elseif c == 1 and b == 2 then
							fn(stack[a + 1])
							lineTable = insLine
						elseif c == 1 and b == 3 then
							fn(stack[a + 1], stack[a + 2])
							lineTable = insLine
						elseif c == 1 and b == 4 then
							fn(stack[a + 1], stack[a + 2], stack[a + 3])
							lineTable = insLine
						elseif c == 2 and b == 1 then
							stack[a] = fn()
							lineTable = insLine
						elseif c == 2 and b == 2 then
							stack[a] = fn(stack[a + 1])
							lineTable = insLine
						elseif c == 2 and b == 3 then
							stack[a] = fn(stack[a + 1], stack[a + 2])
							lineTable = insLine
						elseif c == 2 and b == 4 then
							stack[a] = fn(stack[a + 1], stack[a + 2], stack[a + 3])
							lineTable = insLine
						elseif c == 3 and b == 1 then
							stack[a], stack[a + 1] = fn()
							lineTable = insLine
						elseif c == 3 and b == 2 then
							stack[a], stack[a + 1] = fn(stack[a + 1])
							lineTable = insLine
						elseif c == 3 and b == 3 then
							stack[a], stack[a + 1] = fn(stack[a + 1], stack[a + 2])
							lineTable = insLine
						elseif c == 3 and b == 4 then
							stack[a], stack[a + 1] = fn(stack[a + 1], stack[a + 2], stack[a + 3])
							lineTable = insLine
						else
							local argc
							if b == 0 then
								argc = top - a - 1
							else
								argc = b - 1
							end
							if c == 1 then
								fn(table.unpack(stack, a + 1, a + argc))
							elseif c == 0 then
								local rets = table.pack(fn(table.unpack(stack, a + 1, a + argc)))
								local n = rets.n
								for i = 1, n do
									stack[a + i - 1] = rets[i]
								end
								top = a + n
							elseif c == 2 then
								stack[a] = fn(table.unpack(stack, a + 1, a + argc))
							elseif c == 3 then
								stack[a], stack[a + 1] = fn(table.unpack(stack, a + 1, a + argc))
							elseif c == 4 then
								stack[a], stack[a + 1], stack[a + 2] = fn(table.unpack(stack, a + 1, a + argc))
							elseif c == 5 then
								stack[a], stack[a + 1], stack[a + 2], stack[a + 3] = fn(table.unpack(stack, a + 1, a + argc))
							else
								local want = c - 1
								local rets = table.pack(fn(table.unpack(stack, a + 1, a + argc)))
								for i = 1, want do
									stack[a + i - 1] = rets[i]
								end
							end
							lineTable = insLine
						end
						-- @endopcode
					elseif op == o_getupval then
						-- @opcode 87 getupval
						local uv = upvals[insB[pc]]
						if uv.closed then
							stack[a] = uv.value
						else
							stack[a] = uv.stack[uv.index]
						end
						-- @endopcode
					else
						linePc = pc
						error(`Lamia VM: unhandled opcode {op} ('{Constants.OP_NAME[op]}') at pc {pc}`)
					end
				else
					if op < 11 then
						if op == o_gettable then
							-- @opcode 76 gettable
							linePc = pc
							stack[a] = stack[insB[pc]][stack[insC[pc]]]
							-- @endopcode
						elseif op == o_return then
							-- @opcode 105 return
							local b = insB[pc]
							if b == 0 then
								local results = table.pack(table.unpack(stack, a, top - 1))
								if openUpvals == nil then
									table.clear(stack)
									stackPool[#stackPool + 1] = stack
								end
								return table.unpack(results, 1, results.n)
							elseif b == 1 then
								if openUpvals == nil then
									table.clear(stack)
									stackPool[#stackPool + 1] = stack
								end
								return
							elseif b == 2 then
								local r1 = stack[a]
								if openUpvals == nil then
									table.clear(stack)
									stackPool[#stackPool + 1] = stack
								end
								return r1
							elseif b == 3 then
								local r1, r2 = stack[a], stack[a + 1]
								if openUpvals == nil then
									table.clear(stack)
									stackPool[#stackPool + 1] = stack
								end
								return r1, r2
							elseif b == 4 then
								local r1, r2, r3 = stack[a], stack[a + 1], stack[a + 2]
								if openUpvals == nil then
									table.clear(stack)
									stackPool[#stackPool + 1] = stack
								end
								return r1, r2, r3
							elseif b == 5 then
								local r1, r2, r3, r4 = stack[a], stack[a + 1], stack[a + 2], stack[a + 3]
								if openUpvals == nil then
									table.clear(stack)
									stackPool[#stackPool + 1] = stack
								end
								return r1, r2, r3, r4
							elseif b == 6 then
								local r1, r2, r3, r4, r5 = stack[a], stack[a + 1], stack[a + 2], stack[a + 3], stack[a + 4]
								if openUpvals == nil then
									table.clear(stack)
									stackPool[#stackPool + 1] = stack
								end
								return r1, r2, r3, r4, r5
							elseif b == 7 then
								local r1, r2, r3, r4, r5, r6 = stack[a], stack[a + 1], stack[a + 2], stack[a + 3], stack[a + 4], stack[a + 5]
								if openUpvals == nil then
									table.clear(stack)
									stackPool[#stackPool + 1] = stack
								end
								return r1, r2, r3, r4, r5, r6
							else
								local results = table.pack(table.unpack(stack, a, a + b - 2))
								if openUpvals == nil then
									table.clear(stack)
									stackPool[#stackPool + 1] = stack
								end
								return table.unpack(results, 1, results.n)
							end
							-- @endopcode
						elseif op == o_muladd then
							-- @opcode 119 muladd
							linePc = pc
							stack[a] = stack[insAux[pc]] + stack[insB[pc]] * stack[insC[pc]]
							-- @endopcode
						elseif op == o_gettablek then
							-- @opcode 74 gettablek
							linePc = pc
							stack[a] = stack[insB[pc]][insC[pc]]
							-- @endopcode
						elseif op == o_subk then
							-- @opcode 9 subk
							linePc = pc
							stack[a] = stack[insB[pc]] - insC[pc]
							-- @endopcode
						else
							linePc = pc
							error(`Lamia VM: unhandled opcode {op} ('{Constants.OP_NAME[op]}') at pc {pc}`)
						end
					else
						if op == o_gettablen then
							-- @opcode 78 gettablen
							linePc = pc
							stack[a] = stack[insB[pc]][insC[pc]]
							-- @endopcode
						elseif op == o_gettable2 then
							-- @opcode 121 gettable2
							linePc = pc
							stack[a] = stack[insB[pc]][stack[insC[pc]]][stack[insAux[pc]]]
							-- @endopcode
						elseif op == o_mul then
							-- @opcode 13 mul
							linePc = pc
							stack[a] = stack[insB[pc]] * stack[insC[pc]]
							-- @endopcode
						elseif op == o_getimport then
							-- @opcode 85 getimport
							linePc = pc
							stack[a] = envCell[1][insB[pc]][insC[pc]]
							-- @endopcode
						elseif op == o_settable then
							-- @opcode 77 settable
							linePc = pc
							stack[insB[pc]][stack[insC[pc]]] = stack[a]
							-- @endopcode
						elseif op == o_settablek then
							-- @opcode 75 settablek
							linePc = pc
							stack[insB[pc]][insC[pc]] = stack[a]
							-- @endopcode
						elseif op == o_sub then
							-- @opcode 8 sub
							linePc = pc
							stack[a] = stack[insB[pc]] - stack[insC[pc]]
							-- @endopcode
						else
							linePc = pc
							error(`Lamia VM: unhandled opcode {op} ('{Constants.OP_NAME[op]}') at pc {pc}`)
						end
					end
				end
			else
				if op < 42 then
					if op < 29 then
						if op < 23 then
							if op == o_jumpifnoteqk then
								-- @opcode 58 jumpifnoteqk
								linePc = pc
								if not (stack[insB[pc]] == insC[pc]) then pc += insJump[pc] end
								-- @endopcode
							elseif op == o_addk_gettable then
								-- @opcode 124 addk_gettable
								linePc = pc
								stack[a] = stack[insB[pc]][stack[insC[pc]] + insAux[pc]]
								-- @endopcode
							elseif op == o_addnumk then
								-- @opcode 3 addnumk
								stack[a] = stack[insB[pc]] + insC[pc]
								-- @endopcode
							elseif op == o_addk then
								-- @opcode 5 addk
								linePc = pc
								stack[a] = stack[insB[pc]] + insC[pc]
								-- @endopcode
							elseif op == o_jump then
								-- @opcode 35 jump
								pc += insJump[pc]
								-- @endopcode
							else
								linePc = pc
								error(`Lamia VM: unhandled opcode {op} ('{Constants.OP_NAME[op]}') at pc {pc}`)
							end
						else
							if op == o_move2 then
								-- @opcode 134 move2
								stack[a] = stack[insB[pc]]
								stack[insC[pc]] = stack[insAux[pc]]
								-- @endopcode
							elseif op == o_jumpifnotlt then
								-- @opcode 50 jumpifnotlt
								linePc = pc
								if not (stack[insB[pc]] < stack[insC[pc]]) then pc += insJump[pc] end
								-- @endopcode
							elseif op == o_callself then
								-- @opcode 102 callself
								linePc = pc
								local b = insB[pc]
								local c = insC[pc]
								local argc = if b == 0 then top - a - 1 else b - 1
								callDepth += 1
								if callDepth > MAX_CALL_DEPTH then
									callDepth -= 1
									error(`{module.chunkname or currentChunkname}:{currentLine()}: stack overflow`, 0)
								end
								envStackTop += 1
								envStack[envStackTop] = envCell
								if c == 2 then
									stack[a] = runInner(module, proto, upvals, envCell, stack, argc, a + 1)
								elseif c == 1 then
									runInner(module, proto, upvals, envCell, stack, argc, a + 1)
								elseif c == 3 then
									stack[a], stack[a + 1] = runInner(module, proto, upvals, envCell, stack, argc, a + 1)
								elseif c == 4 then
									stack[a], stack[a + 1], stack[a + 2] = runInner(
										module, proto, upvals, envCell, stack, argc, a + 1
									)
								elseif c == 5 then
									stack[a], stack[a + 1], stack[a + 2], stack[a + 3] = runInner(
										module, proto, upvals, envCell, stack, argc, a + 1
									)
								elseif c == 6 then
									stack[a], stack[a + 1], stack[a + 2], stack[a + 3], stack[a + 4] = runInner(module, proto, upvals, envCell, stack, argc, a + 1)
								elseif c == 7 then
									stack[a], stack[a + 1], stack[a + 2], stack[a + 3], stack[a + 4], stack[a + 5] = runInner(module, proto, upvals, envCell, stack, argc, a + 1)
								else
									local rets = table.pack(runInner(module, proto, upvals, envCell, stack, argc, a + 1))
									local resultCount = if c == 0 then rets.n else c - 1
									for i = 1, resultCount do stack[a + i - 1] = rets[i] end
									if c == 0 then top = a + resultCount end
								end
								envStack[envStackTop] = nil
								envStackTop -= 1
								callDepth -= 1
								lineTable = insLine
								currentEnvCell = envCell
								-- @endopcode
							elseif op == o_getimport_call1 then
								-- @opcode 135 getimport_call1
								linePc = pc
								stack[a] = envCell[1][insB[pc]][insAux[pc]](stack[insC[pc]])
								lineTable = insLine
								-- @endopcode
							elseif op == o_addk_jump then
								-- @opcode 157 addk_jump
								linePc = pc
								stack[a] = stack[insB[pc]] + insC[pc]
								pc += insJump[pc]
								-- @endopcode
							elseif op == o_tailcall then
								-- @opcode 107 tailcall
								linePc = pc
								local b = insB[pc]
								local fn = stack[a]
								local argn
								if b == 0 then
									argn = top - a - 1
								else
									argn = b - 1
								end
								local info = closureInfo[fn]
								if info ~= nil then
									tailCount += 1
									if tailCount > MAX_TAIL_ITERS then
										error("stack overflow", 0)
									end
									module = info[1]
									proto = info[2]
									upvals = info[3]
									envCell = info[4]
									protos = module.protos
									args = stack
									firstArg = a + 1
									nargs = argn
									if openUpvals == nil then
										pendingStack = stack
										pendingPool = stackPool
									end
									tailcalled = true
									break
								else
									if argn <= 3 then
										local x1, x2, x3 = stack[a + 1], stack[a + 2], stack[a + 3]
										if openUpvals == nil then
											table.clear(stack)
											stackPool[#stackPool + 1] = stack
										end
										if argn == 0 then return fn() end
										if argn == 1 then return fn(x1) end
										if argn == 2 then return fn(x1, x2) end
										return fn(x1, x2, x3)
									end
									local callArgs = table.create(argn)
									for i = 1, argn do
										callArgs[i] = stack[a + i]
									end
									return fn(table.unpack(callArgs, 1, argn))
								end
								-- @endopcode
							else
								linePc = pc
								error(`Lamia VM: unhandled opcode {op} ('{Constants.OP_NAME[op]}') at pc {pc}`)
							end
						end
					else
						if op < 35 then
							if op == o_jumpifnot then
								-- @opcode 33 jumpifnot
								if not stack[a] then
									pc += insJump[pc]
								end
								-- @endopcode
							elseif op == o_callnative2 then
								-- @opcode 100 callnative2
								linePc = pc
								local c = insC[pc]
								if c == 2 then
									stack[a] = stack[a](stack[a + 1], stack[a + 2])
								elseif c == 1 then
									stack[a](stack[a + 1], stack[a + 2])
								elseif c == 3 then
									stack[a], stack[a + 1] = stack[a](stack[a + 1], stack[a + 2])
								elseif c == 4 then
									stack[a], stack[a + 1], stack[a + 2] = stack[a](stack[a + 1], stack[a + 2])
								elseif c == 5 then
									stack[a], stack[a + 1], stack[a + 2], stack[a + 3] = stack[a](stack[a + 1], stack[a + 2])
								else
									local rets = table.pack(stack[a](stack[a + 1], stack[a + 2]))
									local resultCount = if c == 0 then rets.n else c - 1
									for i = 1, resultCount do stack[a + i - 1] = rets[i] end
									if c == 0 then top = a + resultCount end
								end
								lineTable = insLine
								-- @endopcode
							elseif op == o_mul_gettablek then
								-- @opcode 132 mul_gettablek
								linePc = pc
								stack[a] = stack[insB[pc]] * stack[insC[pc]][insAux[pc]]
								-- @endopcode
							elseif op == o_getupval_move_load then
								-- @opcode 148 getupval_move_load
								local uv = upvals[insB[pc]]
								stack[a] = if uv.closed then uv.value else uv.stack[uv.index]
								stack[a + 1] = stack[insC[pc]]
								stack[a + 2] = insAux[pc]
								-- @endopcode
							elseif op == o_mulk_addk then
								-- @opcode 153 mulk_addk
								linePc = pc
								stack[a] = stack[insB[pc]] * insC[pc] + insAux[pc]
								-- @endopcode
							elseif op == o_mulsub_settable then
								-- @opcode 145 mulsub_settable
								linePc = pc
								local t = stack[a]
								local idx = stack[insB[pc]]
								t[idx] = t[idx] - stack[insC[pc]] * stack[insAux[pc]][idx]
								-- @endopcode
							else
								linePc = pc
								error(`Lamia VM: unhandled opcode {op} ('{Constants.OP_NAME[op]}') at pc {pc}`)
							end
						else
							if op == o_mulsub then
								-- @opcode 120 mulsub
								linePc = pc
								stack[a] = stack[insAux[pc]] - stack[insB[pc]] * stack[insC[pc]]
								-- @endopcode
							elseif op == o_gettable_settable then
								-- @opcode 125 gettable_settable
								linePc = pc
								stack[a][stack[insB[pc]]] = stack[insC[pc]][stack[insAux[pc]]]
								-- @endopcode
							elseif op == o_jumpifnoteq then
								-- @opcode 52 jumpifnoteq
								linePc = pc
								if not (stack[insB[pc]] == stack[insC[pc]]) then pc += insJump[pc] end
								-- @endopcode
							elseif op == o_jumpifnotge then
								-- @opcode 55 jumpifnotge
								linePc = pc
								if not (stack[insB[pc]] >= stack[insC[pc]]) then pc += insJump[pc] end
								-- @endopcode
							elseif op == o_divrk then
								-- @opcode 32 divrk
								linePc = pc
								stack[a] = insB[pc] / stack[insC[pc]]
								-- @endopcode
							elseif op == o_callinternal then
								-- @opcode 103 callinternal
								linePc = pc
								local b = insB[pc]
								local c = insC[pc]
								local info = closureInfo[stack[a]]
								local targetModule = info[1]
								local targetProto = info[2]
								local targetUpvals = info[3]
								local targetEnv = info[4]
								local argc = if b == 0 then top - a - 1 else b - 1
								callDepth += 1
								if callDepth > MAX_CALL_DEPTH then
									callDepth -= 1
									error(`{targetModule.chunkname or currentChunkname}:{currentLine()}: stack overflow`, 0)
								end
								envStackTop += 1
								envStack[envStackTop] = targetEnv
								
								if c == 2 then
									stack[a] = runInner(targetModule, targetProto, targetUpvals, targetEnv, stack, argc, a + 1)
								elseif c == 1 then
									runInner(targetModule, targetProto, targetUpvals, targetEnv, stack, argc, a + 1)
								elseif c == 3 then
									stack[a], stack[a + 1] = runInner(
										targetModule, targetProto, targetUpvals, targetEnv, stack, argc, a + 1
									)
								elseif c == 4 then
									stack[a], stack[a + 1], stack[a + 2] = runInner(
										targetModule, targetProto, targetUpvals, targetEnv, stack, argc, a + 1
									)
								elseif c == 5 then
									stack[a], stack[a + 1], stack[a + 2], stack[a + 3] = runInner(
										targetModule, targetProto, targetUpvals, targetEnv, stack, argc, a + 1
									)
								elseif c == 6 then
									stack[a], stack[a + 1], stack[a + 2], stack[a + 3], stack[a + 4] = runInner(targetModule, targetProto, targetUpvals, targetEnv, stack, argc, a + 1)
								elseif c == 7 then
									stack[a], stack[a + 1], stack[a + 2], stack[a + 3], stack[a + 4], stack[a + 5] = runInner(targetModule, targetProto, targetUpvals, targetEnv, stack, argc, a + 1)
								else
									local rets = table.pack(
										runInner(targetModule, targetProto, targetUpvals, targetEnv, stack, argc, a + 1)
									)
									local resultCount = if c == 0 then rets.n else c - 1
									for i = 1, resultCount do
										stack[a + i - 1] = rets[i]
									end
									if c == 0 then
										top = a + resultCount
									end
								end
								
								envStack[envStackTop] = nil
								envStackTop -= 1
								callDepth -= 1
								lineTable = insLine
								currentEnvCell = envCell
								if module.chunkname ~= nil then
									currentChunkname = module.chunkname
								end
								-- @endopcode
							elseif op == o_getupval_gettablek then
								-- @opcode 126 getupval_gettablek
								linePc = pc
								local uv = upvals[insB[pc]]
								stack[a] = (if uv.closed then uv.value else uv.stack[uv.index])[insC[pc]]
								-- @endopcode
							else
								linePc = pc
								error(`Lamia VM: unhandled opcode {op} ('{Constants.OP_NAME[op]}') at pc {pc}`)
							end
						end
					end
				else
					if op < 66 then
						if op < 54 then
							if op < 48 then
								if op == o_muladdk then
									-- @opcode 152 muladdk
									linePc = pc
									stack[a] = stack[insB[pc]] * insAux[pc] + stack[insC[pc]]
									-- @endopcode
								elseif op == o_subnumk then
									-- @opcode 7 subnumk
									stack[a] = stack[insB[pc]] - insC[pc]
									-- @endopcode
								elseif op == o_forgloop2 then
									-- @opcode 116 forgloop2
									linePc = pc
									local first, second = stack[a](stack[a + 1], stack[a + 2])
									lineTable = insLine
									if first ~= nil then
										stack[a + 2] = first
										stack[a + 3] = first
										stack[a + 4] = second
										pc += insJump[pc]
									end
									-- @endopcode
								elseif op == o_neg then
									-- @opcode 91 neg
									linePc = pc
									stack[a] = -stack[insB[pc]]
									-- @endopcode
								elseif op == o_mul_settable then
									-- @opcode 158 mul_settable
									linePc = pc
									stack[a][stack[insB[pc]]] = stack[insC[pc]] * stack[insAux[pc]]
									-- @endopcode
								elseif op == o_getupval_move2 then
									-- @opcode 147 getupval_move2
									local uv = upvals[insB[pc]]
									stack[a] = if uv.closed then uv.value else uv.stack[uv.index]
									stack[a + 1] = stack[insC[pc]]
									stack[a + 2] = stack[insAux[pc]]
									-- @endopcode
								else
									linePc = pc
									error(`Lamia VM: unhandled opcode {op} ('{Constants.OP_NAME[op]}') at pc {pc}`)
								end
							else
								if op == o_newtable then
									-- @opcode 96 newtable
									local size = insB[pc]
									stack[a] = if size == 0 then {} else table.create(size)
									-- @endopcode
								elseif op == o_jumpif then
									-- @opcode 34 jumpif
									if stack[a] then
										pc += insJump[pc]
									end
									-- @endopcode
								elseif op == o_jumpifnotle then
									-- @opcode 51 jumpifnotle
									linePc = pc
									if not (stack[insB[pc]] <= stack[insC[pc]]) then pc += insJump[pc] end
									-- @endopcode
								elseif op == o_jumpifnotne then
									-- @opcode 53 jumpifnotne
									linePc = pc
									if not (stack[insB[pc]] ~= stack[insC[pc]]) then pc += insJump[pc] end
									-- @endopcode
								elseif op == o_jumpifnotnek then
									-- @opcode 59 jumpifnotnek
									linePc = pc
									if not (stack[insB[pc]] ~= insC[pc]) then pc += insJump[pc] end
									-- @endopcode
								elseif op == o_getglobal then
									-- @opcode 83 getglobal
									linePc = pc
									local currentEnv = envCell[1]
									if initialEnv == nil then initialEnv = currentEnv end
									stack[a] = currentEnv[insC[pc]]
									-- @endopcode
								else
									linePc = pc
									error(`Lamia VM: unhandled opcode {op} ('{Constants.OP_NAME[op]}') at pc {pc}`)
								end
							end
						else
							if op < 60 then
								if op == o_callnative1 then
									-- @opcode 99 callnative1
									linePc = pc
									local c = insC[pc]
									if c == 2 then
										stack[a] = stack[a](stack[a + 1])
									elseif c == 1 then
										stack[a](stack[a + 1])
									elseif c == 3 then
										stack[a], stack[a + 1] = stack[a](stack[a + 1])
									elseif c == 4 then
										stack[a], stack[a + 1], stack[a + 2] = stack[a](stack[a + 1])
									elseif c == 5 then
										stack[a], stack[a + 1], stack[a + 2], stack[a + 3] = stack[a](stack[a + 1])
									else
										local rets = table.pack(stack[a](stack[a + 1]))
										local resultCount = if c == 0 then rets.n else c - 1
										for i = 1, resultCount do stack[a + i - 1] = rets[i] end
										if c == 0 then top = a + resultCount end
									end
									lineTable = insLine
									-- @endopcode
								elseif op == o_gettable_jeqk then
									-- @opcode 156 gettable_jeqk
									linePc = pc
									if stack[a][stack[insB[pc]]] ~= insC[pc] then
										pc += insJump[pc]
									end
									-- @endopcode
								elseif op == o_jumpifnotgtk then
									-- @opcode 60 jumpifnotgtk
									linePc = pc
									if not (stack[insB[pc]] > insC[pc]) then pc += insJump[pc] end
									-- @endopcode
								elseif op == o_add_gettable then
									-- @opcode 128 add_gettable
									linePc = pc
									stack[a] = stack[insB[pc]] + stack[insC[pc]][stack[insAux[pc]]]
									-- @endopcode
								elseif op == o_mul3 then
									-- @opcode 155 mul3
									linePc = pc
									stack[a] = stack[insB[pc]] * stack[insC[pc]] * stack[insAux[pc]]
									-- @endopcode
								elseif op == o_gettablek2 then
									-- @opcode 122 gettablek2
									linePc = pc
									stack[a] = stack[insB[pc]][insC[pc]][insAux[pc]]
									-- @endopcode
								else
									linePc = pc
									error(`Lamia VM: unhandled opcode {op} ('{Constants.OP_NAME[op]}') at pc {pc}`)
								end
							else
								if op == o_sub_gettablek2 then
									-- @opcode 142 sub_gettablek2
									linePc = pc
									local k = insAux[pc]
									stack[a] = stack[insB[pc]][k] - stack[insC[pc]][k]
									-- @endopcode
								elseif op == o_jumpifnotltk then
									-- @opcode 56 jumpifnotltk
									linePc = pc
									if not (stack[insB[pc]] < insC[pc]) then pc += insJump[pc] end
									-- @endopcode
								elseif op == o_tailself then
									-- @opcode 106 tailself
									linePc = pc
									local b = insB[pc]
									local argn = if b == 0 then top - a - 1 else b - 1
									tailCount += 1
									if tailCount > MAX_TAIL_ITERS then error("stack overflow", 0) end
									if openUpvals == nil and not proto.isvararg and numparams <= 3 and argn == numparams then
										if numparams == 1 then
											local x1 = stack[a + 1]
											table.clear(stack)
											stack[1] = x1
										elseif numparams == 2 then
											local x1, x2 = stack[a + 1], stack[a + 2]
											table.clear(stack)
											stack[1], stack[2] = x1, x2
										elseif numparams == 3 then
											local x1, x2, x3 = stack[a + 1], stack[a + 2], stack[a + 3]
											table.clear(stack)
											stack[1], stack[2], stack[3] = x1, x2, x3
										else
											table.clear(stack)
										end
										top = 0
										initialEnv = nil
										userErrorFlag = false
										pc = 0
									else
										args = stack
										firstArg = a + 1
										nargs = argn
										if openUpvals == nil then
											pendingStack = stack
											pendingPool = stackPool
										end
										tailcalled = true
										break
									end
									-- @endopcode
								elseif op == o_loadv2 then
									-- @opcode 146 loadv2
									stack[a] = insB[pc]
									stack[insC[pc]] = insAux[pc]
									-- @endopcode
								elseif op == o_div then
									-- @opcode 21 div
									linePc = pc
									stack[a] = stack[insB[pc]] / stack[insC[pc]]
									-- @endopcode
								elseif op == o_addnum then
									-- @opcode 2 addnum
									stack[a] = stack[insB[pc]] + stack[insC[pc]]
									-- @endopcode
								else
									linePc = pc
									error(`Lamia VM: unhandled opcode {op} ('{Constants.OP_NAME[op]}') at pc {pc}`)
								end
							end
						end
					else
						if op < 83 then
							if op < 73 then
								if op == o_forprep1 then
									-- @opcode 113 forprep1
									linePc = pc
									local index = tonumber(stack[a])
									local limit = tonumber(stack[a + 1])
									if index == nil then error("'for' initial value must be a number", 0) end
									if limit == nil then error("'for' limit must be a number", 0) end
									stack[a] = index - 1
									stack[a + 1] = limit
									pc += insJump[pc]
									-- @endopcode
								elseif op == o_settablen then
									-- @opcode 79 settablen
									linePc = pc
									stack[insB[pc]][insC[pc]] = stack[a]
									-- @endopcode
								elseif op == o_getimport_call2 then
									-- @opcode 136 getimport_call2
									linePc = pc
									local v = envCell[1][insB[pc]][insC[pc]](stack[a + 1], stack[a + 2])
									lineTable = insLine
									stack[a] = v
									-- @endopcode
								elseif op == o_jumpifnotgt then
									-- @opcode 54 jumpifnotgt
									linePc = pc
									if not (stack[insB[pc]] > stack[insC[pc]]) then pc += insJump[pc] end
									-- @endopcode
								elseif op == o_closure then
									-- @opcode 109 closure
									linePc = pc
									local childProto = protos[insC[pc]]
									local childUpvals = table.create(childProto.numupvals)
									for i = 1, childProto.numupvals do
										local desc = childProto.upvals[i]
										if desc.kind == 0 then
											local reg = desc.index
											local ou = openUpvals
											if ou == nil then
												ou = {}
												openUpvals = ou
											end
											local cell = ou[reg]
											if cell == nil then
												cell = { stack = stack, index = reg }
												ou[reg] = cell
											end
											childUpvals[i] = cell
										else
											childUpvals[i] = upvals[desc.index + 1]
										end
									end
									stack[a] = wrapClosure(module, childProto, childUpvals, envCell[1])
									-- @endopcode
								elseif op == o_mod then
									-- @opcode 17 mod
									linePc = pc
									stack[a] = stack[insB[pc]] % stack[insC[pc]]
									-- @endopcode
								elseif op == o_add_gettablek then
									-- @opcode 170 add_gettablek
									linePc = pc
									stack[a] = stack[insB[pc]] + stack[insC[pc]][insAux[pc]]
									-- @endopcode
								else
									linePc = pc
									error(`Lamia VM: unhandled opcode {op} ('{Constants.OP_NAME[op]}') at pc {pc}`)
								end
							else
								if op < 78 then
									if op == o_mulnumk then
										-- @opcode 11 mulnumk
										stack[a] = stack[insB[pc]] * insC[pc]
										-- @endopcode
									elseif op == o_jumpnumifnoteqk then
										-- @opcode 46 jumpnumifnoteqk
										if not (stack[insB[pc]] == insC[pc]) then pc += insJump[pc] end
										-- @endopcode
									elseif op == o_subk_callself1 then
										-- @opcode 151 subk_callself1
										linePc = pc
										stack[a + 1] = stack[insB[pc]] - insC[pc]
										callDepth += 1
										if callDepth > MAX_CALL_DEPTH then
											callDepth -= 1
											error(`{module.chunkname or currentChunkname}:{currentLine()}: stack overflow`, 0)
										end
										envStackTop += 1
										envStack[envStackTop] = envCell
										stack[a] = runInner(module, proto, upvals, envCell, stack, 1, a + 1)
										envStack[envStackTop] = nil
										envStackTop -= 1
										callDepth -= 1
										lineTable = insLine
										currentEnvCell = envCell
										-- @endopcode
									elseif op == o_mulnum then
										-- @opcode 10 mulnum
										stack[a] = stack[insB[pc]] * stack[insC[pc]]
										-- @endopcode
									elseif op == o_sub_gettablek then
										-- @opcode 131 sub_gettablek
										linePc = pc
										stack[a] = stack[insB[pc]] - stack[insC[pc]][insAux[pc]]
										-- @endopcode
									else
										linePc = pc
										error(`Lamia VM: unhandled opcode {op} ('{Constants.OP_NAME[op]}') at pc {pc}`)
									end
								else
									if op == o_getupval_move then
										-- @opcode 127 getupval_move
										local uv = upvals[insB[pc]]
										stack[a] = if uv.closed then uv.value else uv.stack[uv.index]
										stack[insC[pc]] = stack[insAux[pc]]
										-- @endopcode
									elseif op == o_eq then
										-- @opcode 70 eq
										linePc = pc
										stack[a] = stack[insB[pc]] == stack[insC[pc]]
										-- @endopcode
									elseif op == o_divk then
										-- @opcode 22 divk
										linePc = pc
										stack[a] = stack[insB[pc]] / insC[pc]
										-- @endopcode
									elseif op == o_mulk then
										-- @opcode 14 mulk
										linePc = pc
										stack[a] = stack[insB[pc]] * insC[pc]
										-- @endopcode
									elseif op == o_move3 then
										-- @opcode 149 move3
										stack[a] = stack[insB[pc]]
										stack[a + 1] = stack[insC[pc]]
										stack[a + 2] = stack[insAux[pc]]
										-- @endopcode
									else
										linePc = pc
										error(`Lamia VM: unhandled opcode {op} ('{Constants.OP_NAME[op]}') at pc {pc}`)
									end
								end
							end
						else
							if op < 99 then
								if op < 89 then
									if op == o_gettable_jlt then
										-- @opcode 138 gettable_jlt
										linePc = pc
										if not (stack[a] < stack[insB[pc]][stack[insC[pc]]]) then pc += insJump[pc] end
										-- @endopcode
									elseif op == o_setlist then
										-- @opcode 111 setlist
										linePc = pc
										local list = stack[a]
										local b = insB[pc]
										local startIndex = insAux[pc]
										local n
										if insC[pc] == 0 then
											n = top - b
										else
											n = insC[pc] - 1
										end
										for i = 1, n do
											list[startIndex + i - 1] = stack[b + i - 1]
										end
										-- @endopcode
									elseif op == o_self then
										-- @opcode 89 self
										linePc = pc
										local obj = stack[insB[pc]]
										stack[a + 1] = obj
										stack[a] = obj[insC[pc]]
										-- @endopcode
									elseif op == o_add_settablek then
										-- @opcode 137 add_settablek
										linePc = pc
										stack[a][insAux[pc]] = stack[insB[pc]] + stack[insC[pc]]
										-- @endopcode
									elseif op == o_callnative3 then
										-- @opcode 101 callnative3
										linePc = pc
										local c = insC[pc]
										if c == 2 then
											stack[a] = stack[a](stack[a + 1], stack[a + 2], stack[a + 3])
										elseif c == 1 then
											stack[a](stack[a + 1], stack[a + 2], stack[a + 3])
										elseif c == 3 then
											stack[a], stack[a + 1] = stack[a](stack[a + 1], stack[a + 2], stack[a + 3])
										elseif c == 4 then
											stack[a], stack[a + 1], stack[a + 2] = stack[a](stack[a + 1], stack[a + 2], stack[a + 3])
										elseif c == 5 then
											stack[a], stack[a + 1], stack[a + 2], stack[a + 3] = stack[a](stack[a + 1], stack[a + 2], stack[a + 3])
										else
											local rets = table.pack(stack[a](stack[a + 1], stack[a + 2], stack[a + 3]))
											local resultCount = if c == 0 then rets.n else c - 1
											for i = 1, resultCount do stack[a + i - 1] = rets[i] end
											if c == 0 then top = a + resultCount end
										end
										lineTable = insLine
										-- @endopcode
									elseif op == o_mul_gettablek2 then
										-- @opcode 141 mul_gettablek2
										linePc = pc
										local k = insAux[pc]
										stack[a] = stack[insB[pc]][k] * stack[insC[pc]][k]
										-- @endopcode
									else
										linePc = pc
										error(`Lamia VM: unhandled opcode {op} ('{Constants.OP_NAME[op]}') at pc {pc}`)
									end
								else
									if op < 94 then
										if op == o_forloop then
											-- @opcode 36 forloop
											local step = stack[a + 2]
											local index = stack[a] + step
											local limit = stack[a + 1]
											local cont = if step >= 0 then index <= limit else index >= limit
											if cont then
												stack[a] = index
												stack[a + 3] = index
												pc += insJump[pc]
											end
											-- @endopcode
										elseif op == o_divnum then
											-- @opcode 19 divnum
											stack[a] = stack[insB[pc]] / stack[insC[pc]]
											-- @endopcode
										elseif op == o_gettablek_mul then
											-- @opcode 133 gettablek_mul
											linePc = pc
											stack[a] = stack[insB[pc]][insAux[pc]] * stack[insC[pc]]
											-- @endopcode
										elseif op == o_lt then
											-- @opcode 68 lt
											linePc = pc
											stack[a] = stack[insB[pc]] < stack[insC[pc]]
											-- @endopcode
										elseif op == o_gettablek_pair then
											-- @opcode 160 gettablek_pair
											linePc = pc
											local t = stack[insB[pc]]
											stack[a] = t[insC[pc]]
											stack[a + 1] = t[insAux[pc]]
											-- @endopcode
										else
											linePc = pc
											error(`Lamia VM: unhandled opcode {op} ('{Constants.OP_NAME[op]}') at pc {pc}`)
										end
									else
										if op == o_divnumk then
											-- @opcode 20 divnumk
											stack[a] = stack[insB[pc]] / insC[pc]
											-- @endopcode
										elseif op == o_subk_move then
											-- @opcode 150 subk_move
											linePc = pc
											stack[a] = stack[insB[pc]] - insAux[pc]
											stack[a + 1] = stack[insC[pc]]
											-- @endopcode
										elseif op == o_add_gettablek2 then
											-- @opcode 143 add_gettablek2
											linePc = pc
											local k = insAux[pc]
											stack[a] = stack[insB[pc]][k] + stack[insC[pc]][k]
											-- @endopcode
										elseif op == o_modk then
											-- @opcode 18 modk
											linePc = pc
											stack[a] = stack[insB[pc]] % insC[pc]
											-- @endopcode
										elseif op == o_jumpifnotgek then
											-- @opcode 61 jumpifnotgek
											linePc = pc
											if not (stack[insB[pc]] >= insC[pc]) then pc += insJump[pc] end
											-- @endopcode
										else
											linePc = pc
											error(`Lamia VM: unhandled opcode {op} ('{Constants.OP_NAME[op]}') at pc {pc}`)
										end
									end
								end
							else
								if op < 119 then
									if op < 106 then
										if op == o_gt then
											-- @opcode 72 gt
											linePc = pc
											stack[a] = stack[insB[pc]] > stack[insC[pc]]
											-- @endopcode
										elseif op == o_forgprep then
											-- @opcode 114 forgprep
											linePc = pc
											local iterand = stack[a]
											if type(iterand) ~= "function" then
												local mt = getmetatable(iterand :: any)
												if mt and (mt :: any).__iter then
													local f, s, c = (mt :: any).__iter(iterand)
													lineTable = insLine
													stack[a] = f
													stack[a + 1] = s
													stack[a + 2] = c
												elseif mt and (mt :: any).__call then
												elseif type(iterand) == "table" then
													stack[a] = next
													stack[a + 1] = iterand
													stack[a + 2] = nil
												else
													error(`attempt to iterate over a {type(iterand)} value`, 0)
												end
											end
											pc += insJump[pc]
											-- @endopcode
										elseif op == o_add_gettable2 then
											-- @opcode 140 add_gettable2
											linePc = pc
											stack[a] = stack[a] + stack[insB[pc]][stack[insC[pc]]][stack[insAux[pc]]]
											-- @endopcode
										elseif op == o_subrk then
											-- @opcode 31 subrk
											linePc = pc
											stack[a] = insB[pc] - stack[insC[pc]]
											-- @endopcode
										elseif op == o_mul_gettable then
											-- @opcode 129 mul_gettable
											linePc = pc
											stack[a] = stack[insB[pc]] * stack[insC[pc]][stack[insAux[pc]]]
											-- @endopcode
										elseif op == o_add3 then
											-- @opcode 154 add3
											linePc = pc
											stack[a] = stack[insB[pc]] + stack[insC[pc]] + stack[insAux[pc]]
											-- @endopcode
										elseif op == o_jumpnumifnotgt then
											-- @opcode 42 jumpnumifnotgt
											if not (stack[insB[pc]] > stack[insC[pc]]) then pc += insJump[pc] end
											-- @endopcode
										else
											linePc = pc
											error(`Lamia VM: unhandled opcode {op} ('{Constants.OP_NAME[op]}') at pc {pc}`)
										end
									else
										if op < 112 then
											if op == o_len then
												-- @opcode 93 len
												linePc = pc
												stack[a] = #stack[insB[pc]]
												-- @endopcode
											elseif op == o_jumpnumifnotgtk then
												-- @opcode 48 jumpnumifnotgtk
												if not (stack[insB[pc]] > insC[pc]) then pc += insJump[pc] end
												-- @endopcode
											elseif op == o_setupval then
												-- @opcode 88 setupval
												local uv = upvals[insB[pc]]
												if uv.closed then
													uv.value = stack[a]
												else
													uv.stack[uv.index] = stack[a]
												end
												-- @endopcode
											elseif op == o_le then
												-- @opcode 69 le
												linePc = pc
												stack[a] = stack[insB[pc]] <= stack[insC[pc]]
												-- @endopcode
											elseif op == o_ge then
												-- @opcode 73 ge
												linePc = pc
												stack[a] = stack[insB[pc]] >= stack[insC[pc]]
												-- @endopcode
											elseif op == o_sub_settable then
												-- @opcode 159 sub_settable
												linePc = pc
												stack[a][stack[insB[pc]]] = stack[insC[pc]] - stack[insAux[pc]]
												-- @endopcode
											else
												linePc = pc
												error(`Lamia VM: unhandled opcode {op} ('{Constants.OP_NAME[op]}') at pc {pc}`)
											end
										else
											if op == o_powk then
												-- @opcode 30 powk
												linePc = pc
												stack[a] = stack[insB[pc]] ^ insC[pc]
												-- @endopcode
											elseif op == o_subnum then
												-- @opcode 6 subnum
												stack[a] = stack[insB[pc]] - stack[insC[pc]]
												-- @endopcode
											elseif op == o_jumpnumifnotltk then
												-- @opcode 44 jumpnumifnotltk
												if not (stack[insB[pc]] < insC[pc]) then pc += insJump[pc] end
												-- @endopcode
											elseif op == o_concat then
												-- @opcode 90 concat
												linePc = pc
												local acc = stack[insB[pc]]
												for i = insB[pc] + 1, insC[pc] do
													acc ..= stack[i]
												end
												stack[a] = acc
												-- @endopcode
											elseif op == o_callnative0 then
												-- @opcode 98 callnative0
												linePc = pc
												local c = insC[pc]
												if c == 2 then
													stack[a] = stack[a]()
												elseif c == 1 then
													stack[a]()
												elseif c == 3 then
													stack[a], stack[a + 1] = stack[a]()
												elseif c == 4 then
													stack[a], stack[a + 1], stack[a + 2] = stack[a]()
												elseif c == 5 then
													stack[a], stack[a + 1], stack[a + 2], stack[a + 3] = stack[a]()
												else
													local rets = table.pack(stack[a]())
													local resultCount = if c == 0 then rets.n else c - 1
													for i = 1, resultCount do stack[a + i - 1] = rets[i] end
													if c == 0 then top = a + resultCount end
												end
												lineTable = insLine
												-- @endopcode
											elseif op == o_pow then
												-- @opcode 29 pow
												linePc = pc
												stack[a] = stack[insB[pc]] ^ stack[insC[pc]]
												-- @endopcode
											elseif op == o_eqnum then
												-- @opcode 64 eqnum
												stack[a] = stack[insB[pc]] == stack[insC[pc]]
												-- @endopcode
											else
												linePc = pc
												error(`Lamia VM: unhandled opcode {op} ('{Constants.OP_NAME[op]}') at pc {pc}`)
											end
										end
									end
								else
									if op < 141 then
										if op < 129 then
											if op < 124 then
												if op == o_modnumk then
													-- @opcode 16 modnumk
													stack[a] = stack[insB[pc]] % insC[pc]
													-- @endopcode
												elseif op == o_forprep then
													-- @opcode 112 forprep
													linePc = pc
													local index = tonumber(stack[a])
													local limit = tonumber(stack[a + 1])
													local step = tonumber(stack[a + 2])
													if index == nil then error("'for' initial value must be a number", 0) end
													if limit == nil then error("'for' limit must be a number", 0) end
													if step == nil then error("'for' step must be a number", 0) end
													stack[a] = index - step
													stack[a + 1] = limit
													stack[a + 2] = step
													pc += insJump[pc]
													-- @endopcode
												elseif op == o_jumpifnotlek then
													-- @opcode 57 jumpifnotlek
													linePc = pc
													if not (stack[insB[pc]] <= insC[pc]) then pc += insJump[pc] end
													-- @endopcode
												elseif op == o_setglobal then
													-- @opcode 95 setglobal
													linePc = pc
													envCell[1][insC[pc]] = stack[a]
													-- @endopcode
												elseif op == o_modnum then
													-- @opcode 15 modnum
													stack[a] = stack[insB[pc]] % stack[insC[pc]]
													-- @endopcode
												else
													linePc = pc
													error(`Lamia VM: unhandled opcode {op} ('{Constants.OP_NAME[op]}') at pc {pc}`)
												end
											else
												if op == o_jumpnumifnotne then
													-- @opcode 41 jumpnumifnotne
													if not (stack[insB[pc]] ~= stack[insC[pc]]) then pc += insJump[pc] end
													-- @endopcode
												elseif op == o_forgloop1 then
													-- @opcode 115 forgloop1
													linePc = pc
													local first = stack[a](stack[a + 1], stack[a + 2])
													lineTable = insLine
													if first ~= nil then
														stack[a + 2] = first
														stack[a + 3] = first
														pc += insJump[pc]
													end
													-- @endopcode
												elseif op == o_jumpnumifnotlek then
													-- @opcode 45 jumpnumifnotlek
													if not (stack[insB[pc]] <= insC[pc]) then pc += insJump[pc] end
													-- @endopcode
												elseif op == o_ne then
													-- @opcode 71 ne
													linePc = pc
													stack[a] = stack[insB[pc]] ~= stack[insC[pc]]
													-- @endopcode
												elseif op == o_duptable then
													-- @opcode 97 duptable
													stack[a] = table.clone(insAux[pc])
													-- @endopcode
												else
													linePc = pc
													error(`Lamia VM: unhandled opcode {op} ('{Constants.OP_NAME[op]}') at pc {pc}`)
												end
											end
										else
											if op < 135 then
												if op == o_closeupvals then
													-- @opcode 110 closeupvals
													if openUpvals ~= nil then
														for reg, cell in openUpvals do
															if reg >= a then
																cell.value = stack[reg]
																cell.closed = true
																openUpvals[reg] = nil
															end
														end
													end
													-- @endopcode
												elseif op == o_newvararg then
													-- @opcode 108 newvararg
													local b = insB[pc]
													if b == 0 then
														for i = 1, nvarargs do
															stack[a + i - 1] = varargs[i]
														end
														top = a + nvarargs
													else
														local want = b - 1
														for i = 1, want do
															stack[a + i - 1] = varargs[i]
														end
													end
													-- @endopcode
												elseif op == o_getglobalreuse then
													-- @opcode 84 getglobalreuse
													linePc = pc
													local currentEnv = envCell[1]
													if currentEnv == initialEnv and getmetatable(currentEnv) == nil then
														stack[a] = stack[insB[pc]]
													else
														stack[a] = currentEnv[insAux[pc]]
													end
													-- @endopcode
												elseif op == o_not then
													-- @opcode 92 not
													stack[a] = not stack[insB[pc]]
													-- @endopcode
												elseif op == o_jumpnumifnotge then
													-- @opcode 43 jumpnumifnotge
													if not (stack[insB[pc]] >= stack[insC[pc]]) then pc += insJump[pc] end
													-- @endopcode
												elseif op == o_muladdnumk then
													-- @opcode 12 muladdnumk
													stack[a] = stack[a] + stack[insB[pc]] * insC[pc]
													-- @endopcode
												else
													linePc = pc
													error(`Lamia VM: unhandled opcode {op} ('{Constants.OP_NAME[op]}') at pc {pc}`)
												end
											else
												if op == o_jumpnumifnotlt then
													-- @opcode 38 jumpnumifnotlt
													if not (stack[insB[pc]] < stack[insC[pc]]) then pc += insJump[pc] end
													-- @endopcode
												elseif op == o_jumpnumifnotle then
													-- @opcode 171 jumpnumifnotle
													if not (stack[insB[pc]] <= stack[insC[pc]]) then pc += insJump[pc] end
													-- @endopcode
												elseif op == o_jumpnumifnotgek then
													-- @opcode 49 jumpnumifnotgek
													if not (stack[insB[pc]] >= insC[pc]) then pc += insJump[pc] end
													-- @endopcode
												elseif op == o_idivk then
													-- @opcode 26 idivk
													linePc = pc
													stack[a] = stack[insB[pc]] // insC[pc]
													-- @endopcode
												elseif op == o_forgloop then
													-- @opcode 117 forgloop
													linePc = pc
													local iterfn = stack[a]
													local nvars = insAux[pc]
													if nvars == 3 then
														local first, second, third = iterfn(stack[a + 1], stack[a + 2])
														lineTable = insLine
														if first ~= nil then
															stack[a + 2] = first
															stack[a + 3] = first
															stack[a + 4] = second
															stack[a + 5] = third
															pc += insJump[pc]
														end
													elseif nvars == 4 then
														local first, second, third, fourth = iterfn(stack[a + 1], stack[a + 2])
														lineTable = insLine
														if first ~= nil then
															stack[a + 2] = first
															stack[a + 3] = first
															stack[a + 4] = second
															stack[a + 5] = third
															stack[a + 6] = fourth
															pc += insJump[pc]
														end
													elseif nvars == 5 then
														local first, second, third, fourth, fifth = iterfn(stack[a + 1], stack[a + 2])
														lineTable = insLine
														if first ~= nil then
															stack[a + 2] = first
															stack[a + 3] = first
															stack[a + 4] = second
															stack[a + 5] = third
															stack[a + 6] = fourth
															stack[a + 7] = fifth
															pc += insJump[pc]
														end
													else
														local rets = table.pack(iterfn(stack[a + 1], stack[a + 2]))
														lineTable = insLine
														local first = rets[1]
														if first ~= nil then
															stack[a + 2] = first
															for i = 1, nvars do
																stack[a + 2 + i] = rets[i]
															end
															pc += insJump[pc]
														end
													end
													-- @endopcode
												elseif op == o_idiv then
													-- @opcode 25 idiv
													linePc = pc
													stack[a] = stack[insB[pc]] // stack[insC[pc]]
													-- @endopcode
												else
													linePc = pc
													error(`Lamia VM: unhandled opcode {op} ('{Constants.OP_NAME[op]}') at pc {pc}`)
												end
											end
										end
									else
										if op < 153 then
											if op < 147 then
												if op == o_getimport3 then
													-- @opcode 86 getimport3
													linePc = pc
													stack[a] = envCell[1][insB[pc]][insC[pc]][insAux[pc]]
													-- @endopcode
												elseif op == o_jumpnumifnoteq then
													-- @opcode 40 jumpnumifnoteq
													if not (stack[insB[pc]] == stack[insC[pc]]) then pc += insJump[pc] end
													-- @endopcode
												elseif op == o_jumpnumifnotnek then
													-- @opcode 47 jumpnumifnotnek
													if not (stack[insB[pc]] ~= insC[pc]) then pc += insJump[pc] end
													-- @endopcode
												elseif op == o_nenum then
													-- @opcode 65 nenum
													stack[a] = stack[insB[pc]] ~= stack[insC[pc]]
													-- @endopcode
												elseif op == o_ltnum then
													-- @opcode 62 ltnum
													stack[a] = stack[insB[pc]] < stack[insC[pc]]
													-- @endopcode
												elseif op == o_lenum then
													-- @opcode 63 lenum
													stack[a] = stack[insB[pc]] <= stack[insC[pc]]
													-- @endopcode
												else
													linePc = pc
													error(`Lamia VM: unhandled opcode {op} ('{Constants.OP_NAME[op]}') at pc {pc}`)
												end
											else
												if op == o_gtnum then
													-- @opcode 66 gtnum
													stack[a] = stack[insB[pc]] > stack[insC[pc]]
													-- @endopcode
												elseif op == o_genum then
													-- @opcode 67 genum
													stack[a] = stack[insB[pc]] >= stack[insC[pc]]
													-- @endopcode
												elseif op == o_idivnum then
													-- @opcode 23 idivnum
													stack[a] = stack[insB[pc]] // stack[insC[pc]]
													-- @endopcode
												elseif op == o_pownum then
													-- @opcode 27 pownum
													stack[a] = stack[insB[pc]] ^ stack[insC[pc]]
													-- @endopcode
												elseif op == o_idivnumk then
													-- @opcode 24 idivnumk
													stack[a] = stack[insB[pc]] // insC[pc]
													-- @endopcode
												elseif op == o_pownumk then
													-- @opcode 28 pownumk
													stack[a] = stack[insB[pc]] ^ insC[pc]
													-- @endopcode
												else
													linePc = pc
													error(`Lamia VM: unhandled opcode {op} ('{Constants.OP_NAME[op]}') at pc {pc}`)
												end
											end
										else
											if op < 159 then
												if op == o_loadnil then
													-- @opcode 82 loadnil
													stack[a] = nil
													-- @endopcode
												elseif op == o_loadbool then
													-- @opcode 94 loadbool
													stack[a] = insB[pc] ~= 0
													-- @endopcode
												elseif op == o_loadk then
													-- @opcode 80 loadk
													stack[a] = insC[pc]
													-- @endopcode
												elseif op == o_loadkx then
													-- @opcode 165 loadkx
													stack[a] = insAux[pc]
													-- @endopcode
												elseif op == o_getglobalx then
													-- @opcode 164 getglobalx
													linePc = pc
													local currentEnv = envCell[1]
													if initialEnv == nil then initialEnv = currentEnv end
													stack[a] = currentEnv[insAux[pc]]
													-- @endopcode
												elseif op == o_setglobalx then
													-- @opcode 166 setglobalx
													linePc = pc
													envCell[1][insAux[pc]] = stack[a]
													-- @endopcode
												else
													linePc = pc
													error(`Lamia VM: unhandled opcode {op} ('{Constants.OP_NAME[op]}') at pc {pc}`)
												end
											else
												if op == o_gettablekx then
													-- @opcode 163 gettablekx
													linePc = pc
													stack[a] = stack[insB[pc]][insAux[pc]]
													-- @endopcode
												elseif op == o_settablekx then
													-- @opcode 168 settablekx
													linePc = pc
													stack[insB[pc]][insAux[pc]] = stack[a]
													-- @endopcode
												elseif op == o_selfx then
													-- @opcode 169 selfx
													linePc = pc
													local obj = stack[insB[pc]]
													stack[a + 1] = obj
													stack[a] = obj[insAux[pc]]
													-- @endopcode
												elseif op == o_getimportx then
													-- @opcode 167 getimportx
													linePc = pc
													stack[a] = envCell[1][insB[pc]][insAux[pc]]
													-- @endopcode
												elseif op == o_gettablen2 then
													-- @opcode 123 gettablen2
													linePc = pc
													stack[a] = stack[insB[pc]][insC[pc]][insAux[pc]]
													-- @endopcode
												elseif op == o_nop then
													-- @opcode 118 nop
													
													-- @endopcode
												else
													linePc = pc
													error(`Lamia VM: unhandled opcode {op} ('{Constants.OP_NAME[op]}') at pc {pc}`)
												end
											end
										end
									end
								end
							end
						end
					end
				end
			end
			-- @dispatch end

			pc += 1
		end

		if not tailcalled then
			if openUpvals == nil then
				table.clear(stack)
				stackPool[#stackPool + 1] = stack
			end
			return
		end
	end
end
runInner = Vm.runProtoInner

return Vm

