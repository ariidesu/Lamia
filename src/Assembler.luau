--!strict
--!native

local Constants = require("./Constants")
local ConstantPool = require("./ConstantPool")
local Buffer = require("./Buffer")
local IR = require("./IR")
local FastProto = require("./FastProto")

local bit32_band = bit32.band
local bit32_extract = bit32.extract
local table_create = table.create
local table_sort = table.sort

type Insn = IR.Insn
type Proto = IR.Proto
type Module = IR.Module
type FastPlan = IR.FastPlan

local Assembler = {}

local OP = Constants.OP
local AD_FORM = Constants.AD_FORM
local encodeInsn = Constants.encodeInsn
local FE = Constants.FAST_EXPR
local FC = Constants.FAST_CTRL
local BUILTIN_ROOT = Constants.BUILTIN_ROOT

local CHAIN_LIMIT = 64

local BRANCH_SET: { [string]: boolean } = {
	jumpif = true, jumpifnot = true,
	jumpifnoteq = true, jumpifnotne = true, jumpifnotlt = true, jumpifnotle = true, jumpifnotgt = true, jumpifnotge = true,
	jumpifnoteqk = true, jumpifnotnek = true, jumpifnotltk = true, jumpifnotlek = true, jumpifnotgtk = true, jumpifnotgek = true,
	jumpnumifnoteq = true, jumpnumifnotne = true, jumpnumifnotlt = true, jumpnumifnotle = true, jumpnumifnotgt = true, jumpnumifnotge = true,
	jumpnumifnoteqk = true, jumpnumifnotnek = true, jumpnumifnotltk = true, jumpnumifnotlek = true, jumpnumifnotgtk = true, jumpnumifnotgek = true,
	gettable_jlt = true, gettable_jeqk = true,
}

local TERMINATOR_SET: { [string]: boolean } = {
	["return"] = true, tailcall = true, tailself = true,
}

local BOUNCED_SET: { [string]: boolean } = {
	call = true, callinternal = true, callself = true,
	callnative0 = true, callnative1 = true, callnative2 = true, callnative3 = true,
	subk_callself1 = true, getimport_call1 = true, getimport_call2 = true,
	forprep1 = true, forprep = true, forgprep = true,
}

local function pack(name: string, a: number, b: number, c: number): number
	local op = OP[name]
	if op == nil then
		error(`Assembler: unknown opcode '{name}'`)
	end
	local word = op + a * 256

	if AD_FORM[name] then
		local d = c
		if d < 0 then
			d += 65536
		end
		word += d * 65536
	else
		word += b * 65536 + c * 16777216
	end
	return word
end

local function computeWordCount(code: { Insn }): number
	local w = 0
	for _, insn in code do
		local _, _, _, _, aux = encodeInsn(insn)
		w += if aux ~= nil then 2 else 1
	end
	return w
end

local function insnReadsReg0(insn: Insn, r: number): boolean
	local op = insn.op
	if op == "nop" or op == "jump" or op == "loadk" or op == "loadn" or op == "loadnil" or op == "loadbool" or op == "loadv2"
		or op == "getglobal" or op == "getimport" or op == "getimport3" or op == "getupval" or op == "newtable"
		or op == "duptable" or op == "closure" or op == "newvararg" then
		return false
	end
	if op == "settable" or op == "settablek" or op == "settablen" or op == "setglobal" or op == "setupval"
		or op == "jumpif" or op == "jumpifnot" or op == "add_settablek" or op == "mul_settable"
		or op == "sub_settable" or op == "mulsub_settable" or op == "gettable_settable"
		or op == "gettable_jlt" or op == "gettable_jeqk" or op == "muladdnumk" or op == "fastcall_void2" then
		if insn.a == r then return true end
	elseif op == "fastcall_void3" then
		local a = insn.a or 0
		if r >= a and r <= a + 2 then return true end
	elseif op == "fastcall3" then
		local b = insn.b or 0
		if r >= b and r <= b + 2 then return true end
	elseif op == "call" or op == "callinternal" or op == "callself" or op == "tailcall" or op == "tailself"
		or op == "callnative0" or op == "callnative1" or op == "callnative2" or op == "callnative3"
		or op == "return" or op == "setlist" or op == "concat" then
		local a = insn.a or 0
		if r >= a then return true end
	elseif op == "getimport_call2" then
		local a = insn.a or 0
		if r == a + 1 or r == a + 2 then return true end
	elseif op == "for_matmul_dot" then
		local aux = insn.aux or 0
		if insn.a == r or insn.b == r then return true end
		if bit32_band(aux, 255) == r or bit32_extract(aux, 8, 8) == r
			or bit32_extract(aux, 16, 8) == r or bit32_extract(aux, 24, 8) == r then
			return true
		end
	elseif op == "for_mul_settable" or op == "for_sub_settable" then
		if bit32_band(insn.aux or 0, 255) == r then return true end
	end
	if Constants.B_KIND[op] == "r" and insn.b == r then return true end
	if Constants.C_KIND[op] == "r" and insn.c == r then return true end
	if Constants.AUX_FMT[op] == "r" and insn.aux == r then return true end
	return false
end

local function computeProtoFlags(proto: Proto, hasLocalCaptures: boolean): number
	local retShape = -1
	local usesEnv = false
	local usesSelf = false
	local hasTailSelf = false
	local hasTailCall = false
	for _, insn in proto.code do
		local op = insn.op
		if op == "return" then
			local b = insn.b or 1
			local s = if b == 1 then 0 elseif b == 2 then 1 elseif b == 3 then 2 else 3
			if retShape == -1 then
				retShape = s
			elseif retShape ~= s then
				retShape = 3
			end
		elseif op == "tailcall" then
			retShape = 3
			hasTailCall = true
		elseif op == "tailself" then
			hasTailSelf = true
			usesSelf = true
		elseif op == "getglobal" or op == "setglobal" or op == "getimport" or op == "getimport3"
			or op == "getimport_call1" or op == "getimport_call2" or op == "getglobalreuse"
			or op == "closure" or op == "fastcall1" or op == "fastcall2" or op == "fastcall2k"
			or op == "fastcall3" or op == "fastcall_void2" or op == "fastcall_void3" then
			usesEnv = true
		elseif op == "callself" or op == "subk_callself1" then
			usesSelf = true
		end
	end
	if retShape == -1 then retShape = 0 end
	return (if hasLocalCaptures then 1 else 0)
		+ (if usesEnv then 2 else 0)
		+ (if usesSelf then 4 else 0)
		+ (if hasTailSelf then 8 else 0)
		+ (if hasTailCall then 16 else 0)
		+ retShape * 32
end

type LoopEntry = {
	lp: number,
	le: number,
	parentLp: number,
	flags: number,
}

local function analyzeStructuredLoops(proto: Proto): { LoopEntry }
	local code = proto.code
	local count = #code
	local loopEnd: { [number]: number } = {}
	local loopKind: { [number]: number } = {}
	local loopOrder: { number } = {}

	for pc = 1, count do
		local insn = code[pc]
		local op = insn.op
		if op == "forprep1" or op == "forprep" or op == "forgprep" then
			local e = insn.target
			if e ~= nil and e > pc and e <= count then
				local ei = code[e]
				local eop = ei.op
				local match = (op == "forprep1" and eop == "forloop1")
					or (op == "forprep" and eop == "forloop")
					or (op == "forgprep" and (eop == "forgloop1" or eop == "forgloop2" or eop == "forgloop"))
				if match and ei.a == insn.a and ei.target == pc + 1 then
					local clean = true
					for q = 1, count do
						if q < pc or q > e then
							local d = code[q].target
							if d ~= nil and d > pc and d <= e then
								clean = false
								break
							end
						end
					end
					if clean then
						loopEnd[pc] = e
						loopKind[pc] = if op == "forprep1" then 1 elseif op == "forprep" then 2 else 3
						loopOrder[#loopOrder + 1] = pc
					end
				end
			end
		end
	end

	local function resolveDest(dst: number): number
		local cur = dst
		local hops = 0
		local visited: { [number]: boolean }? = nil
		while cur <= count do
			local op = code[cur].op
			if op == "nop" then
				cur += 1
			elseif op == "jump" and code[cur].target ~= nil then
				if hops >= 32 then
					if visited == nil then
						visited = {}
					end
					if (visited :: { [number]: boolean })[cur] then
						return cur
					end
					(visited :: { [number]: boolean })[cur] = true
				end
				cur = code[cur].target :: number
			else
				break
			end
			hops += 1
		end
		return cur
	end

	local entries: { LoopEntry } = {}
	for _, lp in loopOrder do
		local le = loopEnd[lp]
		local lk = loopKind[lp]
		local parentLp = 0
		local bestSpan = 1e9
		for _, cand in loopOrder do
			if cand < lp and loopEnd[cand] > le then
				local span = loopEnd[cand] - cand
				if span < bestSpan then
					bestSpan = span
					parentLp = cand
				end
			end
		end

		local readsA = false
		if lk == 1 or lk == 2 then
			local lpA = code[lp].a or 0
			for i = lp + 1, le - 1 do
				if insnReadsReg0(code[i], lpA) then
					readsA = true
					break
				end
			end
		end

		local acyclic = true
		local bodyLen = 0
		for i = lp + 1, le - 1 do
			local insn = code[i]
			local op = insn.op
			if op == "nop" then continue end
			bodyLen += 1
			if bodyLen >= CHAIN_LIMIT - 2 then
				acyclic = false
				break
			end
			if TERMINATOR_SET[op] or BOUNCED_SET[op]
				or op == "forloop1" or op == "forloop" or op == "forgloop1" or op == "forgloop2" or op == "forgloop" then
				acyclic = false
				break
			end
			if (op == "jump" or op == "addk_jump" or BRANCH_SET[op]) and insn.target ~= nil then
				local d = resolveDest(insn.target)
				if d <= i or d > le then
					acyclic = false
					break
				end
			end
		end

		local lflags = lk + (if acyclic then 4 else 0) + (if readsA then 8 else 0)
		entries[#entries + 1] = { lp = lp, le = le, parentLp = parentLp, flags = lflags }
	end
	return entries
end

local function writeFastPlan(plan: FastPlan, buf: Buffer.Buffer)
	Buffer.writeu32(buf, plan.firstLine)
	Buffer.writeu8(buf, plan.flags)
	Buffer.writeu32(buf, plan.rootCtrl)

	Buffer.writeu32(buf, #plan.exprs)
	for _, e in plan.exprs do
		local tag = e.tag
		Buffer.writeu8(buf, tag)
		if tag == FE.SLOT or tag == FE.UPVAL then
			Buffer.writeu8(buf, e.a or 0)
		elseif tag == FE.CONST or tag == FE.GLOBAL then
			Buffer.writeu32(buf, e.a or 0)
		elseif tag == FE.UPVAL_FIELD or tag == FE.SLOT_FIELD then
			Buffer.writeu8(buf, e.a or 0)
			Buffer.writeu32(buf, e.b or 0)
		elseif tag == FE.INDEX then
			Buffer.writeu32(buf, e.a or 0)
			Buffer.writeu32(buf, e.b or 0)
		elseif tag == FE.UNOP or tag == FE.FAST1 then
			Buffer.writeu8(buf, e.a or 0)
			Buffer.writeu32(buf, e.b or 0)
		elseif tag == FE.BINOP or tag == FE.FAST2 then
			Buffer.writeu8(buf, e.a or 0)
			Buffer.writeu32(buf, e.b or 0)
			Buffer.writeu32(buf, e.c or 0)
		elseif tag == FE.MULADD or tag == FE.MULSUB then
			Buffer.writeu32(buf, e.a or 0)
			Buffer.writeu32(buf, e.b or 0)
			Buffer.writeu32(buf, e.c or 0)
		elseif tag == FE.SELF_CALL or tag == FE.ARR then
			local list = e.list :: { number }
			Buffer.writeu8(buf, #list)
			for _, v in list do Buffer.writeu32(buf, v) end
		elseif tag == FE.CALL then
			Buffer.writeu32(buf, e.a or 0)
			local list = e.list :: { number }
			Buffer.writeu8(buf, #list)
			for _, v in list do Buffer.writeu32(buf, v) end
		elseif tag == FE.MAP then
			local keys = e.list :: { number }
			local vals = e.list2 :: { number }
			Buffer.writeu8(buf, #keys)
			for i = 1, #keys do
				Buffer.writeu32(buf, keys[i])
				Buffer.writeu32(buf, vals[i])
			end
		end
	end

	Buffer.writeu32(buf, #plan.ctrls)
	for _, c in plan.ctrls do
		local tag = c.tag
		Buffer.writeu8(buf, tag)
		Buffer.writeu32(buf, c.line or 0)
		if tag == FC.RET0 then
		elseif tag == FC.RET1 then
			Buffer.writeu32(buf, c.a or 0)
		elseif tag == FC.RET2 then
			Buffer.writeu32(buf, c.a or 0)
			Buffer.writeu32(buf, c.b or 0)
		elseif tag == FC.TAILCALL then
			Buffer.writei32(buf, c.a or 0)
			local list = c.list :: { number }
			Buffer.writeu8(buf, #list)
			for _, v in list do Buffer.writeu32(buf, v) end
		elseif tag == FC.TAILCALL_OPEN then
			Buffer.writeu32(buf, c.a or 0)
			Buffer.writeu32(buf, c.b or 0)
			local list = c.list :: { number }
			Buffer.writeu8(buf, #list)
			for _, v in list do Buffer.writeu32(buf, v) end
		elseif tag == FC.TAILSELF then
			local list = c.list :: { number }
			Buffer.writeu8(buf, #list)
			for _, v in list do Buffer.writeu32(buf, v) end
		elseif tag == FC.IF then
			Buffer.writeu8(buf, c.a or 0)
			Buffer.writeu32(buf, c.b or 0)
			Buffer.writeu32(buf, c.c or 0)
			Buffer.writeu32(buf, c.d or 0)
			Buffer.writeu32(buf, c.e or 0)
		elseif tag == FC.LET then
			Buffer.writeu8(buf, c.a or 0)
			Buffer.writeu32(buf, c.b or 0)
			Buffer.writeu32(buf, c.c or 0)
		elseif tag == FC.LET_OPEN_CALL then
			Buffer.writeu8(buf, c.a or 0)
			Buffer.writeu32(buf, c.b or 0)
			Buffer.writeu32(buf, c.c or 0)
			Buffer.writeu32(buf, c.d or 0)
			local list = c.list :: { number }
			Buffer.writeu8(buf, #list)
			for _, v in list do Buffer.writeu32(buf, v) end
		elseif tag == FC.VOID_CALL then
			Buffer.writeu32(buf, c.a or 0)
			Buffer.writeu32(buf, c.e or 0)
		elseif tag == FC.VOID_OPEN_CALL then
			Buffer.writeu32(buf, c.a or 0)
			Buffer.writeu32(buf, c.b or 0)
			Buffer.writeu32(buf, c.e or 0)
			local list = c.list :: { number }
			Buffer.writeu8(buf, #list)
			for _, v in list do Buffer.writeu32(buf, v) end
		elseif tag == FC.SET_FIELD or tag == FC.SET_INDEX then
			Buffer.writeu32(buf, c.a or 0)
			Buffer.writeu32(buf, c.b or 0)
			Buffer.writeu32(buf, c.c or 0)
			Buffer.writeu32(buf, c.e or 0)
		end
	end
end

local function assembleProto(proto: Proto, buf: Buffer.Buffer, hasLocalCaptures: boolean)
	Buffer.writeu32(buf, proto.numparams)
	Buffer.writeu8(buf, if proto.isvararg then 1 else 0)
	Buffer.writeu32(buf, proto.maxstack)
	Buffer.writeu8(buf, computeProtoFlags(proto, hasLocalCaptures))

	Buffer.writeu32(buf, proto.numupvals)
	for i = 1, proto.numupvals do
		local uv = proto.upvals[i]
		Buffer.writeu8(buf, if uv.kind == "local" then 0 else 1)
		Buffer.writeu32(buf, uv.index)
	end

	local code = proto.code
	local totalWords = computeWordCount(code)

	-- Jump offsets are relative to pc + 1; lines are run-length encoded and jumps are sparse.
	local jumpOffsets = table_create(#code, 0)

	Buffer.writeu32(buf, totalWords)
	for i, insn in code do
		if insn.target then
			jumpOffsets[i] = insn.target - i - 1
		end
		local name, a, b, c, aux = encodeInsn(insn)
		Buffer.writeu32(buf, pack(name, a, b, c))
		if aux ~= nil then
			Buffer.writeu32(buf, aux)
		end
	end

	Buffer.writeu32(buf, #code)
	local runs: { number } = {}
	local runLine, runLength = nil :: number?, 0
	for _, insn in code do
		local line = insn.line or 0
		if line == runLine then
			runLength += 1
		else
			if runLine ~= nil then
				runs[#runs + 1] = runLine
				runs[#runs + 1] = runLength
			end
			runLine, runLength = line, 1
		end
	end
	if runLine ~= nil then
		runs[#runs + 1] = runLine
		runs[#runs + 1] = runLength
	end
	Buffer.writeu32(buf, #runs // 2)
	for _, value in runs do
		Buffer.writeu32(buf, value)
	end

	local jumps = 0
	for i = 1, #code do
		if jumpOffsets[i] ~= 0 then jumps += 1 end
	end
	Buffer.writeu32(buf, jumps)
	for i = 1, #code do
		local offset = jumpOffsets[i]
		if offset ~= 0 then
			Buffer.writeu32(buf, i)
			Buffer.writei32(buf, offset)
		end
	end

	local loops = analyzeStructuredLoops(proto)
	Buffer.writeu32(buf, #loops)
	for _, lp in loops do
		Buffer.writeu32(buf, lp.lp)
		Buffer.writeu32(buf, lp.le)
		Buffer.writeu32(buf, lp.parentLp)
		Buffer.writeu8(buf, lp.flags)
	end

	local fastPlan = proto.fastPlan
	if fastPlan ~= nil then
		Buffer.writeu8(buf, 1)
		writeFastPlan(fastPlan, buf)
	else
		Buffer.writeu8(buf, 0)
	end
end

function Assembler.assemble(module: Module): buffer
	local buf = Buffer.writer()

	local constants = module.constants
	local usesFenv = module.usesFenv == true
	local hasEnvEscape = module.hasEnvEscape == true
	if module.usesFenv == nil or module.hasEnvEscape == nil then
		for _, k in constants do
			if k == "getfenv" or k == "setfenv" then
				usesFenv = true
				hasEnvEscape = true
			elseif k == "_G" then
				hasEnvEscape = true
			end
		end
	end

	local writtenGlobals: { [any]: boolean } = {}
	local capturedByChild: { [number]: boolean } = {}
	local usedRoots: { [string]: boolean } = {}
	if module.usedStdlibRoots ~= nil then
		for _, r in module.usedStdlibRoots do usedRoots[r] = true end
	end
	for pid, proto in module.protos do
		for _, insn in proto.code do
			local op = insn.op
			if op == "setglobal" and insn.aux ~= nil then
				writtenGlobals[constants[insn.aux]] = true
			elseif op == "closure" and insn.c ~= nil then
				local child = module.protos[insn.c + 1]
				if child ~= nil then
					for _, desc in child.upvals do
						if desc.kind == "local" then
							capturedByChild[pid] = true
							break
						end
					end
				end
			elseif op == "fastcall1" or op == "fastcall3" or op == "fastcall_void2" then
				local bid = insn.c or 0
				if BUILTIN_ROOT[bid] ~= nil then usedRoots[BUILTIN_ROOT[bid]] = true end
			elseif op == "fastcall2" or op == "fastcall2k" then
				local bid = insn.aux or 0
				if BUILTIN_ROOT[bid] ~= nil then usedRoots[BUILTIN_ROOT[bid]] = true end
			elseif op == "fastcall_void3" then
				local bid = insn.b or 0
				if BUILTIN_ROOT[bid] ~= nil then usedRoots[BUILTIN_ROOT[bid]] = true end
			end
		end
	end

	-- Lower fastPlans before writing the constant pool so interned constants are serialized.
	local pool = ConstantPool.new(constants)
	FastProto.lowerModule(module, pool, writtenGlobals, hasEnvEscape, usesFenv, capturedByChild, usedRoots)

	local rootList: { string } = {}
	for r in usedRoots do rootList[#rootList + 1] = r end
	table_sort(rootList)

	Buffer.writeu32(buf, Constants.MAGIC)
	Buffer.writeu8(buf, Constants.VERSION)
	Buffer.writeu8(buf, (if hasEnvEscape then 1 else 0) + (if usesFenv then 2 else 0))
	Buffer.writeu8(buf, #rootList)
	for _, r in rootList do
		Buffer.writestring(buf, r)
	end

	Buffer.writeu32(buf, #module.constants)
	local function writeScalar(value: IR.ScalarConstant)
		if value == nil then
			Buffer.writeu8(buf, Constants.K_NIL)
		elseif type(value) == "boolean" then
			Buffer.writeu8(buf, Constants.K_BOOLEAN)
			Buffer.writeu8(buf, if value then 1 else 0)
		elseif type(value) == "number" then
			Buffer.writeu8(buf, Constants.K_NUMBER)
			Buffer.writef64(buf, value)
		elseif type(value) == "string" then
			Buffer.writeu8(buf, Constants.K_STRING)
			Buffer.writestring(buf, value)
		else
			error(`Assembler: unsupported scalar constant type '{type(value)}'`)
		end
	end
	for _, k in module.constants do
		if type(k) == "table" and k.kind == "tableTemplate" then
			Buffer.writeu8(buf, Constants.K_TABLE)
			Buffer.writeu32(buf, #k.entries)
			for _, entry in k.entries do
				Buffer.writestring(buf, entry.key)
				writeScalar(entry.value)
			end
		else
			writeScalar(k :: IR.ScalarConstant)
		end
	end

	Buffer.writeu32(buf, #module.protos)
	Buffer.writeu32(buf, module.mainId)
	for pid, proto in module.protos do
		assembleProto(proto, buf, capturedByChild[pid] == true)
	end

	return Buffer.finish(buf)
end

return Assembler
