--!strict
--!native

local Constants = require("./Constants")
local ConstantPool = require("./ConstantPool")
local IR = require("./IR")

local string_sub = string.sub

type Module = IR.Module
type Proto = IR.Proto
type Insn = IR.Insn
type FastExprNode = IR.FastExprNode
type FastCtrlNode = IR.FastCtrlNode
type FastPlan = IR.FastPlan

local FE = Constants.FAST_EXPR
local FC = Constants.FAST_CTRL
local F_UNOP: { [string]: number } = Constants.FAST_UNOP
local F_BINOP: { [string]: number } = Constants.FAST_BINOP
local F_CMP: { [string]: number } = Constants.FAST_CMP
local BUILTIN_ID = Constants.BUILTIN_ID
local BUILTIN_ROOT = Constants.BUILTIN_ROOT

local MAX_PROTO_LEN = 48
local MAX_SLOTS = 6
local MAX_COMPILE_NODES = 48

local UNSUPPORTED_OPS: { [string]: boolean } = {
	forprep1 = true, forloop1 = true, forprep = true, forloop = true,
	forgprep = true, forgloop1 = true, forgloop2 = true, forgloop = true,
	for_sum_table = true, for_fill_const = true, for_fill_reg = true, for_copy_table = true,
	for_vec_dot = true, for_mulsub_settable = true, for_mul_settable = true,
	for_sub_settable = true, for_matmul_dot = true,
	closure = true, newvararg = true, closeupvals = true,
	setglobal = true, setupval = true, duptable = true,
	getglobalreuse = true, getimport3 = true, self = true, concat = true,
	addk_jump = true, gettable_jlt = true, gettable_jeqk = true,
	fastcall3 = true, fastcall_void2 = true, fastcall_void3 = true,
	add_settablek = true, mul_settable = true, sub_settable = true, mulsub_settable = true,
	gettable_settable = true,
}

local BRANCH_OPS: { [string]: boolean } = {
	jumpif = true, jumpifnot = true,
	jumpifnoteq = true, jumpifnotne = true, jumpifnotlt = true, jumpifnotle = true, jumpifnotgt = true, jumpifnotge = true,
	jumpifnoteqk = true, jumpifnotnek = true, jumpifnotltk = true, jumpifnotlek = true, jumpifnotgtk = true, jumpifnotgek = true,
	jumpnumifnoteq = true, jumpnumifnotne = true, jumpnumifnotlt = true, jumpnumifnotle = true, jumpnumifnotgt = true, jumpnumifnotge = true,
	jumpnumifnoteqk = true, jumpnumifnotnek = true, jumpnumifnotltk = true, jumpnumifnotlek = true, jumpnumifnotgtk = true, jumpnumifnotgek = true,
}

type SymVal = {
	id: number,
	tag: number,
	readsHeap: boolean,
	impure: boolean,
	pending: boolean?,
	tblFieldsK: { number }?,
	tblFieldsV: { SymVal }?,
	constBuiltinId: number?,
}

local FastProto = {}

local function isCheapLeaf(s: SymVal): boolean
	local t = s.tag
	return t == FE.SLOT or t == FE.CONST
end

local function lowerProto(
	module: Module,
	proto: Proto,
	pool: ConstantPool.Pool,
	writtenGlobals: { [any]: boolean },
	hasEnvEscape: boolean,
	usedRoots: { [string]: boolean }
): FastPlan?
	local code = proto.code
	local count = #code
	local numparams = proto.numparams
	if proto.isvararg or numparams > 4 or count < 1 or count > MAX_PROTO_LEN then
		return nil
	end

	local constants = module.constants
	local hasTailSelf = false
	local hasTailCall = false
	local allRetOne = true
	local usesEnv = false
	local usesSelf = false

	for pc = 1, count do
		local insn = code[pc]
		local op = insn.op
		if UNSUPPORTED_OPS[op] then
			return nil
		end
		if op == "jump" or BRANCH_OPS[op] then
			local dst = insn.target
			if dst == nil or dst <= pc or dst > count + 1 then
				return nil
			end
		elseif op == "return" then
			local b = insn.b or 1
			if b == 0 or b > 3 then
				return nil
			end
			if b ~= 2 then
				allRetOne = false
			end
		elseif op == "tailcall" then
			hasTailCall = true
			allRetOne = false
			if (insn.b or 1) > 5 then
				return nil
			end
		elseif op == "tailself" then
			hasTailSelf = true
			usesSelf = true
			if (insn.b or 1) > 5 then
				return nil
			end
		elseif op == "callself" or op == "subk_callself1" then
			usesSelf = true
		elseif op == "getglobal" or op == "getimport" or op == "getimport_call1" or op == "getimport_call2" then
			usesEnv = true
		end
	end

	if hasTailSelf and (not allRetOne or hasTailCall or numparams < 1) then
		return nil
	end

	local exprs: { FastExprNode } = {}
	local ctrls: { FastCtrlNode } = {}
	local pendingRoots: { string } = {}

	local function addExpr(node: FastExprNode): number
		local id = #exprs + 1
		exprs[id] = node
		return id
	end

	local function addCtrl(node: FastCtrlNode): number
		local id = #ctrls + 1
		ctrls[id] = node
		return id
	end

	local function mkSlot(slotIdx: number): SymVal
		return { id = addExpr({ tag = FE.SLOT, a = slotIdx }), tag = FE.SLOT, readsHeap = false, impure = false }
	end

	local function mkConstIdx(kIdx: number, builtinId: number?): SymVal
		return {
			id = addExpr({ tag = FE.CONST, a = kIdx }),
			tag = FE.CONST,
			readsHeap = false,
			impure = false,
			constBuiltinId = builtinId,
		}
	end

	local function mkConstVal(v: IR.ScalarConstant): SymVal
		if v == nil then
			return mkConstIdx(0, nil)
		end
		return mkConstIdx(ConstantPool.intern(pool, v), nil)
	end

	local function mkUpval(ui1: number): SymVal
		return { id = addExpr({ tag = FE.UPVAL, a = ui1 }), tag = FE.UPVAL, readsHeap = true, impure = false }
	end

	local function mkUpvalField(ui1: number, kIdx: number): SymVal
		return { id = addExpr({ tag = FE.UPVAL_FIELD, a = ui1, b = kIdx }), tag = FE.UPVAL_FIELD, readsHeap = true, impure = false }
	end

	local function mkGlobal(kIdx: number): SymVal
		return { id = addExpr({ tag = FE.GLOBAL, a = kIdx }), tag = FE.GLOBAL, readsHeap = true, impure = false }
	end

	local function mkIndex(t: SymVal, k: SymVal, kConstIdx: number?): SymVal
		if t.tag == FE.SLOT and kConstIdx ~= nil then
			local slotIdx = exprs[t.id].a :: number
			return {
				id = addExpr({ tag = FE.SLOT_FIELD, a = slotIdx, b = kConstIdx }),
				tag = FE.SLOT_FIELD,
				readsHeap = true,
				impure = false,
			}
		end
		return {
			id = addExpr({ tag = FE.INDEX, a = t.id, b = k.id }),
			tag = FE.INDEX,
			readsHeap = true,
			impure = t.impure or k.impure,
		}
	end

	local function mkUn(opStr: string, a: SymVal): SymVal
		return {
			id = addExpr({ tag = FE.UNOP, a = F_UNOP[opStr], b = a.id }),
			tag = FE.UNOP,
			readsHeap = a.readsHeap,
			impure = a.impure,
		}
	end

	local function mkBin(opStr: string, a: SymVal, b: SymVal): SymVal
		return {
			id = addExpr({ tag = FE.BINOP, a = F_BINOP[opStr], b = a.id, c = b.id }),
			tag = FE.BINOP,
			readsHeap = a.readsHeap or b.readsHeap,
			impure = a.impure or b.impure,
		}
	end

	local function mkMulAdd(isSub: boolean, a: SymVal, b: SymVal, c: SymVal): SymVal
		local tag = if isSub then FE.MULSUB else FE.MULADD
		return {
			id = addExpr({ tag = tag, a = a.id, b = b.id, c = c.id }),
			tag = tag,
			readsHeap = a.readsHeap or b.readsHeap or c.readsHeap,
			impure = a.impure or b.impure or c.impure,
		}
	end

	local function mkFast1(bid: number, a: SymVal): SymVal
		pendingRoots[#pendingRoots + 1] = BUILTIN_ROOT[bid]
		return {
			id = addExpr({ tag = FE.FAST1, a = bid, b = a.id }),
			tag = FE.FAST1,
			readsHeap = true,
			impure = true,
		}
	end

	local function mkFast2(bid: number, a: SymVal, b: SymVal): SymVal
		pendingRoots[#pendingRoots + 1] = BUILTIN_ROOT[bid]
		return {
			id = addExpr({ tag = FE.FAST2, a = bid, b = a.id, c = b.id }),
			tag = FE.FAST2,
			readsHeap = true,
			impure = true,
		}
	end

	local function mkSelfCall(args: { SymVal }): SymVal
		local ids: { number } = {}
		for i = 1, #args do ids[i] = args[i].id end
		return {
			id = addExpr({ tag = FE.SELF_CALL, list = ids }),
			tag = FE.SELF_CALL,
			readsHeap = true,
			impure = true,
		}
	end

	local function mkCall(callee: SymVal, args: { SymVal }): SymVal
		local ids: { number } = {}
		for i = 1, #args do ids[i] = args[i].id end
		return {
			id = addExpr({ tag = FE.CALL, a = callee.id, list = ids }),
			tag = FE.CALL,
			readsHeap = true,
			impure = true,
		}
	end

	local function mkArr(elems: { SymVal }): SymVal
		local ids: { number } = {}
		local readsHeap = false
		local impure = false
		for i = 1, #elems do
			local ei = elems[i]
			ids[i] = ei.id
			if ei.readsHeap then readsHeap = true end
			if ei.impure then impure = true end
		end
		return {
			id = addExpr({ tag = FE.ARR, list = ids }),
			tag = FE.ARR,
			readsHeap = readsHeap,
			impure = impure,
		}
	end

	local function mkMap(keys: { number }, vals: { SymVal }): SymVal
		local valIds: { number } = {}
		local readsHeap = false
		local impure = false
		for i = 1, #vals do
			valIds[i] = vals[i].id
			if vals[i].readsHeap then readsHeap = true end
			if vals[i].impure then impure = true end
		end
		return {
			id = addExpr({ tag = FE.MAP, list = keys, list2 = valIds }),
			tag = FE.MAP,
			readsHeap = readsHeap,
			impure = impure,
		}
	end

	local function resolveCleanGlobal(kIdx: number): number?
		if hasEnvEscape then return nil end
		local name = constants[kIdx]
		if type(name) ~= "string" or writtenGlobals[name] then return nil end
		return BUILTIN_ID[name]
	end

	local function resolveCleanImport(rootK: number, fieldK: number): number?
		if hasEnvEscape then return nil end
		local root = constants[rootK]
		local field = constants[fieldK]
		if type(root) ~= "string" or type(field) ~= "string" or writtenGlobals[root] then
			return nil
		end
		return BUILTIN_ID[`{root}.{field}`]
	end

	local function countRegReadsFrom(r: number, fromPc: number): number
		local reads = 0
		for q = fromPc, count do
			local insn = code[q]
			local op = insn.op
			local a = insn.a or 0
			local b = insn.b or 0
			local c = insn.c or 0
			local aux = insn.aux or 0
			local readsR = false
			local writesOnlyR = false

			if op == "move" or op == "neg" or op == "not" or op == "len"
				or op == "addk" or op == "subk" or op == "mulk" or op == "divk" or op == "idivk" or op == "modk" or op == "powk"
				or op == "addnumk" or op == "subnumk" or op == "mulnumk" or op == "divnumk" or op == "idivnumk" or op == "modnumk" or op == "pownumk"
				or op == "mulk_addk" or op == "gettablek" or op == "gettablen" or op == "gettablek2"
				or op == "gettablek_pair" or op == "subk_callself1" or op == "fastcall1" or op == "fastcall2k" then
				readsR = b == r
				writesOnlyR = a == r or (op == "gettablek_pair" and a + 1 == r)
			elseif op == "subrk" or op == "divrk" then
				readsR = c == r
				writesOnlyR = a == r
			elseif op == "add" or op == "sub" or op == "mul" or op == "div" or op == "idiv" or op == "mod" or op == "pow"
				or op == "addnum" or op == "subnum" or op == "mulnum" or op == "divnum" or op == "idivnum" or op == "modnum" or op == "pownum"
				or op == "eq" or op == "ne" or op == "lt" or op == "le" or op == "gt" or op == "ge"
				or op == "eqnum" or op == "nenum" or op == "ltnum" or op == "lenum" or op == "gtnum" or op == "genum"
				or op == "gettable" or op == "muladdk" or op == "add_gettablek" or op == "sub_gettablek" or op == "mul_gettablek"
				or op == "gettablek_mul" or op == "mul_gettablek2" or op == "sub_gettablek2" or op == "add_gettablek2"
				or op == "subk_move" or op == "fastcall2" then
				readsR = b == r or c == r
				writesOnlyR = a == r or (op == "subk_move" and a + 1 == r)
			elseif op == "muladdnumk" then
				readsR = a == r or b == r
				writesOnlyR = false
			elseif op == "muladd" or op == "mulsub" or op == "add3" or op == "mul3" or op == "gettable2"
				or op == "add_gettable" or op == "mul_gettable" then
				readsR = b == r or c == r or aux == r
				writesOnlyR = a == r
			elseif op == "addk_gettable" then
				readsR = b == r or c == r
				writesOnlyR = a == r
			elseif op == "move2" then
				readsR = b == r or aux == r
				writesOnlyR = a == r or c == r
			elseif op == "move3" then
				readsR = b == r or c == r or aux == r
				writesOnlyR = a == r or a + 1 == r or a + 2 == r
			elseif op == "getupval_move" then
				readsR = aux == r
				writesOnlyR = a == r or c == r
			elseif op == "getupval_move2" then
				readsR = c == r or aux == r
				writesOnlyR = a == r or a + 1 == r or a + 2 == r
			elseif op == "getupval_move_load" then
				readsR = c == r
				writesOnlyR = a == r or a + 1 == r or a + 2 == r
			elseif op == "loadn" or op == "loadk" or op == "loadnil" or op == "loadbool"
				or op == "getupval" or op == "getupval_gettablek" or op == "getglobal"
				or op == "getimport" or op == "newtable" then
				writesOnlyR = a == r
			elseif op == "loadv2" then
				writesOnlyR = a == r or c == r
			elseif op == "settablek" or op == "settablen" then
				readsR = a == r or b == r
			elseif op == "settable" then
				readsR = a == r or b == r or c == r
			elseif op == "setlist" then
				local n = c - 1
				readsR = a == r or (r >= b and r < b + n)
			elseif op == "getimport_call1" then
				readsR = c == r
				writesOnlyR = a == r
			elseif op == "getimport_call2" then
				readsR = a + 1 == r or a + 2 == r
				writesOnlyR = a == r
			elseif op == "jumpif" or op == "jumpifnot" then
				if a == r then reads += 1 end
			elseif BRANCH_OPS[op] then
				local isK = string_sub(op, -1) == "k"
				if b == r or (not isK and c == r) then reads += 1 end
			elseif op == "call" or op == "callinternal" or op == "callself"
				or op == "callnative0" or op == "callnative1" or op == "callnative2" or op == "callnative3" then
				local argc = if op == "callnative0" then 0
					elseif op == "callnative1" then 1
					elseif op == "callnative2" then 2
					elseif op == "callnative3" then 3
					elseif b == 0 then 8
					else b - 1
				if (op ~= "callself" and a == r) or (r >= a + 1 and r <= a + argc) then reads += 1 end
				if c >= 2 and r >= a and r < a + c - 1 then
					if reads > 0 then return reads end
					return 0
				end
			elseif op == "return" then
				if b >= 2 and r >= a and r < a + b - 1 then reads += 1 end
				return reads
			elseif op == "tailcall" or op == "tailself" then
				local argc = if b == 0 then 8 else b - 1
				if (op == "tailcall" and a == r) or (r >= a + 1 and r <= a + argc) then reads += 1 end
				return reads
			end
			if readsR then reads += 1 end
			if writesOnlyR and not readsR then
				return reads
			end
		end
		return reads
	end

	local nodeBudget = MAX_COMPILE_NODES
	local aborted = false
	local firstLine = code[1].line or 0

	local function copySym(sym: { [number]: SymVal }): { [number]: SymVal }
		local out: { [number]: SymVal } = {}
		for k, v in sym do out[k] = v end
		return out
	end

	local compileFrom: (startPc: number, symIn: { [number]: SymVal }, nextSlotIn: number, lastOpenAIn: number?, openExprIn: SymVal?) -> number?

	compileFrom = function(startPc: number, symIn: { [number]: SymVal }, nextSlotIn: number, lastOpenAIn: number?, openExprIn: SymVal?): number?
		if aborted then return nil end
		nodeBudget -= 1
		if nodeBudget < 0 then
			aborted = true
			return nil
		end

		local sym = copySym(symIn)
		local nextSlot = nextSlotIn
		local lastOpenA = lastOpenAIn
		local openExpr = openExprIn
		local stmts: { FastCtrlNode } = {}
		local pc = startPc

		local function getR(r: number): SymVal
			local e = sym[r]
			if e == nil then return mkConstVal(nil) end
			if e.pending then
				aborted = true
				return mkConstVal(nil)
			end
			return e
		end

		local function wrapStmts(contCtrl: number): number
			local cur = contCtrl
			for i = #stmts, 1, -1 do
				local st = stmts[i]
				st.e = cur
				cur = addCtrl(st)
			end
			return cur
		end

		local function maybeLetMultiUse(r: number, nextPc: number): number?
			local e = sym[r]
			if e == nil or isCheapLeaf(e) or e.pending then return nil end
			if countRegReadsFrom(r, nextPc) > 1 then
				if nextSlot > MAX_SLOTS then
					aborted = true
					return nil
				end
				local slotIdx = nextSlot
				sym[r] = mkSlot(slotIdx)
				local rest = compileFrom(nextPc, sym, nextSlot + 1, nil, nil)
				if rest == nil then return nil end
				local letCtrl = addCtrl({ tag = FC.LET, a = slotIdx, b = e.id, c = rest, line = code[nextPc - 1].line or firstLine })
				return wrapStmts(letCtrl)
			end
			return nil
		end

		local function materializeHeapBefore(curPc: number, curLine: number, skipBinLhsForA: number?): number?
			for r, e in sym do
				if not isCheapLeaf(e) and not e.pending and e.readsHeap then
					if skipBinLhsForA ~= nil and curPc + 1 <= count then
						local nop = code[curPc + 1].op
						if (nop == "add" or nop == "sub" or nop == "mul" or nop == "div")
							and code[curPc + 1].b == r and code[curPc + 1].c == skipBinLhsForA
							and countRegReadsFrom(r, curPc + 1) == 1 then
							continue
						end
					end
					if countRegReadsFrom(r, curPc + 1) > 0 then
						if nextSlot > MAX_SLOTS then
							aborted = true
							return nil
						end
						local slotIdx = nextSlot
						sym[r] = mkSlot(slotIdx)
						local rest = compileFrom(curPc, sym, nextSlot + 1, lastOpenA, openExpr)
						if rest == nil then return nil end
						return wrapStmts(addCtrl({ tag = FC.LET, a = slotIdx, b = e.id, c = rest, line = curLine }))
					end
				end
			end
			return nil
		end

		while pc <= count do
			if aborted then return nil end
			local insn = code[pc]
			local op = insn.op
			local a = insn.a or 0
			local b = insn.b or 0
			local c = insn.c or 0
			local aux = insn.aux or 0
			local line = insn.line or firstLine

			if op == "nop" then
				pc += 1
			elseif op == "jump" then
				pc = insn.target :: number
			elseif op == "move" then
				sym[a] = getR(b)
				pc += 1
			elseif op == "move2" then
				local eb, ex = getR(b), getR(aux)
				sym[a] = eb
				sym[c] = ex
				pc += 1
			elseif op == "move3" then
				local eb, ec, ex = getR(b), getR(c), getR(aux)
				sym[a] = eb
				sym[a + 1] = ec
				sym[a + 2] = ex
				pc += 1
			elseif op == "loadn" then
				sym[a] = mkConstVal(c)
				pc += 1
			elseif op == "loadk" then
				sym[a] = mkConstIdx(aux, nil)
				pc += 1
			elseif op == "loadnil" then
				sym[a] = mkConstVal(nil)
				pc += 1
			elseif op == "loadbool" then
				sym[a] = mkConstVal(b ~= 0)
				pc += 1
			elseif op == "loadv2" then
				sym[a] = mkConstIdx(b, nil)
				sym[c] = mkConstIdx(aux, nil)
				pc += 1

			elseif op == "neg" then
				sym[a] = mkUn("-", getR(b))
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "not" then
				sym[a] = mkUn("not", getR(b))
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "len" then
				sym[a] = mkUn("#", getR(b))
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1

			elseif op == "add" or op == "addnum" then
				sym[a] = mkBin("+", getR(b), getR(c))
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "sub" or op == "subnum" then
				sym[a] = mkBin("-", getR(b), getR(c))
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "mul" or op == "mulnum" then
				sym[a] = mkBin("*", getR(b), getR(c))
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "div" or op == "divnum" then
				sym[a] = mkBin("/", getR(b), getR(c))
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "idiv" or op == "idivnum" then
				sym[a] = mkBin("//", getR(b), getR(c))
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "mod" or op == "modnum" then
				sym[a] = mkBin("%", getR(b), getR(c))
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "pow" or op == "pownum" then
				sym[a] = mkBin("^", getR(b), getR(c))
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1

			elseif op == "addk" or op == "addnumk" then
				sym[a] = mkBin("+", getR(b), mkConstIdx(c, nil))
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "subk" or op == "subnumk" then
				sym[a] = mkBin("-", getR(b), mkConstIdx(c, nil))
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "mulk" or op == "mulnumk" then
				sym[a] = mkBin("*", getR(b), mkConstIdx(c, nil))
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "divk" or op == "divnumk" then
				sym[a] = mkBin("/", getR(b), mkConstIdx(c, nil))
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "idivk" or op == "idivnumk" then
				sym[a] = mkBin("//", getR(b), mkConstIdx(c, nil))
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "modk" or op == "modnumk" then
				sym[a] = mkBin("%", getR(b), mkConstIdx(c, nil))
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "powk" or op == "pownumk" then
				sym[a] = mkBin("^", getR(b), mkConstIdx(c, nil))
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "subrk" then
				sym[a] = mkBin("-", mkConstIdx(b, nil), getR(c))
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "divrk" then
				sym[a] = mkBin("/", mkConstIdx(b, nil), getR(c))
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "subk_move" then
				local eb, ec = getR(b), getR(c)
				sym[a] = mkBin("-", eb, mkConstIdx(aux, nil))
				sym[a + 1] = ec
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1

			elseif op == "muladd" then
				sym[a] = mkMulAdd(false, getR(b), getR(c), getR(aux))
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "mulsub" then
				sym[a] = mkMulAdd(true, getR(b), getR(c), getR(aux))
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "muladdk" then
				sym[a] = mkMulAdd(false, getR(b), mkConstIdx(aux, nil), getR(c))
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "muladdnumk" then
				sym[a] = mkBin("+", getR(a), mkBin("*", getR(b), mkConstIdx(c, nil)))
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "mulk_addk" then
				sym[a] = mkBin("+", mkBin("*", getR(b), mkConstIdx(c, nil)), mkConstIdx(aux, nil))
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "add3" then
				sym[a] = mkBin("+", mkBin("+", getR(b), getR(c)), getR(aux))
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "mul3" then
				sym[a] = mkBin("*", mkBin("*", getR(b), getR(c)), getR(aux))
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1

			elseif op == "eq" or op == "eqnum" then
				sym[a] = mkBin("==", getR(b), getR(c))
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "ne" or op == "nenum" then
				sym[a] = mkBin("~=", getR(b), getR(c))
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "lt" or op == "ltnum" then
				sym[a] = mkBin("<", getR(b), getR(c))
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "le" or op == "lenum" then
				sym[a] = mkBin("<=", getR(b), getR(c))
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "gt" or op == "gtnum" then
				sym[a] = mkBin(">", getR(b), getR(c))
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "ge" or op == "genum" then
				sym[a] = mkBin(">=", getR(b), getR(c))
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1

			elseif op == "gettable" then
				sym[a] = mkIndex(getR(b), getR(c), nil)
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "gettablek" then
				sym[a] = mkIndex(getR(b), mkConstIdx(aux, nil), aux)
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "gettablen" then
				local kIdx = ConstantPool.intern(pool, c + 1)
				sym[a] = mkIndex(getR(b), mkConstIdx(kIdx, nil), kIdx)
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "gettable2" then
				sym[a] = mkIndex(mkIndex(getR(b), getR(c), nil), getR(aux), nil)
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "gettablek2" then
				sym[a] = mkIndex(mkIndex(getR(b), mkConstIdx(c, nil), c), mkConstIdx(aux, nil), aux)
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "gettablen2" then
				local k1 = ConstantPool.intern(pool, c + 1)
				local k2 = ConstantPool.intern(pool, aux + 1)
				sym[a] = mkIndex(mkIndex(getR(b), mkConstIdx(k1, nil), k1), mkConstIdx(k2, nil), k2)
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "addk_gettable" then
				sym[a] = mkIndex(getR(b), mkBin("+", getR(c), mkConstIdx(aux, nil)), nil)
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "gettablek_pair" then
				local eb = getR(b)
				sym[a] = mkIndex(eb, mkConstIdx(c, nil), c)
				sym[a + 1] = mkIndex(eb, mkConstIdx(aux, nil), aux)
				local m1 = maybeLetMultiUse(a, pc + 1)
				if m1 ~= nil then
					return m1
				end
				local m2 = maybeLetMultiUse(a + 1, pc + 1)
				if m2 ~= nil then
					return m2
				end
				pc += 1
			elseif op == "add_gettable" then
				sym[a] = mkBin("+", getR(b), mkIndex(getR(c), getR(aux), nil))
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "mul_gettable" then
				sym[a] = mkBin("*", getR(b), mkIndex(getR(c), getR(aux), nil))
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "add_gettablek" then
				sym[a] = mkBin("+", getR(b), mkIndex(getR(c), mkConstIdx(aux, nil), aux))
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "sub_gettablek" then
				sym[a] = mkBin("-", getR(b), mkIndex(getR(c), mkConstIdx(aux, nil), aux))
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "mul_gettablek" then
				sym[a] = mkBin("*", getR(b), mkIndex(getR(c), mkConstIdx(aux, nil), aux))
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "gettablek_mul" then
				sym[a] = mkBin("*", mkIndex(getR(b), mkConstIdx(aux, nil), aux), getR(c))
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "mul_gettablek2" then
				sym[a] = mkBin("*", mkIndex(getR(b), mkConstIdx(aux, nil), aux), mkIndex(getR(c), mkConstIdx(aux, nil), aux))
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "sub_gettablek2" then
				sym[a] = mkBin("-", mkIndex(getR(b), mkConstIdx(aux, nil), aux), mkIndex(getR(c), mkConstIdx(aux, nil), aux))
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "add_gettablek2" then
				sym[a] = mkBin("+", mkIndex(getR(b), mkConstIdx(aux, nil), aux), mkIndex(getR(c), mkConstIdx(aux, nil), aux))
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1

			elseif op == "getupval" then
				sym[a] = mkUpval(b + 1)
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "getupval_gettablek" then
				sym[a] = mkUpvalField(b + 1, c)
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "getupval_move" then
				local ex = getR(aux)
				sym[a] = mkUpval(b + 1)
				sym[c] = ex
				local m1 = maybeLetMultiUse(a, pc + 1)
				if m1 ~= nil then
					return m1
				end
				local m2 = maybeLetMultiUse(c, pc + 1)
				if m2 ~= nil then
					return m2
				end
				pc += 1
			elseif op == "getupval_move2" then
				local ec, ex = getR(c), getR(aux)
				sym[a] = mkUpval(b + 1)
				sym[a + 1] = ec
				sym[a + 2] = ex
				local m1 = maybeLetMultiUse(a, pc + 1)
				if m1 ~= nil then
					return m1
				end
				local m2 = maybeLetMultiUse(a + 1, pc + 1)
				if m2 ~= nil then
					return m2
				end
				local m3 = maybeLetMultiUse(a + 2, pc + 1)
				if m3 ~= nil then
					return m3
				end
				pc += 1
			elseif op == "getupval_move_load" then
				local ec = getR(c)
				sym[a] = mkUpval(b + 1)
				sym[a + 1] = ec
				sym[a + 2] = mkConstIdx(aux, nil)
				local m1 = maybeLetMultiUse(a, pc + 1)
				if m1 ~= nil then
					return m1
				end
				local m2 = maybeLetMultiUse(a + 1, pc + 1)
				if m2 ~= nil then
					return m2
				end
				pc += 1
			elseif op == "getglobal" then
				local bid = resolveCleanGlobal(aux)
				if bid ~= nil then
					pendingRoots[#pendingRoots + 1] = BUILTIN_ROOT[bid]
					sym[a] = { id = addExpr({ tag = FE.GLOBAL, a = aux }), tag = FE.GLOBAL, readsHeap = true, impure = false, constBuiltinId = bid }
				else
					sym[a] = mkGlobal(aux)
				end
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "getimport" then
				local bid = resolveCleanImport(b, aux)
				if bid ~= nil then
					pendingRoots[#pendingRoots + 1] = BUILTIN_ROOT[bid]
					local e = mkIndex(mkGlobal(b), mkConstIdx(aux, nil), aux)
					e.constBuiltinId = bid
					sym[a] = e
				else
					sym[a] = mkIndex(mkGlobal(b), mkConstIdx(aux, nil), aux)
				end
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1

			elseif op == "newtable" then
				sym[a] = { id = 0, tag = 0, readsHeap = false, impure = false, pending = true, tblFieldsK = {}, tblFieldsV = {} }
				pc += 1
			elseif op == "setlist" then
				local tbl = sym[a]
				if tbl == nil or not tbl.pending or #(tbl.tblFieldsK :: { number }) > 0 or aux ~= 1 or c < 2 or c > 5 then
					aborted = true
					return nil
				end
				local elems: { SymVal } = {}
				for i = 0, c - 2 do
					elems[i + 1] = getR(b + i)
				end
				sym[a] = mkArr(elems)
				local m = maybeLetMultiUse(a, pc + 1)
				if m ~= nil then
					return m
				end
				pc += 1
			elseif op == "settablek" or op == "settablen" then
				local keyIdx = if op == "settablek" then aux else ConstantPool.intern(pool, c + 1)
				local tbl = sym[b]
				if tbl ~= nil and tbl.pending then
					local ks = tbl.tblFieldsK :: { number }
					local vs = tbl.tblFieldsV :: { SymVal }
					if #ks >= 3 then
						aborted = true
						return nil
					end
					ks[#ks + 1] = keyIdx
					vs[#vs + 1] = getR(a)
					pc += 1
				else
					if tbl ~= nil and (tbl.tag == FE.ARR or tbl.tag == FE.MAP) then
						aborted = true
						return nil
					end
					local mh = materializeHeapBefore(pc, line)
					if mh ~= nil then return mh end
					if aborted then return nil end
					stmts[#stmts + 1] = { tag = FC.SET_FIELD, a = getR(b).id, b = keyIdx, c = getR(a).id, line = line }
					pc += 1
				end
			elseif op == "settable" then
				local mh = materializeHeapBefore(pc, line)
				if mh ~= nil then return mh end
				if aborted then return nil end
				stmts[#stmts + 1] = { tag = FC.SET_INDEX, a = getR(b).id, b = getR(c).id, c = getR(a).id, line = line }
				pc += 1

			elseif op == "fastcall1" or op == "fastcall2" or op == "fastcall2k"
				or op == "getimport_call1" or op == "getimport_call2" then
				local mh = materializeHeapBefore(pc, line, a)
				if mh ~= nil then return mh end
				if aborted then return nil end
				local callE: SymVal
				if op == "fastcall1" then
					callE = mkFast1(c, getR(b))
				elseif op == "fastcall2" then
					callE = mkFast2(aux, getR(b), getR(c))
				elseif op == "fastcall2k" then
					callE = mkFast2(aux, getR(b), mkConstIdx(c, nil))
				elseif op == "getimport_call1" then
					local bid = resolveCleanImport(b, aux)
					if bid ~= nil then
						callE = mkFast1(bid, getR(c))
					else
						callE = mkCall(mkIndex(mkGlobal(b), mkConstIdx(aux, nil), aux), { getR(c) })
					end
				else
					local bid = resolveCleanImport(b, c)
					if bid ~= nil then
						callE = mkFast2(bid, getR(a + 1), getR(a + 2))
					else
						callE = mkCall(mkIndex(mkGlobal(b), mkConstIdx(c, nil), c), { getR(a + 1), getR(a + 2) })
					end
				end
				if nextSlot > MAX_SLOTS then
					aborted = true
					return nil
				end
				local slotIdx = nextSlot
				sym[a] = mkSlot(slotIdx)
				local rest = compileFrom(pc + 1, sym, nextSlot + 1, nil, nil)
				if rest == nil then return nil end
				return wrapStmts(addCtrl({ tag = FC.LET, a = slotIdx, b = callE.id, c = rest, line = line }))

			elseif op == "subk_callself1" then
				local mh = materializeHeapBefore(pc, line, a)
				if mh ~= nil then return mh end
				if aborted then return nil end
				local callE = mkSelfCall({ mkBin("-", getR(b), mkConstIdx(c, nil)) })
				local nxtOp = if pc + 1 <= count then code[pc + 1].op else ""
				local canInline = countRegReadsFrom(a, pc + 1) == 1 and (
					nxtOp == "return" or nxtOp == "tailself" or nxtOp == "subk_callself1"
					or ((nxtOp == "add" or nxtOp == "sub" or nxtOp == "mul" or nxtOp == "div")
						and (code[pc + 1].b == a or (code[pc + 1].c == a and not getR(code[pc + 1].b :: number).impure)))
				)
				if canInline then
					sym[a] = callE
					sym[a + 1] = mkConstVal(nil)
					pc += 1
				else
					if nextSlot > MAX_SLOTS then
						aborted = true
						return nil
					end
					local slotIdx = nextSlot
					sym[a] = mkSlot(slotIdx)
					sym[a + 1] = mkConstVal(nil)
					local rest = compileFrom(pc + 1, sym, nextSlot + 1, nil, nil)
					if rest == nil then return nil end
					return wrapStmts(addCtrl({ tag = FC.LET, a = slotIdx, b = callE.id, c = rest, line = line }))
				end

			elseif op == "call" or op == "callinternal" or op == "callself"
				or op == "callnative0" or op == "callnative1" or op == "callnative2" or op == "callnative3" then
				local mh = materializeHeapBefore(pc, line, a)
				if mh ~= nil then return mh end
				if aborted then return nil end
				local isSelf = op == "callself"
				if (op == "call" or op == "callinternal") and b == 0 then
					if openExpr == nil or lastOpenA == nil or (c ~= 1 and c ~= 2) then
						aborted = true
						return nil
					end
					local fixedN = lastOpenA - a - 1
					if fixedN < 0 or fixedN > 2 then
						aborted = true
						return nil
					end
					local fixedIds: { number } = {}
					for i = 1, fixedN do fixedIds[i] = getR(a + i).id end
					local calleeId = getR(a).id
					local openId = openExpr.id
					openExpr = nil
					lastOpenA = nil
					if c == 1 then
						stmts[#stmts + 1] = { tag = FC.VOID_OPEN_CALL, a = calleeId, b = openId, list = fixedIds, line = line }
						pc += 1
					else
						if nextSlot > MAX_SLOTS then
							aborted = true
							return nil
						end
						local slotIdx = nextSlot
						sym[a] = mkSlot(slotIdx)
						local rest = compileFrom(pc + 1, sym, nextSlot + 1, nil, nil)
						if rest == nil then return nil end
						return wrapStmts(addCtrl({
							tag = FC.LET_OPEN_CALL,
							a = slotIdx,
							b = calleeId,
							c = openId,
							d = rest,
							list = fixedIds,
							line = line,
						}))
					end
				else
					local argc = if op == "callnative0" then 0
						elseif op == "callnative1" then 1
						elseif op == "callnative2" then 2
						elseif op == "callnative3" then 3
						else b - 1
					if argc < 0 or argc > 4 then
						aborted = true
						return nil
					end
					local nxtOp = if pc + 1 <= count then code[pc + 1].op else ""
					local nxtB = if pc + 1 <= count then (code[pc + 1].b or 0) else -1
					local feedsOpenConsumer = (c == 0) and (
						(isSelf and allRetOne and not hasTailCall and nxtOp == "tailself" and nxtB == 0)
						or ((nxtOp == "tailcall" or nxtOp == "call" or nxtOp == "callinternal") and nxtB == 0)
					)
					if c ~= 1 and c ~= 2 and not feedsOpenConsumer then
						aborted = true
						return nil
					end

					local args: { SymVal } = {}
					for i = 1, argc do
						local raw = sym[a + i]
						if raw ~= nil and raw.pending then
							if countRegReadsFrom(a + i, pc + 1) > 0 then
								aborted = true
								return nil
							end
							local ks = raw.tblFieldsK :: { number }
							local vs = raw.tblFieldsV :: { SymVal }
							args[i] = if #ks == 0 then mkArr({}) else mkMap(ks, vs)
						else
							args[i] = getR(a + i)
						end
					end

					local callE: SymVal
					if isSelf then
						callE = mkSelfCall(args)
					else
						local calleeE = getR(a)
						if calleeE.constBuiltinId ~= nil and argc == 1 then
							callE = mkFast1(calleeE.constBuiltinId, args[1])
						elseif calleeE.constBuiltinId ~= nil and argc == 2 then
							callE = mkFast2(calleeE.constBuiltinId, args[1], args[2])
						else
							callE = mkCall(calleeE, args)
						end
					end

					if c == 0 and (nxtOp == "tailcall" or nxtOp == "call" or nxtOp == "callinternal") and nxtB == 0 then
						openExpr = callE
						lastOpenA = a
						pc += 1
					elseif c == 1 then
						stmts[#stmts + 1] = { tag = FC.VOID_CALL, a = callE.id, line = line }
						pc += 1
					else
						local canInline = countRegReadsFrom(a, pc + 1) == 1 and (
							nxtOp == "return" or nxtOp == "tailself"
							or ((nxtOp == "add" or nxtOp == "sub" or nxtOp == "mul" or nxtOp == "div")
								and (code[pc + 1].b == a or (code[pc + 1].c == a and not getR(code[pc + 1].b :: number).impure)))
						)
						if canInline then
							sym[a] = callE
							lastOpenA = if c == 0 then a else nil
							pc += 1
						else
							if nextSlot > MAX_SLOTS then
								aborted = true
								return nil
							end
							local slotIdx = nextSlot
							sym[a] = mkSlot(slotIdx)
							local rest = compileFrom(pc + 1, sym, nextSlot + 1, if c == 0 then a else nil, nil)
							if rest == nil then return nil end
							return wrapStmts(addCtrl({ tag = FC.LET, a = slotIdx, b = callE.id, c = rest, line = line }))
						end
					end
				end

			elseif BRANCH_OPS[op] then
				local dst = insn.target :: number
				local fallCtrl = compileFrom(pc + 1, sym, nextSlot, nil, nil)
				if fallCtrl == nil then return nil end
				local targetCtrl = compileFrom(dst, sym, nextSlot, nil, nil)
				if targetCtrl == nil then return nil end

				local cmpId: number
				local condAId: number
				local condBId: number = 0
				local trueCtrl: number
				local falseCtrl: number

				if op == "jumpif" then
					cmpId = F_CMP.truthy
					condAId = getR(a).id
					trueCtrl = targetCtrl
					falseCtrl = fallCtrl
				elseif op == "jumpifnot" then
					cmpId = F_CMP.truthy
					condAId = getR(a).id
					trueCtrl = fallCtrl
					falseCtrl = targetCtrl
				else
					local isK = string_sub(op, -1) == "k"
					local rhsE = if isK then mkConstIdx(c, nil) else getR(c)
					condAId = getR(b).id
					condBId = rhsE.id
					if op == "jumpifnoteq" or op == "jumpifnoteqk" or op == "jumpnumifnoteq" or op == "jumpnumifnoteqk" then
						cmpId = F_CMP["=="]
					elseif op == "jumpifnotne" or op == "jumpifnotnek" or op == "jumpnumifnotne" or op == "jumpnumifnotnek" then
						cmpId = F_CMP["~="]
					elseif op == "jumpifnotlt" or op == "jumpifnotltk" or op == "jumpnumifnotlt" or op == "jumpnumifnotltk" then
						cmpId = F_CMP["<"]
					elseif op == "jumpifnotle" or op == "jumpifnotlek" or op == "jumpnumifnotle" or op == "jumpnumifnotlek" then
						cmpId = F_CMP["<="]
					elseif op == "jumpifnotgt" or op == "jumpifnotgtk" or op == "jumpnumifnotgt" or op == "jumpnumifnotgtk" then
						cmpId = F_CMP[">"]
					else
						cmpId = F_CMP[">="]
					end
					trueCtrl = fallCtrl
					falseCtrl = targetCtrl
				end
				return wrapStmts(addCtrl({
					tag = FC.IF,
					a = cmpId,
					b = condAId,
					c = condBId,
					d = trueCtrl,
					e = falseCtrl,
					line = line,
				}))

			elseif op == "return" then
				if b == 1 then
					return wrapStmts(addCtrl({ tag = FC.RET0, line = line }))
				elseif b == 2 then
					return wrapStmts(addCtrl({ tag = FC.RET1, a = getR(a).id, line = line }))
				else
					return wrapStmts(addCtrl({ tag = FC.RET2, a = getR(a).id, b = getR(a + 1).id, line = line }))
				end

			elseif op == "tailcall" then
				if b == 0 then
					if openExpr == nil or lastOpenA == nil then
						aborted = true
						return nil
					end
					local fixedN = lastOpenA - a - 1
					if fixedN < 0 or fixedN > 2 then
						aborted = true
						return nil
					end
					local fixedIds: { number } = {}
					for i = 1, fixedN do fixedIds[i] = getR(a + i).id end
					return wrapStmts(addCtrl({
						tag = FC.TAILCALL_OPEN,
						a = getR(a).id,
						b = openExpr.id,
						list = fixedIds,
						line = line,
					}))
				end
				local argc = b - 1
				local argIds: { number } = {}
				for i = 1, argc do
					local raw = sym[a + i]
					if raw ~= nil and raw.pending then
						local ks = raw.tblFieldsK :: { number }
						local vs = raw.tblFieldsV :: { SymVal }
						argIds[i] = (if #ks == 0 then mkArr({}) else mkMap(ks, vs)).id
					else
						argIds[i] = getR(a + i).id
					end
				end
				local calleeE = getR(a)
				if calleeE.constBuiltinId ~= nil and argc == 1 then
					return wrapStmts(addCtrl({
						tag = FC.TAILCALL,
						a = -calleeE.constBuiltinId,
						list = argIds,
						line = line,
					}))
				elseif calleeE.constBuiltinId ~= nil and argc == 2 then
					return wrapStmts(addCtrl({
						tag = FC.TAILCALL,
						a = -calleeE.constBuiltinId,
						list = argIds,
						line = line,
					}))
				end
				return wrapStmts(addCtrl({
					tag = FC.TAILCALL,
					a = calleeE.id,
					list = argIds,
					line = line,
				}))

			elseif op == "tailself" then
				local argc: number
				if b == 0 then
					if lastOpenA == nil then
						aborted = true
						return nil
					end
					argc = lastOpenA - a
				else
					argc = b - 1
				end
				if argc < 0 or argc > 4 then
					aborted = true
					return nil
				end
				local argIds: { number } = {}
				for i = 1, argc do argIds[i] = getR(a + i).id end
				return wrapStmts(addCtrl({ tag = FC.TAILSELF, list = argIds, line = line }))

			else
				aborted = true
				return nil
			end
		end

		return wrapStmts(addCtrl({ tag = FC.RET0, line = firstLine }))
	end

	local initSym: { [number]: SymVal } = {}
	for i = 0, numparams - 1 do
		initSym[i] = mkSlot(i + 1)
	end
	local rootCtrl = compileFrom(1, initSym, numparams + 1, nil, nil)
	if aborted or rootCtrl == nil then
		return nil
	end

	for _, r in pendingRoots do
		usedRoots[r] = true
	end

	local actualUsesEnv = false
	if usesEnv then
		local seenE: { [number]: boolean } = {}
		local function markExpr(eid: number?)
			if eid == nil or eid <= 0 or seenE[eid] then return end
			seenE[eid] = true
			local e = exprs[eid]
			if e == nil then return end
			local t = e.tag
			if t == FE.GLOBAL then
				actualUsesEnv = true
				return
			elseif t == FE.INDEX then
				markExpr(e.a)
				markExpr(e.b)
			elseif t == FE.UNOP or t == FE.FAST1 then
				markExpr(e.b)
			elseif t == FE.BINOP or t == FE.FAST2 then
				markExpr(e.b)
				markExpr(e.c)
			elseif t == FE.MULADD or t == FE.MULSUB then
				markExpr(e.a)
				markExpr(e.b)
				markExpr(e.c)
			elseif t == FE.SELF_CALL or t == FE.ARR then
				if e.list ~= nil then
					for _, x in e.list do markExpr(x) end
				end
			elseif t == FE.CALL then
				markExpr(e.a)
				if e.list ~= nil then
					for _, x in e.list do markExpr(x) end
				end
			elseif t == FE.MAP then
				if e.list2 ~= nil then
					for _, x in e.list2 do markExpr(x) end
				end
			end
		end
		for _, c in ctrls do
			local t = c.tag
			if t == FC.RET1 then
				markExpr(c.a)
			elseif t == FC.RET2 then
				markExpr(c.a)
				markExpr(c.b)
			elseif t == FC.TAILCALL then
				if (c.a or 0) > 0 then markExpr(c.a) end
				if c.list ~= nil then
					for _, x in c.list do markExpr(x) end
				end
			elseif t == FC.TAILCALL_OPEN or t == FC.VOID_OPEN_CALL then
				markExpr(c.a)
				markExpr(c.b)
				if c.list ~= nil then
					for _, x in c.list do markExpr(x) end
				end
			elseif t == FC.TAILSELF then
				if c.list ~= nil then
					for _, x in c.list do markExpr(x) end
				end
			elseif t == FC.IF then
				markExpr(c.b)
				markExpr(c.c)
			elseif t == FC.LET then
				markExpr(c.b)
			elseif t == FC.LET_OPEN_CALL then
				markExpr(c.b)
				markExpr(c.c)
				if c.list ~= nil then
					for _, x in c.list do markExpr(x) end
				end
			elseif t == FC.VOID_CALL then
				markExpr(c.a)
			elseif t == FC.SET_FIELD then
				markExpr(c.a)
				markExpr(c.c)
			elseif t == FC.SET_INDEX then
				markExpr(c.a)
				markExpr(c.b)
				markExpr(c.c)
			end
		end
	end

	local pureLeaf = not usesSelf and not actualUsesEnv and proto.numupvals == 0 and not hasTailSelf
	local usesBuiltins = #pendingRoots > 0
	local flags = (if hasTailSelf then 1 else 0)
		+ (if pureLeaf then 2 else 0)
		+ (if actualUsesEnv then 4 else 0)
		+ (if usesSelf then 8 else 0)
		+ (if usesBuiltins then 16 else 0)

	return {
		exprs = exprs,
		ctrls = ctrls,
		rootCtrl = rootCtrl,
		firstLine = firstLine,
		flags = flags,
	}
end

function FastProto.lowerModule(
	module: Module,
	pool: ConstantPool.Pool,
	writtenGlobals: { [any]: boolean },
	hasEnvEscape: boolean,
	usesFenv: boolean,
	capturedByChild: { [number]: boolean },
	usedRoots: { [string]: boolean }
)
	if usesFenv then
		return
	end
	for pid, proto in module.protos do
		if not capturedByChild[pid] then
			proto.fastPlan = lowerProto(module, proto, pool, writtenGlobals, hasEnvEscape, usedRoots)
		end
	end
end

return FastProto
