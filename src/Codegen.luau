--!strict
--!native

local IR = require("./IR")
local TypeInfo = require("./TypeInfo")
local Syntax = require("./vendor/LuauParser/Syntax")

local pcall = pcall
local math_max = math.max
local math_min = math.min
local table_insert = table.insert
local table_remove = table.remove

type Insn = IR.Insn
type Proto = IR.Proto
type Module = IR.Module
type Constant = IR.Constant
type ScalarConstant = IR.ScalarConstant
type AstExpr = Syntax.AstExpr
type AstStat = Syntax.AstStat
type AstStatBlock = Syntax.AstStatBlock
type AstStatIf = Syntax.AstStatIf
type AstStatWhile = Syntax.AstStatWhile
type AstStatRepeat = Syntax.AstStatRepeat
type AstStatFor = Syntax.AstStatFor
type AstStatForIn = Syntax.AstStatForIn
type AstStatAssign = Syntax.AstStatAssign
type AstStatCompoundAssign = Syntax.AstStatCompoundAssign
type AstStatFunction = Syntax.AstStatFunction
type AstStatLocalFunction = Syntax.AstStatLocalFunction
type AstStatLocal = Syntax.AstStatLocal
type AstStatReturn = Syntax.AstStatReturn
type AstExprFunction = Syntax.AstExprFunction
type AstExprCall = Syntax.AstExprCall
type AstExprTable = Syntax.AstExprTable
type AstExprUnary = Syntax.AstExprUnary
type AstExprBinary = Syntax.AstExprBinary
type AstExprIfElse = Syntax.AstExprIfElse
type AstExprInterpString = Syntax.AstExprInterpString
type AstLocal = Syntax.AstLocal
type HotComment = Syntax.HotComment

local Codegen = {}

-- Sentinels distinguish nil and -0.0 from 0.0 in constMap.
local NIL_KEY = newproxy(false)
local NEGATIVE_ZERO_KEY = newproxy(false)
type ConstKey = boolean | number | string | IR.TableTemplate | typeof(NIL_KEY)

export type ProtoState = {
	proto: Proto,
	locals: { [AstLocal]: number },
	localStack: { { al: AstLocal, reg: number, captured: boolean? } },
	top: number,
	parent: ProtoState?,
	breaks: { { Insn } },
	continues: { { Insn } },
	loopClose: { number },
}

export type Codegen = {
	module: Module,
	constMap: { [ConstKey]: number },
	ps: ProtoState,
	stateStack: { ProtoState },
	localFunctions: { [AstLocal]: boolean },
	writtenLocals: { [AstLocal]: boolean },
	closureMemo: { [AstStatBlock]: boolean },
	typeInfo: TypeInfo.Result?,
	currentLine: number,
}

type AssignTarget =
	{ kind: "indexk", obj: number, key: number }
	| { kind: "index", obj: number, key: number }
	| { kind: "var", node: AstExpr }

local linkUpvalue: (self: Codegen, chain: { ProtoState }, ownerDepth: number, astlocal: AstLocal, ownerReg: number) -> number
local loadConstInto: (self: Codegen, value: ScalarConstant, dst: number) -> ()
local visitExprInto: (self: Codegen, node: AstExpr, dst: number) -> ()
local visitUnary: (self: Codegen, node: AstExprUnary, dst: number) -> ()
local visitBinary: (self: Codegen, node: AstExprBinary, dst: number) -> ()
local visitLogical: (self: Codegen, node: AstExprBinary, dst: number) -> ()
local visitConditionTrue: (self: Codegen, node: AstExpr) -> { Insn }
local visitConditionFalse: (self: Codegen, node: AstExpr) -> { Insn }
local visitIfElse: (self: Codegen, node: AstExprIfElse, dst: number) -> ()
local visitInterpString: (self: Codegen, node: AstExprInterpString, dst: number) -> ()
local visitClosure: (self: Codegen, node: AstExprFunction, dst: number, selfLocal: AstLocal?) -> ()
local visitTable: (self: Codegen, node: AstExprTable, dst: number) -> ()
local visitCall: (self: Codegen, node: AstExprCall, base: number, nresults: number) -> ()
local visitExprList: (self: Codegen, exprs: { AstExpr }, base: number, want: number) -> ()
local localTop: (self: Codegen) -> number
local visitBlock: (self: Codegen, block: AstStatBlock) -> ()
local visitBlockNoScope: (self: Codegen, block: AstStatBlock, baseTop: number) -> ()
local visitStat: (self: Codegen, stat: AstStat) -> ()
local registerBreak: (self: Codegen, jmp: Insn) -> ()
local registerContinue: (self: Codegen, jmp: Insn) -> ()
local pushLoop: (self: Codegen, closeBase: number?) -> ()
local popLoop: (self: Codegen, breakTarget: number, continueTarget: number) -> ()
local currentLoopCloseBase: (self: Codegen) -> number?
local emitStore: (self: Codegen, node: AstExpr, src: number) -> ()
local visitStatAssign: (self: Codegen, stat: AstStatAssign) -> ()
local visitStatCompound: (self: Codegen, stat: AstStatCompoundAssign) -> ()
local visitStatIf: (self: Codegen, stat: AstStatIf) -> ()
local visitStatWhile: (self: Codegen, stat: AstStatWhile) -> ()
local visitStatRepeat: (self: Codegen, stat: AstStatRepeat) -> ()
local visitStatFor: (self: Codegen, stat: AstStatFor) -> ()
local visitStatForIn: (self: Codegen, stat: AstStatForIn) -> ()
local visitStatFunction: (self: Codegen, stat: AstStatFunction) -> ()
local visitStatLocalFunction: (self: Codegen, stat: AstStatLocalFunction) -> ()
local visitStatLocal: (self: Codegen, stat: AstStatLocal) -> ()
local visitStatReturn: (self: Codegen, stat: AstStatReturn) -> ()
local emitTailCall: (self: Codegen, node: AstExprCall, base: number) -> ()

local CONST_KINDS: { [string]: boolean } = {
	ExprConstantNumber = true, ExprConstantInteger = true, ExprConstantString = true,
	ExprConstantBool = true, ExprConstantNil = true,
}

-- Single-pass AST pre-analysis: collects written locals (skipping parser `isConst`
-- locals) and immutable literal locals for cross-function folding and K-ops.
local function analyzeLocals(root: AstStatBlock): ({ [AstLocal]: boolean }, { [AstLocal]: AstExpr })
	local written: { [AstLocal]: boolean } = {}
	local candidates: { { var: AstLocal, value: AstExpr } } = {}
	local seen: { [any]: boolean } = {}

	local function mark(target: AstExpr)
		if target.kind == "ExprLocal" then
			local al = target["local"]
			if not al.isConst then
				written[al] = true
			end
		end
	end

	local function visit(raw: any)
		if type(raw) ~= "table" or seen[raw] then
			return
		end
		seen[raw] = true
		local kind = raw.kind
		if kind == "StatAssign" then
			for _, target in (raw :: AstStatAssign).vars do mark(target) end
		elseif kind == "StatCompoundAssign" then
			mark((raw :: AstStatCompoundAssign).var)
		elseif kind == "StatFunction" then
			mark((raw :: AstStatFunction).name)
		elseif kind == "StatLocal" then
			local sl = raw :: AstStatLocal
			for i, var in sl.vars do
				local value: AstExpr? = sl.values[i]
				if value ~= nil then
					while value.kind == "ExprGroup" do
						value = value.expr
					end
					if CONST_KINDS[value.kind] then
						candidates[#candidates + 1] = { var = var, value = value }
					end
				end
			end
		end
		for key, value in raw do
			if key ~= "local" and key ~= "cstNode" then
				if type(value) == "table" then
					visit(value)
				end
			end
		end
	end

	visit(root)
	local consts: { [AstLocal]: AstExpr } = {}
	for _, entry in candidates do
		if not written[entry.var] then
			consts[entry.var] = entry.value
		end
	end
	return written, consts
end

-- Const locals of the chunk being compiled (from analyzeLocals); read by
-- constLiteral, which has no Codegen state.
local activeConstLocals: { [AstLocal]: AstExpr } = {}

local function constant(self: Codegen, value: Constant): number
	local key: ConstKey = if value == nil then NIL_KEY else value :: ConstKey
	if type(value) == "number" and value == 0 and 1 / value < 0 then key = NEGATIVE_ZERO_KEY end
	local existing = self.constMap[key]
	if existing then
		return existing
	end
	local consts = self.module.constants
	local idx = #consts + 1
	consts[idx] = value
	self.constMap[key] = idx
	return idx
end

local MAX_REGISTERS = 256

local function checkRegisterLimit(ps: ProtoState)
	if ps.top > MAX_REGISTERS then
		local name = ps.proto.debugname
		local where = if name ~= nil and name ~= "" then `function '{name}'` else "a function"
		error(
			`Codegen: too many registers (>{MAX_REGISTERS - 1}) in {where}; `
				.. "the Lamia VM (like Luau) has 256 registers per function — split it into smaller functions",
			0
		)
	end
end

local function push(self: Codegen): number
	local ps = self.ps
	local reg = ps.top
	ps.top += 1
	if ps.top > ps.proto.maxstack then
		ps.proto.maxstack = ps.top
	end
	checkRegisterLimit(ps)
	return reg
end

local function setTop(self: Codegen, reg: number): ()
	local ps = self.ps
	ps.top = reg
	if reg > ps.proto.maxstack then
		ps.proto.maxstack = reg
		checkRegisterLimit(ps)
	end
end

local function getTop(self: Codegen): number
	return self.ps.top
end

local function emit(self: Codegen, insn: Insn): number
	local code = self.ps.proto.code
	local i = #code + 1
	if insn.line == nil then
		insn.line = self.currentLine
	end
	code[i] = insn
	return i
end

local function emitJump(self: Codegen, op: string, a: number?): Insn
	local insn: Insn = { op = op, a = a }
	emit(self, insn)
	return insn
end

local function here(self: Codegen): number
	return #self.ps.proto.code + 1
end

local function pushProto(self: Codegen, numparams: number, isvararg: boolean): ProtoState
	local proto: Proto = {
		id = #self.module.protos + 1,
		numparams = numparams,
		isvararg = isvararg,
		maxstack = 0,
		numupvals = 0,
		code = {},
		upvals = {},
	}
	self.module.protos[proto.id] = proto

	local ps: ProtoState = {
		proto = proto,
		locals = {},
		localStack = {},
		top = 0,
		parent = self.ps,
		breaks = {},
		continues = {},
		loopClose = {},
	}
	self.ps = ps
	table_insert(self.stateStack, ps)
	return ps
end

local function popProto(self: Codegen): ()
	table_remove(self.stateStack)
	self.ps = self.stateStack[#self.stateStack]
end

local function bindLocal(self: Codegen, astlocal: AstLocal, reg: number): ()
	local ps = self.ps
	ps.locals[astlocal] = reg
	table_insert(ps.localStack, { al = astlocal, reg = reg })
	local ti = self.typeInfo
	if ti ~= nil then
		local lt = ti.localTypes[astlocal]
		local s = if lt ~= nil then TypeInfo.toLuauType(lt) else nil
		local proto = ps.proto
		local slot = reg + 1
		local map = proto.localTypeStrs
		if s ~= nil then
			local m: { [number]: string }
			if map == nil then
				m = {}
				proto.localTypeStrs = m
			else
				m = map
			end
			local prev = m[slot]
			if prev == nil then
				m[slot] = s
			elseif prev ~= s then
				m[slot] = ""
			end
		elseif map ~= nil and map[slot] ~= nil then
			map[slot] = ""
		end
	end
end

local function markScope(self: Codegen): number
	return #self.ps.localStack
end

-- Close any captured locals in the exiting scope before recycling their registers.
local function closeScope(self: Codegen, mark: number, restoreTop: number): ()
	local ps = self.ps
	local stack = ps.localStack
	local lowestCaptured: number? = nil
	for i = #stack, mark + 1, -1 do
		local entry = stack[i]
		if entry.captured and (lowestCaptured == nil or entry.reg < lowestCaptured) then
			lowestCaptured = entry.reg
		end
		ps.locals[entry.al] = nil
		stack[i] = nil
	end
	if lowestCaptured ~= nil then
		emit(self, { op = "closeupvals", a = lowestCaptured })
	end
	setTop(self, restoreTop)
end

local function resolveLocalOrUpval(self: Codegen, astlocal: AstLocal): (string, number)
	local reg = self.ps.locals[astlocal]
	if reg ~= nil then
		return "local", reg
	end
	local chain: { ProtoState } = {}
	local cursor: ProtoState? = self.ps
	while cursor do
		table_insert(chain, cursor)
		cursor = cursor.parent
	end
	for depth = 2, #chain do
		local owner = chain[depth]
		local ownerReg = owner.locals[astlocal]
		if ownerReg ~= nil then
			local ostack = owner.localStack
			for i = #ostack, 1, -1 do
				if ostack[i].al == astlocal then
					ostack[i].captured = true
					break
				end
			end
			return "upval", linkUpvalue(self, chain, depth, astlocal, ownerReg)
		end
	end
	return "global", 0
end

function linkUpvalue(
	self: Codegen,
	chain: { ProtoState },
	ownerDepth: number,
	astlocal: AstLocal,
	ownerReg: number
): number
	local childUpvalIndex = -1
	for depth = ownerDepth - 1, 1, -1 do
		local ps = chain[depth]
		local proto = ps.proto
		local found = -1
		local cache: { [AstLocal]: number }
		if proto.__upvalCache == nil then
			cache = {}
			proto.__upvalCache = cache
		else
			cache = proto.__upvalCache
		end
		if cache[astlocal] ~= nil then
			found = cache[astlocal]
		else
			local desc: IR.UpvalDesc
			if depth == ownerDepth - 1 then
				desc = { kind = "local", index = ownerReg }
			else
				desc = { kind = "upval", index = childUpvalIndex }
			end
			local slot = #proto.upvals
			proto.upvals[slot + 1] = desc
			proto.numupvals = slot + 1
			cache[astlocal] = slot
			found = slot
		end
		childUpvalIndex = found
	end
	return childUpvalIndex
end

local function isMultiValue(node: AstExpr): boolean
	local k = node.kind
	return k == "ExprCall" or k == "ExprVarargs"
end

local function containsClosure(raw: any, memo: { [AstStatBlock]: boolean }): boolean
	if type(raw) ~= "table" then
		return false
	end
	local kind = raw.kind
	if kind == "ExprFunction" or kind == "StatFunction" or kind == "StatLocalFunction" then
		return true
	end
	local isBlock = kind == "StatBlock"
	if isBlock then
		local cached = memo[raw]
		if cached ~= nil then
			return cached
		end
	end
	local result = false
	for k, v in raw do
		if k ~= "location" and k ~= "cstNode" and type(v) == "table" then
			if v.kind ~= nil then
				if containsClosure(v, memo) then
					result = true
					break
				end
			else
				for _, item in v do
					if type(item) == "table" and containsClosure(item, memo) then
						result = true
						break
					end
				end
				if result then
					break
				end
			end
		end
	end
	if isBlock then
		memo[raw] = result
	end
	return result
end

local function unwrapGroup(node: AstExpr): AstExpr
	while node.kind == "ExprGroup" or node.kind == "ExprTypeAssertion" or node.kind == "ExprInstantiate" do
		node = node.expr
	end
	return node
end

local function isSimpleRead(node: AstExpr): boolean
	local k = unwrapGroup(node).kind
	return k == "ExprLocal"
		or k == "ExprConstantNumber"
		or k == "ExprConstantInteger"
		or k == "ExprConstantString"
		or k == "ExprConstantBool"
		or k == "ExprConstantNil"
end

local function visitExpr(self: Codegen, node: AstExpr): number
	local dst = push(self)
	visitExprInto(self, node, dst)
	return dst
end

local function visitExprDirect(self: Codegen, node: AstExpr): number
	local inner = unwrapGroup(node)
	if inner.kind == "ExprLocal" then
		local reg = self.ps.locals[inner["local"]]
		if reg ~= nil then
			return reg
		end
	end
	return visitExpr(self, node)
end

local function visitExprLhs(self: Codegen, lhsNode: AstExpr, rhsNode: AstExpr): number
	local inner = unwrapGroup(lhsNode)
	if inner.kind == "ExprLocal" then
		local al = inner["local"]
		local reg = self.ps.locals[al]
		if reg ~= nil and (not self.writtenLocals[al] or isSimpleRead(rhsNode)) then
			return reg
		end
	end
	return visitExpr(self, lhsNode)
end

function visitExprInto(self: Codegen, node: AstExpr, dst: number): ()
	if node.kind == "ExprGroup" then
		visitExprInto(self, node.expr, dst)
	elseif node.kind == "ExprConstantNil" then
		emit(self, { op = "loadnil", a = dst })
	elseif node.kind == "ExprConstantBool" then
		emit(self, { op = "loadbool", a = dst, b = if node.value then 1 else 0 })
	elseif node.kind == "ExprConstantNumber" then
		loadConstInto(self, node.value, dst)
	elseif node.kind == "ExprConstantInteger" then
		loadConstInto(self, node.high * 4294967296 + node.low, dst)
	elseif node.kind == "ExprConstantString" then
		loadConstInto(self, node.value, dst)
	elseif node.kind == "ExprLocal" then
		local astlocal = node["local"]
		local constLit = activeConstLocals[astlocal]
		if constLit ~= nil and self.ps.locals[astlocal] == nil then
			-- a literal local of an enclosing function: load it instead of capturing
			visitExprInto(self, constLit, dst)
			return
		end
		local how, idx = resolveLocalOrUpval(self, astlocal)
		if how == "local" then
			if idx ~= dst then
				emit(self, { op = "move", a = dst, b = idx })
			end
		else
			emit(self, { op = "getupval", a = dst, b = idx })
		end
	elseif node.kind == "ExprGlobal" then
		local k = constant(self, node.name)
		emit(self, { op = "getglobal", a = dst, aux = k })
	elseif node.kind == "ExprVarargs" then
		emit(self, { op = "newvararg", a = dst, b = 2 })
	elseif node.kind == "ExprCall" then
		visitCall(self, node, dst, 2)
	elseif node.kind == "ExprIndexName" then
		local exprNode = node.expr
		local importGlobalK: number? = nil
		local importMiddleK: number? = nil
		if exprNode.kind == "ExprGlobal" then
			local gk = constant(self, exprNode.name)
			if gk <= 256 then
				importGlobalK = gk
			end
		elseif exprNode.kind == "ExprIndexName" and exprNode.expr.kind == "ExprGlobal" then
			local gk = constant(self, exprNode.expr.name)
			local mk = constant(self, exprNode.index)
			if gk <= 256 and mk <= 256 then
				importGlobalK = gk
				importMiddleK = mk
			end
		end
		if importGlobalK ~= nil then
			local fk = constant(self, node.index)
			if importMiddleK ~= nil then
				emit(self, { op = "getimport3", a = dst, b = importGlobalK, c = importMiddleK, aux = fk })
			else
				emit(self, { op = "getimport", a = dst, b = importGlobalK, aux = fk })
			end
			setTop(self, dst + 1)
		else
			local obj = visitExprDirect(self, exprNode)
			local k = constant(self, node.index)
			local ti = self.typeInfo
			local th = if ti ~= nil then ti.exprTypes[node] else nil
			local pureRec = if ti ~= nil then TypeInfo.isPlainRecord(ti.exprTypes[exprNode]) else false
			emit(self, { op = "gettablek", a = dst, b = obj, aux = k, typeHint = th, pureRecord = if pureRec then true else nil })
			setTop(self, dst + 1)
		end
	elseif node.kind == "ExprIndexExpr" then
		local obj = visitExprLhs(self, node.expr, node.index)
		local key = visitExprDirect(self, node.index)
		local ti = self.typeInfo
		local th = if ti ~= nil then ti.exprTypes[node] else nil
		emit(self, { op = "gettable", a = dst, b = obj, c = key, typeHint = th })
		setTop(self, dst + 1)
	elseif node.kind == "ExprUnary" then
		visitUnary(self, node, dst)
	elseif node.kind == "ExprBinary" then
		visitBinary(self, node, dst)
	elseif node.kind == "ExprIfElse" then
		visitIfElse(self, node, dst)
	elseif node.kind == "ExprFunction" then
		visitClosure(self, node, dst)
	elseif node.kind == "ExprTable" then
		visitTable(self, node, dst)
	elseif node.kind == "ExprInterpString" then
		visitInterpString(self, node, dst)
	elseif node.kind == "ExprTypeAssertion" then
		visitExprInto(self, node.expr, dst)
		local ti = self.typeInfo
		if ti ~= nil then
			local th = ti.exprTypes[node]
			if th ~= nil then
				local code = self.ps.proto.code
				local last = code[#code]
				if last ~= nil and last.a == dst and last.typeHint == nil then
					last.typeHint = th
				end
			end
		end
	elseif node.kind == "ExprInstantiate" then
		visitExprInto(self, node.expr, dst)
	else
		error(`Codegen: unhandled expression kind '{node.kind}'`)
	end
end

local BINOP_TO_OP: { [number]: string } = {
	[0] = "add",
	[1] = "sub",
	[2] = "mul",
	[3] = "div",
	[4] = "idiv",
	[5] = "mod",
	[6] = "pow",
	[7] = "concat",
	[8] = "ne",
	[9] = "eq",
	[10] = "lt",
	[11] = "le",
	[12] = "gt",
	[13] = "ge",
}
local BINOP_KVARIANT: { [string]: string } = {
	add = "addk",
	sub = "subk",
	mul = "mulk",
	div = "divk",
	idiv = "idivk",
	mod = "modk",
	pow = "powk",
}

function visitUnary(self: Codegen, node: AstExprUnary, dst: number): ()
	local op = node.op
	local operand = visitExprDirect(self, node.expr)
	local opname = if op == 0 then "not" elseif op == 1 then "neg" else "len"
	emit(self, { op = opname, a = dst, b = operand })
	setTop(self, dst + 1)
end

local function constLiteral(node: AstExpr): (boolean, ScalarConstant)
	if node.kind == "ExprLocal" then
		local literal = activeConstLocals[node["local"]]
		if literal ~= nil then return constLiteral(literal) end
		return false, nil
	elseif node.kind == "ExprConstantNumber" then
		return true, node.value
	elseif node.kind == "ExprConstantInteger" then
		return true, node.high * 4294967296 + node.low
	elseif node.kind == "ExprConstantString" then
		return true, node.value
	elseif node.kind == "ExprConstantBool" then
		return true, node.value
	elseif node.kind == "ExprGroup" then
		return constLiteral(node.expr)
	end
	return false, nil
end

function visitBinary(self: Codegen, node: AstExprBinary, dst: number): ()
	local op = node.op
	if op == 14 or op == 15 then
		visitLogical(self, node, dst)
		return
	end

	local opname = BINOP_TO_OP[op]
	if opname == nil then
		error(`Codegen: unhandled binary op {op}`)
	end

	local leftNode = node.left
	local rightNode = node.right

	local kvar = BINOP_KVARIANT[opname]
	if kvar then
		local isConst, value = constLiteral(rightNode)
		if isConst and type(value) == "number" then
			local k = constant(self, value)
			if k <= 256 then
				local lhs = visitExprDirect(self, leftNode)
				emit(self, { op = kvar, a = dst, b = lhs, c = k })
				setTop(self, dst + 1)
				return
			end
		end
	end

	if opname == "sub" or opname == "div" then
		local isConst, value = constLiteral(leftNode)
		if isConst and type(value) == "number" then
			local k = constant(self, value)
			if k <= 256 then
				local rhs = visitExprDirect(self, rightNode)
				emit(self, {
					op = if opname == "sub" then "subrk" else "divrk",
					a = dst,
					b = k,
					c = rhs,
				})
				setTop(self, dst + 1)
				return
			end
		end
	end

	if opname == "concat" then
		local lhs = visitExpr(self, leftNode)
		local rhs = visitExpr(self, rightNode)
		emit(self, { op = opname, a = dst, b = lhs, c = rhs })
		setTop(self, dst + 1)
		return
	end

	local lhs = visitExprLhs(self, leftNode, rightNode)
	local rhs = visitExprDirect(self, rightNode)
	emit(self, { op = opname, a = dst, b = lhs, c = rhs })
	setTop(self, dst + 1)
end

function visitLogical(self: Codegen, node: AstExprBinary, dst: number): ()
	visitExprInto(self, node.left, dst)
	setTop(self, dst + 1)
	local jop = if node.op == 14 then "jumpifnot" else "jumpif"
	local jmp = emitJump(self, jop, dst)
	visitExprInto(self, node.right, dst)
	setTop(self, dst + 1)
	jmp.target = here(self)
end

local function emitCompareFalse(self: Codegen, opname: string, leftNode: AstExpr, rightNode: AstExpr): Insn
	local isConst, value = constLiteral(rightNode)
	local vtype = type(value)
	local constOk = isConst and (
		vtype == "number"
		or vtype == "string"
		or (vtype == "boolean" and (opname == "eq" or opname == "ne"))
	)
	if constOk then
		local k = constant(self, value)
		if k <= 256 then
			local lhs = visitExprDirect(self, leftNode)
			local branch: Insn = {
				op = "jumpifnot" .. opname .. "k",
				a = 0,
				b = lhs,
				c = k,
			}
			emit(self, branch)
			return branch
		end
	end
	local lhs = visitExprLhs(self, leftNode, rightNode)
	local rhs = visitExprDirect(self, rightNode)
	local branch: Insn = { op = "jumpifnot" .. opname, a = 0, b = lhs, c = rhs }
	emit(self, branch)
	return branch
end

-- Jumps when node is truthy; ordered comparisons keep NaN-safe sense instead of inverting.
function visitConditionTrue(self: Codegen, node: AstExpr): { Insn }
	if node.kind == "ExprGroup" or node.kind == "ExprTypeAssertion" or node.kind == "ExprInstantiate" then
		return visitConditionTrue(self, node.expr)
	end

	if node.kind == "ExprUnary" and node.op == 0 then
		return visitConditionFalse(self, node.expr)
	end

	if node.kind == "ExprBinary" then
		local op = node.op
		local leftNode = node.left
		local rightNode = node.right
		if op == 15 then
			local base = getTop(self)
			local exits = visitConditionTrue(self, leftNode)
			setTop(self, base)
			local rightExits = visitConditionTrue(self, rightNode)
			for _, exit in rightExits do
				table_insert(exits, exit)
			end
			return exits
		elseif op == 14 then
			local base = getTop(self)
			local falseExits = visitConditionFalse(self, leftNode)
			setTop(self, base)
			local trueExits = visitConditionTrue(self, rightNode)
			local fallthrough = here(self)
			for _, exit in falseExits do
				exit.target = fallthrough
			end
			return trueExits
		end

		local opname = BINOP_TO_OP[op]
		if opname == "eq" then
			return { emitCompareFalse(self, "ne", leftNode, rightNode) }
		elseif opname == "ne" then
			return { emitCompareFalse(self, "eq", leftNode, rightNode) }
		elseif opname == "lt" or opname == "le" or opname == "gt" or opname == "ge" then
			local skip = emitCompareFalse(self, opname, leftNode, rightNode)
			local hit = emitJump(self, "jump")
			skip.target = here(self)
			return { hit }
		end
	end

	local condition = visitExprDirect(self, node)
	local branch = emitJump(self, "jumpif", condition)
	branch.note = "discardCondition"
	return { branch }
end

function visitConditionFalse(self: Codegen, node: AstExpr): { Insn }
	if node.kind == "ExprGroup" or node.kind == "ExprTypeAssertion" or node.kind == "ExprInstantiate" then
		return visitConditionFalse(self, node.expr)
	end

	if node.kind == "ExprUnary" and node.op == 0 then
		return visitConditionTrue(self, node.expr)
	end

	if node.kind == "ExprBinary" then
		local op = node.op
		local leftNode = node.left
		local rightNode = node.right
		if op == 14 then
			local base = getTop(self)
			local exits = visitConditionFalse(self, leftNode)
			setTop(self, base)
			local rightExits = visitConditionFalse(self, rightNode)
			for _, exit in rightExits do
				table_insert(exits, exit)
			end
			return exits
		elseif op == 15 then
			local base = getTop(self)
			local trueExits = visitConditionTrue(self, leftNode)
			setTop(self, base)
			local falseExits = visitConditionFalse(self, rightNode)
			local fallthrough = here(self)
			for _, exit in trueExits do
				exit.target = fallthrough
			end
			return falseExits
		end

		local opname = BINOP_TO_OP[op]
		if opname == "eq" or opname == "ne" or opname == "lt" or opname == "le"
			or opname == "gt" or opname == "ge" then
			return { emitCompareFalse(self, opname, leftNode, rightNode) }
		end
	end

	local condition = visitExprDirect(self, node)
	local branch = emitJump(self, "jumpifnot", condition)
	branch.note = "discardCondition"
	return { branch }
end

function visitIfElse(self: Codegen, node: AstExprIfElse, dst: number): ()
	local toElse = visitConditionFalse(self, node.condition)
	setTop(self, dst)
	visitExprInto(self, node.trueExpr, dst)
	setTop(self, dst + 1)
	local toEnd = emitJump(self, "jump")
	local elseTarget = here(self)
	for _, branch in toElse do
		branch.target = elseTarget
	end
	visitExprInto(self, node.falseExpr, dst)
	setTop(self, dst + 1)
	toEnd.target = here(self)
end

function visitInterpString(self: Codegen, node: AstExprInterpString, dst: number): ()
	local strings = node.strings
	local exprs = node.expressions
	local base = dst
	setTop(self, base)
	local parts = 0
	for i = 1, #strings do
		local litReg = push(self)
		loadConstInto(self, strings[i], litReg)
		parts += 1
		if exprs[i] ~= nil then
			local fnReg = push(self)
			local k = constant(self, "tostring")
			emit(self, { op = "getglobal", a = fnReg, aux = k })
			setTop(self, fnReg + 1)
			local argReg = push(self)
			visitExprInto(self, exprs[i], argReg)
			setTop(self, argReg + 1)
			emit(self, { op = "call", a = fnReg, b = 2, c = 2 })
			setTop(self, fnReg + 1)
			parts += 1
		end
	end
	if parts == 0 then
		emit(self, { op = "loadk", a = dst, aux = constant(self, "") })
	elseif parts == 1 then
		if base ~= dst then
			emit(self, { op = "move", a = dst, b = base })
		end
	else
		emit(self, { op = "concat", a = dst, b = base, c = base + parts - 1 })
	end
	setTop(self, dst + 1)
end

function visitClosure(self: Codegen, node: AstExprFunction, dst: number, selfLocal: AstLocal?): ()
	local args = node.args
	local numparams = #args
	local selfParam = node.self
	if selfParam ~= nil then
		numparams += 1
	end
	local isvararg = node.vararg == true

	local parentPs = self.ps
	local childPs = pushProto(self, numparams, isvararg)
	local childProto = childPs.proto
	childProto.debugname = node.debugname
	local ti = self.typeInfo
	if ti ~= nil then
		local meta = ti.funcMeta[node]
		if meta ~= nil then
			if meta.isNative then childProto.isNative = true end
			if meta.isChecked then childProto.isChecked = true end
			local ptypes: { TypeInfo.Type? } = {}
			local pstrs: { string? } = {}
			local hasAnyP = false
			local hasAnyStr = false
			for i = 1, numparams do
				local pt = meta.paramTypes[i]
				if pt ~= nil then
					ptypes[i] = pt
					hasAnyP = true
					local s = TypeInfo.toLuauType(pt)
					if s ~= nil then
						pstrs[i] = s
						hasAnyStr = true
					end
				end
			end
			if hasAnyP then childProto.paramTypes = ptypes end
			if hasAnyStr then childProto.paramTypeStrs = pstrs end
			if meta.returnType ~= nil then
				childProto.returnType = meta.returnType
				childProto.returnTypeStr = TypeInfo.toLuauType(meta.returnType)
			end
		end
	end

	local reg = 0
	if selfParam ~= nil then
		bindLocal(self, selfParam, reg)
		reg += 1
	end
	for _, al in args do
		bindLocal(self, al, reg)
		reg += 1
	end
	setTop(self, reg)

	visitBlock(self, node.body)
	if selfLocal ~= nil and not self.writtenLocals[selfLocal] then
		local cache = childProto.__upvalCache
		if cache ~= nil then childProto.selfupval = cache[selfLocal] end
	end
	emit(self, { op = "return", a = 0, b = 1 })

	popProto(self)
	self.ps = parentPs
	emit(self, { op = "closure", a = dst, c = childProto.id - 1 })
	setTop(self, dst + 1)
end

function visitTable(self: Codegen, node: AstExprTable, dst: number): ()
	local items = node.items

	if #items > 0 then
		local entries: { IR.TableTemplateEntry } = {}
		local templatable = true
		for _, item in items do
			local keyNode = item.key
			if item.kind ~= "Record" or keyNode == nil or keyNode.kind ~= "ExprConstantString" then
				templatable = false
				break
			end
			local valueNode: AstExpr = item.value
			while valueNode.kind == "ExprGroup" or valueNode.kind == "ExprTypeAssertion"
				or valueNode.kind == "ExprInstantiate" do
				valueNode = valueNode.expr
			end
			local value: ScalarConstant
			if valueNode.kind == "ExprConstantNil" then
				value = nil
			elseif valueNode.kind == "ExprConstantBool" or valueNode.kind == "ExprConstantNumber" or valueNode.kind == "ExprConstantString" then
				value = valueNode.value
			elseif valueNode.kind == "ExprConstantInteger" then
				value = valueNode.high * 4294967296 + valueNode.low
			else
				templatable = false
				break
			end
			table_insert(entries, { key = keyNode.value, value = value })
		end
		if templatable then
			local index = #self.module.constants + 1
			local tpl: IR.TableTemplate = { kind = "tableTemplate", entries = entries }
			self.module.constants[index] = tpl
			emit(self, { op = "duptable", a = dst, aux = index })
			setTop(self, dst + 1)
			return
		end
	end

	local arrayCapacity = 0
	for _, item in items do
		if item.kind == "List" then
			arrayCapacity += 1
		end
	end
	emit(self, { op = "newtable", a = dst, b = math_min(arrayCapacity, 255), c = 0 })
	setTop(self, dst + 1)

	local arrayCount = 0
	local pendingBase: number? = nil
	local arrayIndex = 1

	local function flushArray()
		if pendingBase ~= nil and arrayCount > 0 then
			emit(self, {
				op = "setlist",
				a = dst,
				b = pendingBase,
				c = arrayCount + 1,
				aux = arrayIndex - arrayCount,
			})
			setTop(self, pendingBase)
			pendingBase = nil
			arrayCount = 0
		end
	end

	local n = #items
	for i, item in items do
		local ikind = item.kind
		if ikind == "List" then
			local pbase: number
			if pendingBase == nil then
				pbase = getTop(self)
				pendingBase = pbase
			else
				pbase = pendingBase
			end
			local slot = push(self)
			if i == n and isMultiValue(item.value) then
				if item.value.kind == "ExprCall" then
					visitCall(self, item.value, slot, 0)
				else
					emit(self, { op = "newvararg", a = slot, b = 0 })
				end
				emit(self, { op = "setlist", a = dst, b = pbase, c = 0, aux = arrayIndex - arrayCount })
				setTop(self, pbase)
				pendingBase = nil
				arrayCount = 0
				arrayIndex += 1
			else
				visitExprInto(self, item.value, slot)
				setTop(self, slot + 1)
				arrayCount += 1
				arrayIndex += 1
				if arrayCount >= 50 then
					flushArray()
				end
			end
		elseif ikind == "Record" then
			flushArray()
			local key = item.key :: AstExpr
			if key.kind == "ExprConstantString" then
				local valReg = visitExprDirect(self, item.value)
				emit(self, { op = "settablek", a = valReg, b = dst, aux = constant(self, key.value) })
			else
				local valReg = push(self)
				visitExprInto(self, item.value, valReg)
				setTop(self, valReg + 1)
				local keyReg = push(self)
				visitExprInto(self, key, keyReg)
				emit(self, { op = "settable", a = valReg, b = dst, c = keyReg })
			end
			setTop(self, dst + 1)
		else
			flushArray()
			local keyReg = push(self)
			visitExprInto(self, item.key :: AstExpr, keyReg)
			setTop(self, keyReg + 1)
			local valReg = push(self)
			visitExprInto(self, item.value, valReg)
			setTop(self, valReg + 1)
			emit(self, { op = "settable", a = valReg, b = dst, c = keyReg })
			setTop(self, dst + 1)
		end
	end
	flushArray()
	setTop(self, dst + 1)
end

function loadConstInto(self: Codegen, value: ScalarConstant, dst: number): ()
	if type(value) == "number" and value % 1 == 0 and value >= -32768 and value <= 32767
		and (value ~= 0 or 1 / value > 0) then
		emit(self, { op = "loadn", a = dst, c = value })
	else
		local k = constant(self, value)
		emit(self, { op = "loadk", a = dst, aux = k })
	end
end

-- Evaluates a method call's object for a call at `base` and returns the `self`
-- instruction to emit after the arguments (see visitCall). Leaves top at base + 2.
local function methodObject(self: Codegen, node: AstExprCall, base: number): Insn
	local funcNode = node.func
	if funcNode.kind ~= "ExprIndexName" then
		error("Codegen: method call target must be ExprIndexName")
	end
	local objNode = funcNode.expr
	local objReg = base + 1
	local direct = false
	if objNode.kind == "ExprLocal" and not self.writtenLocals[objNode["local"]] then
		local how, idx = resolveLocalOrUpval(self, objNode["local"])
		if how == "local" then
			objReg = idx
			direct = true
		end
	end
	if not direct then
		setTop(self, base + 1)
		visitExprInto(self, objNode, base + 1)
	end
	setTop(self, base + 2)
	return { op = "self", a = base, b = objReg, aux = constant(self, funcNode.index) }
end

function visitCall(self: Codegen, node: AstExprCall, base: number, nresults: number): ()
	setTop(self, base)
	-- Method calls follow Luau's order: the object is evaluated first, then the
	-- arguments, and the method is looked up last (NAMECALL comes after the
	-- arguments), so `self` is emitted right before the call. A never-written
	-- local object is read in place; anything else is evaluated into base + 1.
	local funcNode = node.func
	local selfInsn: Insn? = nil
	if node.self then
		selfInsn = methodObject(self, node, base)
	else
		visitExprInto(self, funcNode, base)
		setTop(self, base + 1)
	end

	local likelyInternal = false
	if not node.self and funcNode.kind == "ExprLocal" then
		local al = funcNode["local"]
		if self.localFunctions[al] == true and not self.writtenLocals[al] then
			likelyInternal = true
		end
	end
	local args = node.args
	local nargs = #args
	local selfOffset = if node.self then 1 else 0

	for i = 1, nargs do
		local arg = args[i]
		if i == nargs and isMultiValue(arg) then
			local dst = push(self)
			if arg.kind == "ExprCall" then
				visitCall(self, arg, dst, 0)
			else
				emit(self, { op = "newvararg", a = dst, b = 0 })
			end
			if selfInsn then emit(self, selfInsn) end
			local call: Insn = { op = "call", a = base, b = 0, c = nresults, __internal = likelyInternal }
			emit(self, call)
			return
		else
			local dst = push(self)
			visitExprInto(self, arg, dst)
			setTop(self, dst + 1)
		end
	end

	local numArgs = selfOffset + nargs
	if selfInsn then emit(self, selfInsn) end
	local ti = self.typeInfo
	local callTh = if ti ~= nil and nresults == 2 then ti.exprTypes[node] else nil
	local call: Insn = { op = "call", a = base, b = numArgs + 1, c = nresults, typeHint = callTh, __internal = likelyInternal }
	emit(self, call)
	if nresults ~= 0 then
		setTop(self, base + (nresults - 1))
	end
end

function visitExprList(self: Codegen, exprs: { AstExpr }, base: number, want: number): ()
	setTop(self, base)
	local n = #exprs
	if n == 0 then
		for i = 0, want - 1 do
			emit(self, { op = "loadnil", a = base + i })
		end
		setTop(self, base + math_max(want, 0))
		return
	end
	for i = 1, n do
		local expr = exprs[i]
		local dst = base + (i - 1)
		setTop(self, dst)
		if i == n and isMultiValue(expr) and want < 0 then
			if expr.kind == "ExprCall" then
				visitCall(self, expr, dst, 0)
			else
				emit(self, { op = "newvararg", a = dst, b = 0 })
			end
			return
		elseif i == n and isMultiValue(expr) and want > n then
			local extra = want - n + 1
			if expr.kind == "ExprCall" then
				visitCall(self, expr, dst, extra + 1)
			else
				emit(self, { op = "newvararg", a = dst, b = extra + 1 })
			end
			setTop(self, base + want)
			return
		else
			visitExprInto(self, expr, dst)
			setTop(self, dst + 1)
		end
	end
	if want > n then
		for i = n, want - 1 do
			emit(self, { op = "loadnil", a = base + i })
		end
		setTop(self, base + want)
	elseif want >= 0 then
		setTop(self, base + want)
	end
end

function localTop(self: Codegen): number
	local stack = self.ps.localStack
	local last = stack[#stack]
	if last then
		return last.reg + 1
	end
	return 0
end

function visitBlock(self: Codegen, block: AstStatBlock): ()
	local mark = markScope(self)
	local entryTop = getTop(self)
	for _, stat in block.body do
		visitStat(self, stat)
		setTop(self, localTop(self))
	end
	closeScope(self, mark, entryTop)
end

function visitBlockNoScope(self: Codegen, block: AstStatBlock, baseTop: number): ()
	for _, stat in block.body do
		visitStat(self, stat)
		setTop(self, localTop(self))
	end
end

function visitStat(self: Codegen, stat: AstStat): ()
	if stat.location then
		self.currentLine = stat.location.begin.x + 1
	end
	if stat.kind == "StatBlock" then
		visitBlock(self, stat)
	elseif stat.kind == "StatLocal" then
		visitStatLocal(self, stat)
	elseif stat.kind == "StatExpr" then
		local expr = stat.expr
		if expr.kind == "ExprCall" then
			local base = getTop(self)
			visitCall(self, expr, base, 1)
			setTop(self, base)
		else
			local r = visitExpr(self, expr)
			setTop(self, r)
		end
	elseif stat.kind == "StatReturn" then
		visitStatReturn(self, stat)
	elseif stat.kind == "StatAssign" then
		visitStatAssign(self, stat)
	elseif stat.kind == "StatCompoundAssign" then
		visitStatCompound(self, stat)
	elseif stat.kind == "StatIf" then
		visitStatIf(self, stat)
	elseif stat.kind == "StatWhile" then
		visitStatWhile(self, stat)
	elseif stat.kind == "StatRepeat" then
		visitStatRepeat(self, stat)
	elseif stat.kind == "StatFor" then
		visitStatFor(self, stat)
	elseif stat.kind == "StatForIn" then
		visitStatForIn(self, stat)
	elseif stat.kind == "StatFunction" then
		visitStatFunction(self, stat)
	elseif stat.kind == "StatLocalFunction" then
		visitStatLocalFunction(self, stat)
	elseif stat.kind == "StatBreak" then
		local cb = currentLoopCloseBase(self)
		if cb ~= nil then
			emit(self, { op = "closeupvals", a = cb })
		end
		local jmp = emitJump(self, "jump")
		registerBreak(self, jmp)
	elseif stat.kind == "StatContinue" then
		local jmp = emitJump(self, "jump")
		registerContinue(self, jmp)
	elseif stat.kind == "StatTypeAlias" or stat.kind == "StatTypeFunction"
		or stat.kind == "StatDeclareGlobal" or stat.kind == "StatDeclareFunction"
		or stat.kind == "StatDeclareExternType" or stat.kind == "StatClass" then
	else
		error(`Codegen: unhandled statement kind '{stat.kind}'`)
	end
end

function registerBreak(self: Codegen, jmp: Insn): ()
	local stack = self.ps.breaks
	local top = stack[#stack]
	assert(top, "break outside loop")
	table_insert(top, jmp)
end

function registerContinue(self: Codegen, jmp: Insn): ()
	local stack = self.ps.continues
	local top = stack[#stack]
	assert(top, "continue outside loop")
	table_insert(top, jmp)
end

function pushLoop(self: Codegen, closeBase: number?): ()
	local emptyBreaks: { Insn } = {}
	local emptyContinues: { Insn } = {}
	table_insert(self.ps.breaks, emptyBreaks)
	table_insert(self.ps.continues, emptyContinues)
	table_insert(self.ps.loopClose, closeBase or -1)
end

function popLoop(self: Codegen, breakTarget: number, continueTarget: number): ()
	local breaks = table_remove(self.ps.breaks) :: { Insn }
	local continues = table_remove(self.ps.continues) :: { Insn }
	table_remove(self.ps.loopClose)
	for _, j in breaks do
		j.target = breakTarget
	end
	for _, j in continues do
		j.target = continueTarget
	end
end

function currentLoopCloseBase(self: Codegen): number?
	local lc = self.ps.loopClose
	if #lc > 0 then
		local v = lc[#lc]
		if v >= 0 then
			return v
		end
	end
	return nil
end

function emitStore(self: Codegen, node: AstExpr, src: number): ()
	if node.kind == "ExprLocal" then
		local how, idx = resolveLocalOrUpval(self, node["local"])
		if how == "local" then
			if idx ~= src then
				emit(self, { op = "move", a = idx, b = src })
			end
		else
			emit(self, { op = "setupval", a = src, b = idx })
		end
	elseif node.kind == "ExprGlobal" then
		emit(self, { op = "setglobal", a = src, aux = constant(self, node.name) })
	elseif node.kind == "ExprIndexName" then
		local obj = visitExpr(self, node.expr)
		emit(self, { op = "settablek", a = src, b = obj, aux = constant(self, node.index) })
		setTop(self, obj)
	elseif node.kind == "ExprIndexExpr" then
		local obj = visitExpr(self, node.expr)
		local key = visitExpr(self, node.index)
		emit(self, { op = "settable", a = src, b = obj, c = key })
		setTop(self, obj)
	else
		error(`Codegen: invalid assignment target '{node.kind}'`)
	end
end

function visitStatAssign(self: Codegen, stat: AstStatAssign): ()
	local vars = stat.vars
	local values = stat.values
	local n = #vars

	local targets: { AssignTarget } = {}
	for i = 1, n do
		local v = vars[i]
		if v.kind == "ExprIndexName" then
			local objReg = visitExpr(self, v.expr)
			setTop(self, objReg + 1)
			targets[i] = { kind = "indexk", obj = objReg, key = constant(self, v.index) }
		elseif v.kind == "ExprIndexExpr" then
			local objReg = visitExpr(self, v.expr)
			setTop(self, objReg + 1)
			local keyReg = visitExpr(self, v.index)
			setTop(self, keyReg + 1)
			targets[i] = { kind = "index", obj = objReg, key = keyReg }
		else
			local expr: AstExpr = v
			targets[i] = { kind = "var", node = expr }
		end
	end

	local base = getTop(self)
	visitExprList(self, values, base, n)

	for i = n, 1, -1 do
		local t = targets[i]
		local src = base + (i - 1)
		if t.kind == "var" then
			emitStore(self, t.node, src)
		elseif t.kind == "indexk" then
			emit(self, { op = "settablek", a = src, b = t.obj, aux = t.key })
		else
			emit(self, { op = "settable", a = src, b = t.obj, c = t.key })
		end
	end
	setTop(self, localTop(self))
end

function visitStatCompound(self: Codegen, stat: AstStatCompoundAssign): ()
	local op = stat.op
	local opname = BINOP_TO_OP[op]
	assert(opname, `Codegen: unhandled compound op {op}`)
	local var = stat.var
	local target: number
	local directLocal = false
	local storeKind: string? = nil
	local storeIndex: number? = nil
	local storeObject: number? = nil
	local storeKey: number? = nil

	if var.kind == "ExprLocal" then
		local how, index = resolveLocalOrUpval(self, var["local"])
		if how == "local" then
			target = index
			directLocal = true
		else
			target = push(self)
			emit(self, { op = "getupval", a = target, b = index })
			storeKind = "upval"
			storeIndex = index
		end
	elseif var.kind == "ExprGlobal" then
		target = push(self)
		storeKind = "global"
		storeIndex = constant(self, var.name)
		emit(self, { op = "getglobal", a = target, aux = storeIndex })
	elseif var.kind == "ExprIndexName" then
		storeObject = visitExpr(self, var.expr)
		storeKey = constant(self, var.index)
		target = push(self)
		emit(self, { op = "gettablek", a = target, b = storeObject, aux = storeKey })
		storeKind = "indexk"
	elseif var.kind == "ExprIndexExpr" then
		storeObject = visitExpr(self, var.expr)
		storeKey = visitExpr(self, var.index)
		target = push(self)
		emit(self, { op = "gettable", a = target, b = storeObject, c = storeKey })
		storeKind = "index"
	else
		error(`Codegen: invalid compound assignment target '{var.kind}'`)
	end

	local valueNode = stat.value
	if opname == "concat" then
		local lhs = target
		if directLocal then
			lhs = visitExpr(self, var)
		end
		local rhs = visitExpr(self, valueNode)
		emit(self, { op = opname, a = target, b = lhs, c = rhs })
	else
		local kvar = BINOP_KVARIANT[opname]
		local isConst, value = constLiteral(valueNode)
		if kvar ~= nil and isConst and type(value) == "number" then
			local k = constant(self, value)
			if k <= 256 then
				emit(self, { op = kvar, a = target, b = target, c = k })
			else
				local rhs = visitExprDirect(self, valueNode)
				emit(self, { op = opname, a = target, b = target, c = rhs })
			end
		else
			local rhs = visitExprDirect(self, valueNode)
			emit(self, { op = opname, a = target, b = target, c = rhs })
		end
	end

	if storeKind == "upval" then
		emit(self, { op = "setupval", a = target, b = storeIndex })
	elseif storeKind == "global" then
		emit(self, { op = "setglobal", a = target, aux = storeIndex })
	elseif storeKind == "indexk" then
		emit(self, { op = "settablek", a = target, b = storeObject, aux = storeKey })
	elseif storeKind == "index" then
		emit(self, { op = "settable", a = target, b = storeObject, c = storeKey })
	end
	setTop(self, localTop(self))
end

function visitStatIf(self: Codegen, stat: AstStatIf): ()
	local endJumps: { Insn } = {}
	local node: AstStat? = stat
	while node ~= nil and node.kind == "StatIf" do
		local base = getTop(self)
		local toNext = visitConditionFalse(self, node.condition)
		setTop(self, base)
		visitBlock(self, node.thenbody)
		local elsebody = node.elsebody
		if elsebody ~= nil then
			table_insert(endJumps, emitJump(self, "jump"))
		end
		local nextTarget = here(self)
		for _, branch in toNext do
			branch.target = nextTarget
		end
		node = elsebody
	end
	if node ~= nil and node.kind == "StatBlock" then
		visitBlock(self, node)
	end
	local endHere = here(self)
	for _, j in endJumps do
		j.target = endHere
	end
end

function visitStatWhile(self: Codegen, stat: AstStatWhile): ()
	local loopTop = here(self)
	local base = getTop(self)
	local body = stat.body
	pushLoop(self, if containsClosure(body, self.closureMemo) then base else nil)
	local exits = visitConditionFalse(self, stat.condition)
	setTop(self, base)
	visitBlock(self, body)
	if containsClosure(body, self.closureMemo) then
		emit(self, { op = "closeupvals", a = base })
	end
	local back = emitJump(self, "jump")
	back.target = loopTop
	local exitTarget = here(self)
	for _, branch in exits do
		branch.target = exitTarget
	end
	popLoop(self, here(self), loopTop)
end

function visitStatRepeat(self: Codegen, stat: AstStatRepeat): ()
	local loopTop = here(self)
	local entryTop = getTop(self)
	local body = stat.body
	pushLoop(self, if containsClosure(body, self.closureMemo) then entryTop else nil)
	local mark = markScope(self)
	for _, s in body.body do
		visitStat(self, s)
		setTop(self, localTop(self))
	end
	local condStart = here(self)
	local bodyHasClosure = containsClosure(body, self.closureMemo)
	local cond = stat.condition
	if bodyHasClosure then
		local condReg = visitExpr(self, cond)
		emit(self, { op = "closeupvals", a = entryTop })
		local back = emitJump(self, "jumpifnot", condReg)
		back.note = "discardCondition"
		back.target = loopTop
	else
		local backs = visitConditionFalse(self, cond)
		for _, branch in backs do
			branch.target = loopTop
		end
	end
	closeScope(self, mark, entryTop)
	popLoop(self, here(self), condStart)
end

function visitStatFor(self: Codegen, stat: AstStatFor): ()
	local base = getTop(self)
	setTop(self, base)
	visitExprInto(self, stat.from, base)
	setTop(self, base + 1)
	visitExprInto(self, stat.to, base + 1)

	local stepNode = stat.step
	local unitStep = stepNode == nil
	if stepNode ~= nil then
		local isConst, stepVal = constLiteral(stepNode)
		if isConst and stepVal == 1 then
			unitStep = true
		end
	end
	local visible = if unitStep then base + 2 else base + 3
	if not unitStep and stepNode ~= nil then
		setTop(self, base + 2)
		visitExprInto(self, stepNode, base + 2)
	end
	setTop(self, visible)

	local prep = emitJump(self, if unitStep then "forprep1" else "forprep", base)
	local bodyStart = here(self)

	local body = stat.body
	pushLoop(self, if containsClosure(body, self.closureMemo) then visible else nil)
	local mark = markScope(self)
	bindLocal(self, stat.var, visible)
	setTop(self, visible + 1)
	visitBlockNoScope(self, body, visible + 1)
	closeScope(self, mark, visible)

	if containsClosure(body, self.closureMemo) then
		emit(self, { op = "closeupvals", a = visible })
	end

	local loopBack = here(self)
	prep.target = loopBack
	local loop = emitJump(self, if unitStep then "forloop1" else "forloop", base)
	loop.target = bodyStart

	popLoop(self, here(self), loopBack)
	setTop(self, base)
end

function visitStatForIn(self: Codegen, stat: AstStatForIn): ()
	local base = getTop(self)
	visitExprList(self, stat.values, base, 3)
	setTop(self, base + 3)

	local prep = emitJump(self, "forgprep", base)
	local bodyStart = here(self)

	local body = stat.body
	pushLoop(self, if containsClosure(body, self.closureMemo) then base + 3 else nil)
	local mark = markScope(self)
	local vars = stat.vars
	local nvars = #vars
	for i = 1, nvars do
		bindLocal(self, vars[i], base + 2 + i)
	end
	setTop(self, base + 3 + nvars)
	visitBlockNoScope(self, body, base + 3 + nvars)
	closeScope(self, mark, base + 3)

	if containsClosure(body, self.closureMemo) then
		emit(self, { op = "closeupvals", a = base + 3 })
	end

	local loopBack = here(self)
	prep.target = loopBack
	local loopOp = if nvars == 1 then "forgloop1" elseif nvars == 2 then "forgloop2" else "forgloop"
	local loopHint: { TypeInfo.Type }? = nil
	local ti = self.typeInfo
	if ti ~= nil then
		for i = 1, nvars do
			local vt = ti.localTypes[vars[i]]
			if vt ~= nil then
				if loopHint == nil then loopHint = {} end
				;(loopHint :: { TypeInfo.Type })[i] = vt
			end
		end
	end
	local loop = emitJump(self, loopOp, base)
	loop.target = bodyStart
	if loopHint ~= nil then loop.loopTypeHints = loopHint end
	if nvars > 2 then
		loop.aux = nvars
	end

	popLoop(self, here(self), loopBack)
	setTop(self, base)
end

function visitStatFunction(self: Codegen, stat: AstStatFunction): ()
	local dst = push(self)
	visitClosure(self, stat.func, dst)
	emitStore(self, stat.name, dst)
	setTop(self, localTop(self))
end

function visitStatLocalFunction(self: Codegen, stat: AstStatLocalFunction): ()
	local nameLocal = stat.name :: AstLocal
	self.localFunctions[nameLocal] = true
	local reg = getTop(self)
	bindLocal(self, nameLocal, reg)
	setTop(self, reg + 1)
	visitClosure(self, stat.func, reg, nameLocal)
	setTop(self, reg + 1)
end

function visitStatLocal(self: Codegen, stat: AstStatLocal): ()
	local vars = stat.vars
	local values = stat.values
	local n = #vars
	local base = getTop(self)
	visitExprList(self, values, base, n)
	for i = 1, n do
		bindLocal(self, vars[i], base + (i - 1))
		-- `local f = function ... end` never reassigned calls like `local function f`
		local value = values[i]
		if value ~= nil and value.kind == "ExprFunction" and not self.writtenLocals[vars[i]] then
			self.localFunctions[vars[i]] = true
		end
	end
	setTop(self, base + n)
end

function visitStatReturn(self: Codegen, stat: AstStatReturn): ()
	local list = stat.list
	local n = #list
	if n == 0 then
		emit(self, { op = "return", a = 0, b = 1 })
		return
	end
	local base = getTop(self)
	local last = list[n]
	if n == 1 and last.kind == "ExprCall" then
		emitTailCall(self, last, base)
		setTop(self, base)
		return
	end
	if isMultiValue(last) then
		visitExprList(self, list, base, -1)
		emit(self, { op = "return", a = base, b = 0 })
	else
		visitExprList(self, list, base, n)
		emit(self, { op = "return", a = base, b = n + 1 })
	end
	setTop(self, base)
end

function emitTailCall(self: Codegen, node: AstExprCall, base: number): ()
	setTop(self, base)
	local selfOffset = 0
	local selfInsn: Insn? = nil
	if node.self then
		selfInsn = methodObject(self, node, base)
		selfOffset = 1
	else
		visitExprInto(self, node.func, base)
		setTop(self, base + 1)
	end

	local args = node.args
	local nargs = #args
	for i = 1, nargs do
		local arg = args[i]
		local dst = push(self)
		if i == nargs and isMultiValue(arg) then
			if arg.kind == "ExprCall" then
				visitCall(self, arg, dst, 0)
			else
				emit(self, { op = "newvararg", a = dst, b = 0 })
			end
			if selfInsn then emit(self, selfInsn) end
			emit(self, { op = "tailcall", a = base, b = 0 })
			return
		else
			visitExprInto(self, arg, dst)
			setTop(self, dst + 1)
		end
	end
	local numArgs = selfOffset + nargs
	if selfInsn then emit(self, selfInsn) end
	emit(self, { op = "tailcall", a = base, b = numArgs + 1 })
end

function Codegen.compile(root: AstStatBlock, hotcomments: { HotComment }?): Module
	local written, consts = analyzeLocals(root)
	local typeInfo = TypeInfo.analyze(root, hotcomments)
	local rootProto: Proto = {
		id = 1,
		numparams = 0,
		isvararg = true,
		maxstack = 0,
		numupvals = 0,
		code = {},
		upvals = {},
	}
	local rootPs: ProtoState = {
		proto = rootProto,
		locals = {},
		localStack = {},
		top = 0,
		parent = nil,
		breaks = {},
		continues = {},
		loopClose = {},
	}
	local self: Codegen = {
		module = {
			mainId = 1,
			protos = { rootProto },
			constants = {},
			nativeModule = if typeInfo.nativeModule then true else nil,
			strictMode = if typeInfo.strictMode then true else nil,
			hasTypes = if typeInfo.hasAnnotations then true else nil,
		},
		constMap = {},
		ps = rootPs,
		stateStack = { rootPs },
		localFunctions = {},
		writtenLocals = written,
		closureMemo = {},
		typeInfo = typeInfo,
		currentLine = 0,
	}
	local savedConstLocals = activeConstLocals
	activeConstLocals = consts

	local ok, err = pcall(function()
		visitBlock(self, root)
		emit(self, { op = "return", a = 0, b = 1 })
	end)
	activeConstLocals = savedConstLocals
	if not ok then
		error(err, 0)
	end

	return self.module
end

return Codegen
