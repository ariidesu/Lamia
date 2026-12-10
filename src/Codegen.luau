--!strict

local IR = require("@lamia/IR")

type Insn = IR.Insn
type Proto = IR.Proto
type Module = IR.Module

local Codegen = {}

export type ProtoState = {
	proto: Proto,
	locals: { [any]: number },
	localStack: { { al: any, reg: number, captured: boolean? } },
	top: number,
	parent: ProtoState?,
	breaks: { { Insn } },
	continues: { { Insn } },
}

export type Codegen = {
	module: Module,
	constMap: { [any]: number },
	ps: ProtoState,
	stateStack: { ProtoState },
	localFunctions: { [any]: boolean },
	writtenLocals: { [any]: boolean },
	closureMemo: { [any]: boolean },
}

-- Sentinels distinguish nil and -0.0 from 0.0 in constMap.
local NIL_KEY = newproxy(false)
local NEGATIVE_ZERO_KEY = newproxy(false)

local function collectWrittenLocals(root: any): { [any]: boolean }
	local written: { [any]: boolean } = {}
	local seen: { [any]: boolean } = {}

	local function mark(target: any)
		if type(target) == "table" and target.kind == "ExprLocal" then
			written[target["local"]] = true
		end
	end

	local function visit(node: any)
		if type(node) ~= "table" or seen[node] then
			return
		end
		seen[node] = true
		local kind = node.kind
		if kind == "StatAssign" then
			for _, target in node.vars do mark(target) end
		elseif kind == "StatCompoundAssign" then
			mark(node.var)
		elseif kind == "StatFunction" then
			mark(node.name)
		end
		for key, value in node do
			if key ~= "local" and key ~= "cstNode" then
				if type(value) == "table" then
					visit(value)
				end
			end
		end
	end

	visit(root)
	return written
end

function Codegen.constant(self: Codegen, value: any): number
	local key = if value == nil then NIL_KEY else value
	if value == 0 and 1 / value < 0 then key = NEGATIVE_ZERO_KEY end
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

function Codegen.push(self: Codegen): number
	local ps = self.ps
	local reg = ps.top
	ps.top += 1
	if ps.top > ps.proto.maxstack then
		ps.proto.maxstack = ps.top
	end
	checkRegisterLimit(ps)
	return reg
end

function Codegen.pushN(self: Codegen, n: number): number
	local ps = self.ps
	local base = ps.top
	ps.top += n
	if ps.top > ps.proto.maxstack then
		ps.proto.maxstack = ps.top
	end
	checkRegisterLimit(ps)
	return base
end

function Codegen.setTop(self: Codegen, reg: number)
	local ps = self.ps
	ps.top = reg
	if reg > ps.proto.maxstack then
		ps.proto.maxstack = reg
		checkRegisterLimit(ps)
	end
end

function Codegen.getTop(self: Codegen): number
	return self.ps.top
end

function Codegen.emit(self: Codegen, insn: Insn): number
	local code = self.ps.proto.code
	local i = #code + 1
	if insn.line == nil then
		insn.line = (self :: any).currentLine or 0
	end
	code[i] = insn
	return i
end

function Codegen.emitJump(self: Codegen, op: string, a: number?): Insn
	local insn: Insn = { op = op, a = a }
	Codegen.emit(self, insn)
	return insn
end

function Codegen.here(self: Codegen): number
	return #self.ps.proto.code + 1
end

function Codegen.pushProto(self: Codegen, numparams: number, isvararg: boolean): ProtoState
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
	}
	self.ps = ps
	table.insert(self.stateStack, ps)
	return ps
end

function Codegen.popProto(self: Codegen)
	table.remove(self.stateStack)
	self.ps = self.stateStack[#self.stateStack]
end

function Codegen.bindLocal(self: Codegen, astlocal: any, reg: number)
	local ps = self.ps
	ps.locals[astlocal] = reg
	table.insert(ps.localStack, { al = astlocal, reg = reg })
end

function Codegen.markScope(self: Codegen): number
	return #self.ps.localStack
end

-- Close any captured locals in the exiting scope before recycling their registers.
function Codegen.closeScope(self: Codegen, mark: number, restoreTop: number)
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
		Codegen.emit(self, { op = "closeupvals", a = lowestCaptured })
	end
	Codegen.setTop(self, restoreTop)
end

function Codegen.resolveLocalOrUpval(self: Codegen, astlocal: any): (string, number)
	local reg = self.ps.locals[astlocal]
	if reg ~= nil then
		return "local", reg
	end
	local chain: { ProtoState } = {}
	local cursor: ProtoState? = self.ps
	while cursor do
		table.insert(chain, cursor)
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
			return "upval", Codegen.linkUpvalue(self, chain, depth, astlocal, ownerReg)
		end
	end
	return "global", 0
end

function Codegen.linkUpvalue(
	self: Codegen,
	chain: { ProtoState },
	ownerDepth: number,
	astlocal: any,
	ownerReg: number
): number
	local childUpvalIndex = -1
	for depth = ownerDepth - 1, 1, -1 do
		local ps = chain[depth]
		local proto = ps.proto
		local found = -1
		local marker = ps.locals
		local cache = (proto :: any).__upvalCache
		if cache == nil then
			cache = {}
			;(proto :: any).__upvalCache = cache
		end
		if cache[astlocal] ~= nil then
			found = cache[astlocal]
		else
			local desc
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

local function isMultiValue(node: any): boolean
	local k = node.kind
	return k == "ExprCall" or k == "ExprVarargs"
end

local function containsClosure(node: any, memo: { [any]: boolean }): boolean
	if type(node) ~= "table" then
		return false
	end
	local kind = node.kind
	if kind == "ExprFunction" or kind == "StatFunction" or kind == "StatLocalFunction" then
		return true
	end
	local isBlock = kind == "StatBlock"
	if isBlock then
		local cached = memo[node]
		if cached ~= nil then
			return cached
		end
	end
	local result = false
	for k, v in node do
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
		memo[node] = result
	end
	return result
end

local function unwrapGroup(node: any): any
	while node.kind == "ExprGroup" or node.kind == "ExprTypeAssertion" or node.kind == "ExprInstantiate" do
		node = node.expr
	end
	return node
end

local function isSimpleRead(node: any): boolean
	local k = unwrapGroup(node).kind
	return k == "ExprLocal"
		or k == "ExprConstantNumber"
		or k == "ExprConstantInteger"
		or k == "ExprConstantString"
		or k == "ExprConstantBool"
		or k == "ExprConstantNil"
end

function Codegen.visitExpr(self: Codegen, node: any): number
	local dst = Codegen.push(self)
	Codegen.visitExprInto(self, node, dst)
	return dst
end

function Codegen.visitExprDirect(self: Codegen, node: any): number
	local inner = unwrapGroup(node)
	if inner.kind == "ExprLocal" then
		local reg = self.ps.locals[inner["local"]]
		if reg ~= nil then
			return reg
		end
	end
	return Codegen.visitExpr(self, node)
end

function Codegen.visitExprLhs(self: Codegen, lhsNode: any, rhsNode: any): number
	local inner = unwrapGroup(lhsNode)
	if inner.kind == "ExprLocal" then
		local al = inner["local"]
		local reg = self.ps.locals[al]
		if reg ~= nil and (not self.writtenLocals[al] or isSimpleRead(rhsNode)) then
			return reg
		end
	end
	return Codegen.visitExpr(self, lhsNode)
end

function Codegen.visitExprInto(self: Codegen, node: any, dst: number)
	local kind = node.kind
	if kind == "ExprGroup" then
		Codegen.visitExprInto(self, node.expr, dst)
	elseif kind == "ExprConstantNil" then
		Codegen.emit(self, { op = "loadnil", a = dst })
	elseif kind == "ExprConstantBool" then
		Codegen.emit(self, { op = "loadbool", a = dst, b = if node.value then 1 else 0 })
	elseif kind == "ExprConstantNumber" then
		Codegen.loadConstInto(self, node.value, dst)
	elseif kind == "ExprConstantInteger" then
		local v = node.value
		if v == nil then
			local low = node.low or 0
			local high = node.high or 0
			v = high * 4294967296 + low
		end
		Codegen.loadConstInto(self, v, dst)
	elseif kind == "ExprConstantString" then
		Codegen.loadConstInto(self, node.value, dst)
	elseif kind == "ExprLocal" then
		local astlocal = node["local"]
		local how, idx = Codegen.resolveLocalOrUpval(self, astlocal)
		if how == "local" then
			if idx ~= dst then
				Codegen.emit(self, { op = "move", a = dst, b = idx })
			end
		else
			Codegen.emit(self, { op = "getupval", a = dst, b = idx })
		end
	elseif kind == "ExprGlobal" then
		local k = Codegen.constant(self, node.name)
		Codegen.emit(self, { op = "getglobal", a = dst, aux = k })
	elseif kind == "ExprVarargs" then
		Codegen.emit(self, { op = "newvararg", a = dst, b = 2 })
	elseif kind == "ExprCall" then
		Codegen.visitCall(self, node, dst, 2)
	elseif kind == "ExprIndexName" then
		local exprNode = node.expr
		local importGlobalK: number? = nil
		local importMiddleK: number? = nil
		if exprNode.kind == "ExprGlobal" then
			local gk = Codegen.constant(self, exprNode.name)
			if gk <= 256 then
				importGlobalK = gk
			end
		elseif exprNode.kind == "ExprIndexName" and exprNode.expr.kind == "ExprGlobal" then
			local gk = Codegen.constant(self, exprNode.expr.name)
			local mk = Codegen.constant(self, exprNode.index)
			if gk <= 256 and mk <= 256 then
				importGlobalK = gk
				importMiddleK = mk
			end
		end
		if importGlobalK ~= nil then
			local fk = Codegen.constant(self, node.index)
			if importMiddleK ~= nil then
				Codegen.emit(self, { op = "getimport3", a = dst, b = importGlobalK, c = importMiddleK, aux = fk })
			else
				Codegen.emit(self, { op = "getimport", a = dst, b = importGlobalK, aux = fk })
			end
			Codegen.setTop(self, dst + 1)
		else
			local obj = Codegen.visitExprDirect(self, node.expr)
			local k = Codegen.constant(self, node.index)
			Codegen.emit(self, { op = "gettablek", a = dst, b = obj, aux = k })
			Codegen.setTop(self, dst + 1)
		end
	elseif kind == "ExprIndexExpr" then
		local obj = Codegen.visitExprLhs(self, node.expr, node.index)
		local key = Codegen.visitExprDirect(self, node.index)
		Codegen.emit(self, { op = "gettable", a = dst, b = obj, c = key })
		Codegen.setTop(self, dst + 1)
	elseif kind == "ExprUnary" then
		Codegen.visitUnary(self, node, dst)
	elseif kind == "ExprBinary" then
		Codegen.visitBinary(self, node, dst)
	elseif kind == "ExprIfElse" then
		Codegen.visitIfElse(self, node, dst)
	elseif kind == "ExprFunction" then
		Codegen.visitClosure(self, node, dst)
	elseif kind == "ExprTable" then
		Codegen.visitTable(self, node, dst)
	elseif kind == "ExprInterpString" then
		Codegen.visitInterpString(self, node, dst)
	elseif kind == "ExprTypeAssertion" or kind == "ExprInstantiate" then
		Codegen.visitExprInto(self, node.expr, dst)
	else
		error(`Codegen: unhandled expression kind '{kind}'`)
	end
end

local BINOP_TO_OP = {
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
local BINOP_KVARIANT = {
	add = "addk",
	sub = "subk",
	mul = "mulk",
	div = "divk",
	idiv = "idivk",
	mod = "modk",
	pow = "powk",
}

function Codegen.visitUnary(self: Codegen, node: any, dst: number)
	local op = node.op
	local operand = Codegen.visitExprDirect(self, node.expr)
	local opname = if op == 0 then "not" elseif op == 1 then "neg" else "len"
	Codegen.emit(self, { op = opname, a = dst, b = operand })
	Codegen.setTop(self, dst + 1)
end

local function constLiteral(node: any): (boolean, any)
	local k = node.kind
	if k == "ExprConstantNumber" then
		return true, node.value
	elseif k == "ExprConstantInteger" then
		local value = node.value
		if value == nil then value = (node.high or 0) * 4294967296 + (node.low or 0) end
		return true, value
	elseif k == "ExprConstantString" then
		return true, node.value
	elseif k == "ExprConstantBool" then
		return true, node.value
	elseif k == "ExprGroup" then
		return constLiteral(node.expr)
	end
	return false, nil
end

function Codegen.visitBinary(self: Codegen, node: any, dst: number)
	local op = node.op
	if op == 14 or op == 15 then
		Codegen.visitLogical(self, node, dst)
		return
	end

	local opname = BINOP_TO_OP[op]
	if opname == nil then
		error(`Codegen: unhandled binary op {op}`)
	end

	local kvar = BINOP_KVARIANT[opname]
	if kvar then
		local isConst, value = constLiteral(node.right)
		if isConst and type(value) == "number" then
			local k = Codegen.constant(self, value)
			if k <= 256 then
				local lhs = Codegen.visitExprDirect(self, node.left)
				Codegen.emit(self, { op = kvar, a = dst, b = lhs, c = k })
				Codegen.setTop(self, dst + 1)
				return
			end
		end
	end

	if opname == "sub" or opname == "div" then
		local isConst, value = constLiteral(node.left)
		if isConst and type(value) == "number" then
			local k = Codegen.constant(self, value)
			if k <= 256 then
				local rhs = Codegen.visitExprDirect(self, node.right)
				Codegen.emit(self, {
					op = if opname == "sub" then "subrk" else "divrk",
					a = dst,
					b = k,
					c = rhs,
				})
				Codegen.setTop(self, dst + 1)
				return
			end
		end
	end

	if opname == "concat" then
		local lhs = Codegen.visitExpr(self, node.left)
		local rhs = Codegen.visitExpr(self, node.right)
		Codegen.emit(self, { op = opname, a = dst, b = lhs, c = rhs })
		Codegen.setTop(self, dst + 1)
		return
	end

	local lhs = Codegen.visitExprLhs(self, node.left, node.right)
	local rhs = Codegen.visitExprDirect(self, node.right)
	Codegen.emit(self, { op = opname, a = dst, b = lhs, c = rhs })
	Codegen.setTop(self, dst + 1)
end

function Codegen.visitLogical(self: Codegen, node: any, dst: number)
	Codegen.visitExprInto(self, node.left, dst)
	Codegen.setTop(self, dst + 1)
	local jop = if node.op == 14 then "jumpifnot" else "jumpif"
	local jmp = Codegen.emitJump(self, jop, dst)
	Codegen.visitExprInto(self, node.right, dst)
	Codegen.setTop(self, dst + 1)
	jmp.target = Codegen.here(self)
end

local function emitCompareFalse(self: Codegen, opname: string, leftNode: any, rightNode: any): Insn
	local isConst, value = constLiteral(rightNode)
	local vtype = type(value)
	local constOk = isConst and (
		vtype == "number"
		or vtype == "string"
		or (vtype == "boolean" and (opname == "eq" or opname == "ne"))
	)
	if constOk then
		local constant = Codegen.constant(self, value)
		if constant <= 256 then
			local lhs = Codegen.visitExprDirect(self, leftNode)
			local branch: Insn = {
				op = "jumpifnot" .. opname .. "k",
				a = 0,
				b = lhs,
				c = constant,
			}
			Codegen.emit(self, branch)
			return branch
		end
	end
	local lhs = Codegen.visitExprLhs(self, leftNode, rightNode)
	local rhs = Codegen.visitExprDirect(self, rightNode)
	local branch: Insn = { op = "jumpifnot" .. opname, a = 0, b = lhs, c = rhs }
	Codegen.emit(self, branch)
	return branch
end

-- Jumps when node is truthy; ordered comparisons keep NaN-safe sense instead of inverting.
function Codegen.visitConditionTrue(self: Codegen, node: any): { Insn }
	local kind = node.kind
	if kind == "ExprGroup" or kind == "ExprTypeAssertion" or kind == "ExprInstantiate" then
		return Codegen.visitConditionTrue(self, node.expr)
	end

	if kind == "ExprUnary" and node.op == 0 then
		return Codegen.visitConditionFalse(self, node.expr)
	end

	if kind == "ExprBinary" then
		local op = node.op
		if op == 15 then
			local base = Codegen.getTop(self)
			local exits = Codegen.visitConditionTrue(self, node.left)
			Codegen.setTop(self, base)
			local rightExits = Codegen.visitConditionTrue(self, node.right)
			for _, exit in rightExits do
				table.insert(exits, exit)
			end
			return exits
		elseif op == 14 then
			local base = Codegen.getTop(self)
			local falseExits = Codegen.visitConditionFalse(self, node.left)
			Codegen.setTop(self, base)
			local trueExits = Codegen.visitConditionTrue(self, node.right)
			local fallthrough = Codegen.here(self)
			for _, exit in falseExits do
				exit.target = fallthrough
			end
			return trueExits
		end

		local opname = BINOP_TO_OP[op]
		if opname == "eq" then
			return { emitCompareFalse(self, "ne", node.left, node.right) }
		elseif opname == "ne" then
			return { emitCompareFalse(self, "eq", node.left, node.right) }
		elseif opname == "lt" or opname == "le" or opname == "gt" or opname == "ge" then
			local skip = emitCompareFalse(self, opname, node.left, node.right)
			local hit = Codegen.emitJump(self, "jump")
			skip.target = Codegen.here(self)
			return { hit }
		end
	end

	local condition = Codegen.visitExprDirect(self, node)
	local branch = Codegen.emitJump(self, "jumpif", condition)
	branch.note = "discardCondition"
	return { branch }
end

function Codegen.visitConditionFalse(self: Codegen, node: any): { Insn }
	local kind = node.kind
	if kind == "ExprGroup" or kind == "ExprTypeAssertion" or kind == "ExprInstantiate" then
		return Codegen.visitConditionFalse(self, node.expr)
	end

	if kind == "ExprUnary" and node.op == 0 then
		return Codegen.visitConditionTrue(self, node.expr)
	end

	if kind == "ExprBinary" then
		local op = node.op
		if op == 14 then
			local base = Codegen.getTop(self)
			local exits = Codegen.visitConditionFalse(self, node.left)
			Codegen.setTop(self, base)
			local rightExits = Codegen.visitConditionFalse(self, node.right)
			for _, exit in rightExits do
				table.insert(exits, exit)
			end
			return exits
		elseif op == 15 then
			local base = Codegen.getTop(self)
			local trueExits = Codegen.visitConditionTrue(self, node.left)
			Codegen.setTop(self, base)
			local falseExits = Codegen.visitConditionFalse(self, node.right)
			local fallthrough = Codegen.here(self)
			for _, exit in trueExits do
				exit.target = fallthrough
			end
			return falseExits
		end

		local opname = BINOP_TO_OP[op]
		if opname == "eq" or opname == "ne" or opname == "lt" or opname == "le"
			or opname == "gt" or opname == "ge" then
			return { emitCompareFalse(self, opname, node.left, node.right) }
		end
	end

	local condition = Codegen.visitExprDirect(self, node)
	local branch = Codegen.emitJump(self, "jumpifnot", condition)
	branch.note = "discardCondition"
	return { branch }
end

function Codegen.visitIfElse(self: Codegen, node: any, dst: number)
	local toElse = Codegen.visitConditionFalse(self, node.condition)
	Codegen.setTop(self, dst)
	Codegen.visitExprInto(self, node.trueExpr, dst)
	Codegen.setTop(self, dst + 1)
	local toEnd = Codegen.emitJump(self, "jump")
	local elseTarget = Codegen.here(self)
	for _, branch in toElse do
		branch.target = elseTarget
	end
	Codegen.visitExprInto(self, node.falseExpr, dst)
	Codegen.setTop(self, dst + 1)
	toEnd.target = Codegen.here(self)
end

function Codegen.visitInterpString(self: Codegen, node: any, dst: number)
	local strings = node.strings
	local exprs = node.expressions
	local base = dst
	Codegen.setTop(self, base)
	local parts = 0
	for i = 1, #strings do
		local litReg = Codegen.push(self)
		Codegen.loadConstInto(self, strings[i], litReg)
		parts += 1
		if exprs[i] ~= nil then
			local fnReg = Codegen.push(self)
			local k = Codegen.constant(self, "tostring")
			Codegen.emit(self, { op = "getglobal", a = fnReg, aux = k })
			Codegen.setTop(self, fnReg + 1)
			local argReg = Codegen.push(self)
			Codegen.visitExprInto(self, exprs[i], argReg)
			Codegen.setTop(self, argReg + 1)
			Codegen.emit(self, { op = "call", a = fnReg, b = 2, c = 2 })
			Codegen.setTop(self, fnReg + 1)
			parts += 1
		end
	end
	if parts == 0 then
		Codegen.emit(self, { op = "loadk", a = dst, aux = Codegen.constant(self, "") })
	elseif parts == 1 then
		if base ~= dst then
			Codegen.emit(self, { op = "move", a = dst, b = base })
		end
	else
		Codegen.emit(self, { op = "concat", a = dst, b = base, c = base + parts - 1 })
	end
	Codegen.setTop(self, dst + 1)
end

function Codegen.visitClosure(self: Codegen, node: any, dst: number, selfLocal: any?)
	local args = node.args
	local numparams = #args
	local hasSelf = node.self ~= nil
	if hasSelf then
		numparams += 1
	end
	local isvararg = node.vararg == true

	local parentPs = self.ps
	local childPs = Codegen.pushProto(self, numparams, isvararg)
	local childProto = childPs.proto
	childProto.debugname = node.debugname

	local reg = 0
	if hasSelf then
		Codegen.bindLocal(self, node.self, reg)
		reg += 1
	end
	for _, al in args do
		Codegen.bindLocal(self, al, reg)
		reg += 1
	end
	Codegen.setTop(self, reg)

	Codegen.visitBlock(self, node.body)
	if selfLocal ~= nil and not self.writtenLocals[selfLocal] then
		local cache = (childProto :: any).__upvalCache
		if cache ~= nil then childProto.selfupval = cache[selfLocal] end
	end
	Codegen.emit(self, { op = "return", a = 0, b = 1 })

	Codegen.popProto(self)
	self.ps = parentPs
	Codegen.emit(self, { op = "closure", a = dst, c = childProto.id - 1 })
	Codegen.setTop(self, dst + 1)
end

function Codegen.visitTable(self: Codegen, node: any, dst: number)
	local items = node.items

	if #items > 0 then
		local entries = {}
		local templatable = true
		for _, item in items do
			if item.kind ~= "Record" or item.key.kind ~= "ExprConstantString" then
				templatable = false
				break
			end
			local valueNode = item.value
			while valueNode.kind == "ExprGroup" or valueNode.kind == "ExprTypeAssertion"
				or valueNode.kind == "ExprInstantiate" do
				valueNode = valueNode.expr
			end
			local value: any
			local kind = valueNode.kind
			if kind == "ExprConstantNil" then
				value = nil
			elseif kind == "ExprConstantBool" or kind == "ExprConstantNumber" or kind == "ExprConstantString" then
				value = valueNode.value
			elseif kind == "ExprConstantInteger" then
				value = valueNode.value
				if value == nil then
					value = (valueNode.high or 0) * 4294967296 + (valueNode.low or 0)
				end
			else
				templatable = false
				break
			end
			table.insert(entries, { key = item.key.value, value = value })
		end
		if templatable then
			local index = #self.module.constants + 1
			self.module.constants[index] = { kind = "tableTemplate", entries = entries }
			Codegen.emit(self, { op = "duptable", a = dst, aux = index })
			Codegen.setTop(self, dst + 1)
			return
		end
	end

	local arrayCapacity = 0
	for _, item in items do
		if item.kind == "List" then
			arrayCapacity += 1
		end
	end
	Codegen.emit(self, { op = "newtable", a = dst, b = math.min(arrayCapacity, 255), c = 0 })
	Codegen.setTop(self, dst + 1)

	local arrayCount = 0
	local pendingBase: number? = nil
	local arrayIndex = 1

	local function flushArray()
		if pendingBase ~= nil and arrayCount > 0 then
			Codegen.emit(self, {
				op = "setlist",
				a = dst,
				b = pendingBase,
				c = arrayCount + 1,
				aux = arrayIndex - arrayCount,
			})
			Codegen.setTop(self, pendingBase)
			pendingBase = nil
			arrayCount = 0
		end
	end

	local n = #items
	for i, item in items do
		local ikind = item.kind
		if ikind == "List" then
			if pendingBase == nil then
				pendingBase = Codegen.getTop(self)
			end
			local slot = Codegen.push(self)
			if i == n and isMultiValue(item.value) then
				if item.value.kind == "ExprCall" then
					Codegen.visitCall(self, item.value, slot, 0)
				else
					Codegen.emit(self, { op = "newvararg", a = slot, b = 0 })
				end
				Codegen.emit(self, { op = "setlist", a = dst, b = pendingBase, c = 0, aux = arrayIndex - arrayCount })
				Codegen.setTop(self, pendingBase)
				pendingBase = nil
				arrayCount = 0
				arrayIndex += 1
			else
				Codegen.visitExprInto(self, item.value, slot)
				Codegen.setTop(self, slot + 1)
				arrayCount += 1
				arrayIndex += 1
				if arrayCount >= 50 then
					flushArray()
				end
			end
		elseif ikind == "Record" then
			flushArray()
			local key = item.key
			local keyval
			if key.kind == "ExprConstantString" then
				keyval = key.value
			else
				keyval = nil
			end
			if keyval ~= nil then
				local valReg = Codegen.visitExprDirect(self, item.value)
				Codegen.emit(self, { op = "settablek", a = valReg, b = dst, aux = Codegen.constant(self, keyval) })
			else
				local valReg = Codegen.push(self)
				Codegen.visitExprInto(self, item.value, valReg)
				Codegen.setTop(self, valReg + 1)
				local keyReg = Codegen.push(self)
				Codegen.visitExprInto(self, key, keyReg)
				Codegen.emit(self, { op = "settable", a = valReg, b = dst, c = keyReg })
			end
			Codegen.setTop(self, dst + 1)
		else
			flushArray()
			local keyReg = Codegen.push(self)
			Codegen.visitExprInto(self, item.key, keyReg)
			Codegen.setTop(self, keyReg + 1)
			local valReg = Codegen.push(self)
			Codegen.visitExprInto(self, item.value, valReg)
			Codegen.setTop(self, valReg + 1)
			Codegen.emit(self, { op = "settable", a = valReg, b = dst, c = keyReg })
			Codegen.setTop(self, dst + 1)
		end
	end
	flushArray()
	Codegen.setTop(self, dst + 1)
end

function Codegen.loadConstInto(self: Codegen, value: any, dst: number)
	if type(value) == "number" and value % 1 == 0 and value >= -32768 and value <= 32767
		and (value ~= 0 or 1 / value > 0) then
		Codegen.emit(self, { op = "loadn", a = dst, c = value })
	else
		local k = Codegen.constant(self, value)
		Codegen.emit(self, { op = "loadk", a = dst, aux = k })
	end
end

function Codegen.visitCall(self: Codegen, node: any, base: number, nresults: number)
	Codegen.setTop(self, base)
	if node.self then
		local funcNode = node.func
		local objReg = Codegen.visitExprDirect(self, funcNode.expr)
		local k = Codegen.constant(self, funcNode.index)
		Codegen.setTop(self, base)
		Codegen.emit(self, { op = "self", a = base, b = objReg, aux = k })
		Codegen.setTop(self, base + 2)
	else
		Codegen.visitExprInto(self, node.func, base)
		Codegen.setTop(self, base + 1)
	end

	local likelyInternal = not node.self and node.func.kind == "ExprLocal"
		and self.localFunctions[node.func["local"]] == true
		and not self.writtenLocals[node.func["local"]]
	local argBase = Codegen.getTop(self)
	local args = node.args
	local nargs = #args
	local selfOffset = if node.self then 1 else 0

	for i = 1, nargs do
		local arg = args[i]
		if i == nargs and isMultiValue(arg) then
			local dst = Codegen.push(self)
			if arg.kind == "ExprCall" then
				Codegen.visitCall(self, arg, dst, 0)
			else
				Codegen.emit(self, { op = "newvararg", a = dst, b = 0 })
			end
			local total = (argBase - base) + selfOffset + (nargs - 1)
			local call: Insn = { op = "call", a = base, b = 0, c = nresults }
			;(call :: any).__internal = likelyInternal
			Codegen.emit(self, call)
			return
		else
			local dst = Codegen.push(self)
			Codegen.visitExprInto(self, arg, dst)
			Codegen.setTop(self, dst + 1)
		end
	end

	local numArgs = selfOffset + nargs
	local call: Insn = { op = "call", a = base, b = numArgs + 1, c = nresults }
	;(call :: any).__internal = likelyInternal
	Codegen.emit(self, call)
	if nresults ~= 0 then
		Codegen.setTop(self, base + (nresults - 1))
	end
end

function Codegen.visitExprList(self: Codegen, exprs: { any }, base: number, want: number)
	Codegen.setTop(self, base)
	local n = #exprs
	if n == 0 then
		for i = 0, want - 1 do
			Codegen.emit(self, { op = "loadnil", a = base + i })
		end
		Codegen.setTop(self, base + math.max(want, 0))
		return
	end
	for i = 1, n do
		local expr = exprs[i]
		local dst = base + (i - 1)
		Codegen.setTop(self, dst)
		if i == n and isMultiValue(expr) and want < 0 then
			if expr.kind == "ExprCall" then
				Codegen.visitCall(self, expr, dst, 0)
			else
				Codegen.emit(self, { op = "newvararg", a = dst, b = 0 })
			end
			return
		elseif i == n and isMultiValue(expr) and want > n then
			local extra = want - n + 1
			if expr.kind == "ExprCall" then
				Codegen.visitCall(self, expr, dst, extra + 1)
			else
				Codegen.emit(self, { op = "newvararg", a = dst, b = extra + 1 })
			end
			Codegen.setTop(self, base + want)
			return
		else
			Codegen.visitExprInto(self, expr, dst)
			Codegen.setTop(self, dst + 1)
		end
	end
	if want > n then
		for i = n, want - 1 do
			Codegen.emit(self, { op = "loadnil", a = base + i })
		end
		Codegen.setTop(self, base + want)
	elseif want >= 0 then
		Codegen.setTop(self, base + want)
	end
end

function Codegen.localTop(self: Codegen): number
	local stack = self.ps.localStack
	local last = stack[#stack]
	if last then
		return last.reg + 1
	end
	return 0
end

function Codegen.visitBlock(self: Codegen, block: any)
	local mark = Codegen.markScope(self)
	local entryTop = Codegen.getTop(self)
	for _, stat in block.body do
		Codegen.visitStat(self, stat)
		Codegen.setTop(self, Codegen.localTop(self))
	end
	Codegen.closeScope(self, mark, entryTop)
end

function Codegen.visitBlockNoScope(self: Codegen, block: any, baseTop: number)
	for _, stat in block.body do
		Codegen.visitStat(self, stat)
		Codegen.setTop(self, Codegen.localTop(self))
	end
end

function Codegen.visitStat(self: Codegen, stat: any)
	if stat.location then
		local begin = stat.location.begin
		;(self :: any).currentLine = (if type(begin) == "table" then begin.line else begin.x) + 1
	end
	local kind = stat.kind
	if kind == "StatBlock" then
		Codegen.visitBlock(self, stat)
	elseif kind == "StatLocal" then
		Codegen.visitStatLocal(self, stat)
	elseif kind == "StatExpr" then
		local expr = stat.expr
		if expr.kind == "ExprCall" then
			local base = Codegen.getTop(self)
			Codegen.visitCall(self, expr, base, 1)
			Codegen.setTop(self, base)
		else
			local r = Codegen.visitExpr(self, expr)
			Codegen.setTop(self, r)
		end
	elseif kind == "StatReturn" then
		Codegen.visitStatReturn(self, stat)
	elseif kind == "StatAssign" then
		Codegen.visitStatAssign(self, stat)
	elseif kind == "StatCompoundAssign" then
		Codegen.visitStatCompound(self, stat)
	elseif kind == "StatIf" then
		Codegen.visitStatIf(self, stat)
	elseif kind == "StatWhile" then
		Codegen.visitStatWhile(self, stat)
	elseif kind == "StatRepeat" then
		Codegen.visitStatRepeat(self, stat)
	elseif kind == "StatFor" then
		Codegen.visitStatFor(self, stat)
	elseif kind == "StatForIn" then
		Codegen.visitStatForIn(self, stat)
	elseif kind == "StatFunction" then
		Codegen.visitStatFunction(self, stat)
	elseif kind == "StatLocalFunction" then
		Codegen.visitStatLocalFunction(self, stat)
	elseif kind == "StatBreak" then
		local cb = Codegen.currentLoopCloseBase(self)
		if cb ~= nil then
			Codegen.emit(self, { op = "closeupvals", a = cb })
		end
		local jmp = Codegen.emitJump(self, "jump")
		Codegen.registerBreak(self, jmp)
	elseif kind == "StatContinue" then
		local jmp = Codegen.emitJump(self, "jump")
		Codegen.registerContinue(self, jmp)
	elseif kind == "StatTypeAlias" or kind == "StatTypeFunction"
		or kind == "StatDeclareGlobal" or kind == "StatDeclareFunction"
		or kind == "StatDeclareExternType" or kind == "StatClass" then
	else
		error(`Codegen: unhandled statement kind '{kind}'`)
	end
end

function Codegen.registerBreak(self: Codegen, jmp: Insn)
	local stack = self.ps.breaks
	local top = stack[#stack]
	assert(top, "break outside loop")
	table.insert(top, jmp)
end

function Codegen.registerContinue(self: Codegen, jmp: Insn)
	local stack = self.ps.continues
	local top = stack[#stack]
	assert(top, "continue outside loop")
	table.insert(top, jmp)
end

function Codegen.pushLoop(self: Codegen, closeBase: number?)
	table.insert(self.ps.breaks, {})
	table.insert(self.ps.continues, {})
	if not (self.ps :: any).loopClose then
		(self.ps :: any).loopClose = {}
	end
	table.insert((self.ps :: any).loopClose, closeBase or false)
end

function Codegen.popLoop(self: Codegen, breakTarget: number, continueTarget: number)
	local breaks = table.remove(self.ps.breaks) :: { Insn }
	local continues = table.remove(self.ps.continues) :: { Insn }
	table.remove((self.ps :: any).loopClose)
	for _, j in breaks do
		j.target = breakTarget
	end
	for _, j in continues do
		j.target = continueTarget
	end
end

function Codegen.currentLoopCloseBase(self: Codegen): number?
	local lc = (self.ps :: any).loopClose
	if lc and #lc > 0 then
		local v = lc[#lc]
		if v ~= false then
			return v
		end
	end
	return nil
end

function Codegen.emitStore(self: Codegen, node: any, src: number)
	local kind = node.kind
	if kind == "ExprLocal" then
		local how, idx = Codegen.resolveLocalOrUpval(self, node["local"])
		if how == "local" then
			if idx ~= src then
				Codegen.emit(self, { op = "move", a = idx, b = src })
			end
		else
			Codegen.emit(self, { op = "setupval", a = src, b = idx })
		end
	elseif kind == "ExprGlobal" then
		Codegen.emit(self, { op = "setglobal", a = src, aux = Codegen.constant(self, node.name) })
	elseif kind == "ExprIndexName" then
		local obj = Codegen.visitExpr(self, node.expr)
		Codegen.emit(self, { op = "settablek", a = src, b = obj, aux = Codegen.constant(self, node.index) })
		Codegen.setTop(self, obj)
	elseif kind == "ExprIndexExpr" then
		local obj = Codegen.visitExpr(self, node.expr)
		local key = Codegen.visitExpr(self, node.index)
		Codegen.emit(self, { op = "settable", a = src, b = obj, c = key })
		Codegen.setTop(self, obj)
	else
		error(`Codegen: invalid assignment target '{kind}'`)
	end
end

function Codegen.visitStatAssign(self: Codegen, stat: any)
	local vars = stat.vars
	local values = stat.values
	local n = #vars

	local targets = {}
	for i = 1, n do
		local v = vars[i]
		local kind = v.kind
		if kind == "ExprIndexName" then
			local objReg = Codegen.visitExpr(self, v.expr)
			Codegen.setTop(self, objReg + 1)
			targets[i] = { kind = "indexk", obj = objReg, key = Codegen.constant(self, v.index) }
		elseif kind == "ExprIndexExpr" then
			local objReg = Codegen.visitExpr(self, v.expr)
			Codegen.setTop(self, objReg + 1)
			local keyReg = Codegen.visitExpr(self, v.index)
			Codegen.setTop(self, keyReg + 1)
			targets[i] = { kind = "index", obj = objReg, key = keyReg }
		else
			targets[i] = { kind = "var", node = v }
		end
	end

	local base = Codegen.getTop(self)
	Codegen.visitExprList(self, values, base, n)

	for i = n, 1, -1 do
		local t = targets[i]
		local src = base + (i - 1)
		if t.kind == "var" then
			Codegen.emitStore(self, t.node, src)
		elseif t.kind == "indexk" then
			Codegen.emit(self, { op = "settablek", a = src, b = t.obj, aux = t.key })
		else
			Codegen.emit(self, { op = "settable", a = src, b = t.obj, c = t.key })
		end
	end
	Codegen.setTop(self, Codegen.localTop(self))
end

function Codegen.visitStatCompound(self: Codegen, stat: any)
	local op = stat.op
	local opname = BINOP_TO_OP[op]
	assert(opname, `Codegen: unhandled compound op {op}`)
	local var = stat.var
	local kind = var.kind
	local target: number
	local directLocal = false
	local storeKind: string? = nil
	local storeIndex: number? = nil
	local storeObject: number? = nil
	local storeKey: number? = nil

	if kind == "ExprLocal" then
		local how, index = Codegen.resolveLocalOrUpval(self, var["local"])
		if how == "local" then
			target = index
			directLocal = true
		else
			target = Codegen.push(self)
			Codegen.emit(self, { op = "getupval", a = target, b = index })
			storeKind = "upval"
			storeIndex = index
		end
	elseif kind == "ExprGlobal" then
		target = Codegen.push(self)
		storeKind = "global"
		storeIndex = Codegen.constant(self, var.name)
		Codegen.emit(self, { op = "getglobal", a = target, aux = storeIndex })
	elseif kind == "ExprIndexName" then
		storeObject = Codegen.visitExpr(self, var.expr)
		storeKey = Codegen.constant(self, var.index)
		target = Codegen.push(self)
		Codegen.emit(self, { op = "gettablek", a = target, b = storeObject, aux = storeKey })
		storeKind = "indexk"
	elseif kind == "ExprIndexExpr" then
		storeObject = Codegen.visitExpr(self, var.expr)
		storeKey = Codegen.visitExpr(self, var.index)
		target = Codegen.push(self)
		Codegen.emit(self, { op = "gettable", a = target, b = storeObject, c = storeKey })
		storeKind = "index"
	else
		error(`Codegen: invalid compound assignment target '{kind}'`)
	end

	if opname == "concat" then
		local lhs = target
		if directLocal then
			lhs = Codegen.visitExpr(self, var)
		end
		local rhs = Codegen.visitExpr(self, stat.value)
		Codegen.emit(self, { op = opname, a = target, b = lhs, c = rhs })
	else
		local kvar = BINOP_KVARIANT[opname]
		local isConst, value = constLiteral(stat.value)
		if kvar ~= nil and isConst and type(value) == "number" then
			local constant = Codegen.constant(self, value)
			if constant <= 256 then
				Codegen.emit(self, { op = kvar, a = target, b = target, c = constant })
			else
				local rhs = Codegen.visitExprDirect(self, stat.value)
				Codegen.emit(self, { op = opname, a = target, b = target, c = rhs })
			end
		else
			local rhs = Codegen.visitExprDirect(self, stat.value)
			Codegen.emit(self, { op = opname, a = target, b = target, c = rhs })
		end
	end

	if storeKind == "upval" then
		Codegen.emit(self, { op = "setupval", a = target, b = storeIndex })
	elseif storeKind == "global" then
		Codegen.emit(self, { op = "setglobal", a = target, aux = storeIndex })
	elseif storeKind == "indexk" then
		Codegen.emit(self, { op = "settablek", a = target, b = storeObject, aux = storeKey })
	elseif storeKind == "index" then
		Codegen.emit(self, { op = "settable", a = target, b = storeObject, c = storeKey })
	end
	Codegen.setTop(self, Codegen.localTop(self))
end

function Codegen.visitStatIf(self: Codegen, stat: any)
	local endJumps: { Insn } = {}
	local node: any = stat
	while node ~= nil and node.kind == "StatIf" do
		local base = Codegen.getTop(self)
		local toNext = Codegen.visitConditionFalse(self, node.condition)
		Codegen.setTop(self, base)
		Codegen.visitBlock(self, node.thenbody)
		local elsebody = node.elsebody
		if elsebody ~= nil then
			table.insert(endJumps, Codegen.emitJump(self, "jump"))
		end
		local nextTarget = Codegen.here(self)
		for _, branch in toNext do
			branch.target = nextTarget
		end
		node = elsebody
	end
	if node ~= nil then
		Codegen.visitBlock(self, node)
	end
	local endHere = Codegen.here(self)
	for _, j in endJumps do
		j.target = endHere
	end
end

function Codegen.visitStatWhile(self: Codegen, stat: any)
	local loopTop = Codegen.here(self)
	local base = Codegen.getTop(self)
	Codegen.pushLoop(self, if containsClosure(stat.body, self.closureMemo) then base else nil)
	local exits = Codegen.visitConditionFalse(self, stat.condition)
	Codegen.setTop(self, base)
	Codegen.visitBlock(self, stat.body)
	if containsClosure(stat.body, self.closureMemo) then
		Codegen.emit(self, { op = "closeupvals", a = base })
	end
	local back = Codegen.emitJump(self, "jump")
	back.target = loopTop
	local exitTarget = Codegen.here(self)
	for _, branch in exits do
		branch.target = exitTarget
	end
	Codegen.popLoop(self, Codegen.here(self), loopTop)
end

function Codegen.visitStatRepeat(self: Codegen, stat: any)
	local loopTop = Codegen.here(self)
	local entryTop = Codegen.getTop(self)
	Codegen.pushLoop(self, if containsClosure(stat.body, self.closureMemo) then entryTop else nil)
	local mark = Codegen.markScope(self)
	for _, s in stat.body.body do
		Codegen.visitStat(self, s)
		Codegen.setTop(self, Codegen.localTop(self))
	end
	local condStart = Codegen.here(self)
	local bodyHasClosure = containsClosure(stat.body, self.closureMemo)
	if bodyHasClosure then
		local condReg = Codegen.visitExpr(self, stat.condition)
		Codegen.emit(self, { op = "closeupvals", a = entryTop })
		local back = Codegen.emitJump(self, "jumpifnot", condReg)
		back.note = "discardCondition"
		back.target = loopTop
	else
		local backs = Codegen.visitConditionFalse(self, stat.condition)
		for _, branch in backs do
			branch.target = loopTop
		end
	end
	Codegen.closeScope(self, mark, entryTop)
	Codegen.popLoop(self, Codegen.here(self), condStart)
end

function Codegen.visitStatFor(self: Codegen, stat: any)
	local base = Codegen.getTop(self)
	Codegen.setTop(self, base)
	Codegen.visitExprInto(self, stat.from, base)
	Codegen.setTop(self, base + 1)
	Codegen.visitExprInto(self, stat.to, base + 1)

	local unitStep = stat.step == nil
	if not unitStep then
		local isConst, stepVal = constLiteral(stat.step)
		if isConst and stepVal == 1 then
			unitStep = true
		end
	end
	local visible = if unitStep then base + 2 else base + 3
	if not unitStep then
		Codegen.setTop(self, base + 2)
		Codegen.visitExprInto(self, stat.step, base + 2)
	end
	Codegen.setTop(self, visible)

	local prep = Codegen.emitJump(self, if unitStep then "forprep1" else "forprep", base)
	local bodyStart = Codegen.here(self)

	Codegen.pushLoop(self, if containsClosure(stat.body, self.closureMemo) then visible else nil)
	local mark = Codegen.markScope(self)
	Codegen.bindLocal(self, stat.var, visible)
	Codegen.setTop(self, visible + 1)
	Codegen.visitBlockNoScope(self, stat.body, visible + 1)
	Codegen.closeScope(self, mark, visible)

	if containsClosure(stat.body, self.closureMemo) then
		Codegen.emit(self, { op = "closeupvals", a = visible })
	end

	local loopBack = Codegen.here(self)
	prep.target = loopBack
	local loop = Codegen.emitJump(self, if unitStep then "forloop1" else "forloop", base)
	loop.target = bodyStart

	Codegen.popLoop(self, Codegen.here(self), loopBack)
	Codegen.setTop(self, base)
end

function Codegen.visitStatForIn(self: Codegen, stat: any)
	local base = Codegen.getTop(self)
	Codegen.visitExprList(self, stat.values, base, 3)
	Codegen.setTop(self, base + 3)

	local prep = Codegen.emitJump(self, "forgprep", base)
	local bodyStart = Codegen.here(self)

	Codegen.pushLoop(self, if containsClosure(stat.body, self.closureMemo) then base + 3 else nil)
	local mark = Codegen.markScope(self)
	local vars = stat.vars
	local nvars = #vars
	for i = 1, nvars do
		Codegen.bindLocal(self, vars[i], base + 2 + i)
	end
	Codegen.setTop(self, base + 3 + nvars)
	Codegen.visitBlockNoScope(self, stat.body, base + 3 + nvars)
	Codegen.closeScope(self, mark, base + 3)

	if containsClosure(stat.body, self.closureMemo) then
		Codegen.emit(self, { op = "closeupvals", a = base + 3 })
	end

	local loopBack = Codegen.here(self)
	prep.target = loopBack
	local loopOp = if nvars == 1 then "forgloop1" elseif nvars == 2 then "forgloop2" else "forgloop"
	local loop = Codegen.emitJump(self, loopOp, base)
	loop.target = bodyStart
	if nvars > 2 then
		loop.aux = nvars
	end

	Codegen.popLoop(self, Codegen.here(self), loopBack)
	Codegen.setTop(self, base)
end

function Codegen.visitStatFunction(self: Codegen, stat: any)
	local base = Codegen.getTop(self)
	local dst = Codegen.push(self)
	Codegen.visitClosure(self, stat.func, dst)
	Codegen.emitStore(self, stat.name, dst)
	Codegen.setTop(self, Codegen.localTop(self))
end

function Codegen.visitStatLocalFunction(self: Codegen, stat: any)
	self.localFunctions[stat.name] = true
	local reg = Codegen.getTop(self)
	Codegen.bindLocal(self, stat.name, reg)
	Codegen.setTop(self, reg + 1)
	Codegen.visitClosure(self, stat.func, reg, stat.name)
	Codegen.setTop(self, reg + 1)
end

function Codegen.visitStatLocal(self: Codegen, stat: any)
	local vars = stat.vars
	local values = stat.values
	local n = #vars
	local base = Codegen.getTop(self)
	Codegen.visitExprList(self, values, base, n)
	for i = 1, n do
		Codegen.bindLocal(self, vars[i], base + (i - 1))
	end
	Codegen.setTop(self, base + n)
end

function Codegen.visitStatReturn(self: Codegen, stat: any)
	local list = stat.list
	local n = #list
	if n == 0 then
		Codegen.emit(self, { op = "return", a = 0, b = 1 })
		return
	end
	local base = Codegen.getTop(self)
	local last = list[n]
	if n == 1 and last.kind == "ExprCall" then
		Codegen.emitTailCall(self, last, base)
		Codegen.setTop(self, base)
		return
	end
	if isMultiValue(last) then
		Codegen.visitExprList(self, list, base, -1)
		Codegen.emit(self, { op = "return", a = base, b = 0 })
	else
		Codegen.visitExprList(self, list, base, n)
		Codegen.emit(self, { op = "return", a = base, b = n + 1 })
	end
	Codegen.setTop(self, base)
end

function Codegen.emitTailCall(self: Codegen, node: any, base: number)
	Codegen.setTop(self, base)
	local selfOffset = 0
	if node.self then
		local funcNode = node.func
		local objReg = Codegen.visitExprDirect(self, funcNode.expr)
		local k = Codegen.constant(self, funcNode.index)
		Codegen.setTop(self, base)
		Codegen.emit(self, { op = "self", a = base, b = objReg, aux = k })
		Codegen.setTop(self, base + 2)
		selfOffset = 1
	else
		Codegen.visitExprInto(self, node.func, base)
		Codegen.setTop(self, base + 1)
	end

	local args = node.args
	local nargs = #args
	for i = 1, nargs do
		local arg = args[i]
		local dst = Codegen.push(self)
		if i == nargs and isMultiValue(arg) then
			if arg.kind == "ExprCall" then
				Codegen.visitCall(self, arg, dst, 0)
			else
				Codegen.emit(self, { op = "newvararg", a = dst, b = 0 })
			end
			Codegen.emit(self, { op = "tailcall", a = base, b = 0 })
			return
		else
			Codegen.visitExprInto(self, arg, dst)
			Codegen.setTop(self, dst + 1)
		end
	end
	local numArgs = selfOffset + nargs
	Codegen.emit(self, { op = "tailcall", a = base, b = numArgs + 1 })
end

function Codegen.compile(root: any): Module
	local self: Codegen = {
		module = {
			mainId = 1,
			protos = {},
			constants = {},
		},
		constMap = {},
		ps = nil :: any,
		stateStack = {},
		localFunctions = {},
		writtenLocals = collectWrittenLocals(root),
		closureMemo = {},
	}

	Codegen.pushProto(self, 0, true)
	Codegen.visitBlock(self, root)
	Codegen.emit(self, { op = "return", a = 0, b = 1 })
	Codegen.popProto(self)

	return self.module
end

return Codegen
