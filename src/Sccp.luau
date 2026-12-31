--!strict
--!native

local IR = require("./IR")
local ConstantPool = require("./ConstantPool")
local TypeInfo = require("./TypeInfo")

local tostring = tostring
local table_clone = table.clone
local table_create = table.create
local table_insert = table.insert

type Module = IR.Module
type Proto = IR.Proto
type Insn = IR.Insn
type Constant = IR.Constant

local Sccp = {}

-- Lattice sentinels: nil = unvisited/bottom, NIL = known nil, TRUTHY = known non-nil & non-false, NONNIL = known non-nil, VARYING = top.
local NIL = newproxy(false)
local TRUTHY = newproxy(false)
local NONNIL = newproxy(false)
local VARYING = newproxy(false)

type Sentinel = typeof(NIL)
type LatticeValue = Constant | Sentinel
type State = { LatticeValue }

local ARITH: { [string]: (number, number) -> number } = {
	add = function(a, b) return a + b end,
	sub = function(a, b) return a - b end,
	mul = function(a, b) return a * b end,
	div = function(a, b) return a / b end,
	idiv = function(a, b) return a // b end,
	mod = function(a, b) return a % b end,
	pow = function(a, b) return a ^ b end,
	addnum = function(a, b) return a + b end,
	subnum = function(a, b) return a - b end,
	mulnum = function(a, b) return a * b end,
	divnum = function(a, b) return a / b end,
	idivnum = function(a, b) return a // b end,
	modnum = function(a, b) return a % b end,
	pownum = function(a, b) return a ^ b end,
}

local ARITH_K: { [string]: string } = {
	addk = "add", subk = "sub", mulk = "mul", divk = "div",
	idivk = "idiv", modk = "mod", powk = "pow",
	addnumk = "addnum", subnumk = "subnum", mulnumk = "mulnum",
	divnumk = "divnum", idivnumk = "idivnum", modnumk = "modnum", pownumk = "pownum",
}

local function compareOrdered(op: string, a: number | string, b: number | string): boolean
	if type(a) == "number" and type(b) == "number" then
		if op == "lt" or op == "ltnum" then return a < b end
		if op == "le" or op == "lenum" then return a <= b end
		if op == "gt" or op == "gtnum" then return a > b end
		return a >= b
	end
	local sa, sb = a :: string, b :: string
	if op == "lt" or op == "ltnum" then return sa < sb end
	if op == "le" or op == "lenum" then return sa <= sb end
	if op == "gt" or op == "gtnum" then return sa > sb end
	return sa >= sb
end

local COMPARE: { [string]: boolean } = {
	eq = true, ne = true, lt = true, le = true, gt = true, ge = true,
	eqnum = true, nenum = true, ltnum = true, lenum = true, gtnum = true, genum = true,
}

local BRANCH_COMPARE: { [string]: string } = {
	jumpifnoteq = "eq",
	jumpifnotne = "ne",
	jumpifnotlt = "lt",
	jumpifnotle = "le",
	jumpifnotgt = "gt",
	jumpifnotge = "ge",
	jumpnumifnoteq = "eqnum",
	jumpnumifnotne = "nenum",
	jumpnumifnotlt = "ltnum",
	jumpnumifnotle = "lenum",
	jumpnumifnotgt = "gtnum",
	jumpnumifnotge = "genum",
}

local BRANCH_COMPARE_K: { [string]: string } = {
	jumpifnoteqk = "eq", jumpifnotnek = "ne", jumpifnotltk = "lt",
	jumpifnotlek = "le", jumpifnotgtk = "gt", jumpifnotgek = "ge",
	jumpnumifnoteqk = "eqnum", jumpnumifnotnek = "nenum", jumpnumifnotltk = "ltnum",
	jumpnumifnotlek = "lenum", jumpnumifnotgtk = "gtnum", jumpnumifnotgek = "genum",
}

local FOLDABLE: { [string]: boolean } = {
	add = true, sub = true, mul = true, div = true, idiv = true, mod = true, pow = true,
	addnum = true, subnum = true, mulnum = true, divnum = true, idivnum = true, modnum = true, pownum = true,
	addk = true, subk = true, mulk = true, divk = true, idivk = true, modk = true, powk = true,
	addnumk = true, subnumk = true, mulnumk = true, divnumk = true, idivnumk = true, modnumk = true, pownumk = true,
	subrk = true, divrk = true,
	neg = true, ["not"] = true, len = true, concat = true,
	eq = true, ne = true, lt = true, le = true, gt = true, ge = true,
	eqnum = true, nenum = true, ltnum = true, lenum = true, gtnum = true, genum = true,
	muladdnumk = true,
}

local EVALUABLE = table_clone(FOLDABLE)
for _, op in { "loadnil", "loadbool", "loadn", "loadk" } do
	EVALUABLE[op] = true
end

local DEFINES_A: { [string]: boolean } = {
	loadnil = true, loadbool = true, loadn = true, loadk = true, move = true,
	getglobal = true, getglobalreuse = true, getimport = true, getimport3 = true, getupval = true,
	newtable = true, gettable = true, gettablek = true, gettablen = true,
	duptable = true,
	closure = true, neg = true, ["not"] = true, len = true, concat = true,
	add = true, sub = true, mul = true, div = true, idiv = true, mod = true, pow = true,
	addnum = true, subnum = true, mulnum = true, divnum = true, idivnum = true, modnum = true, pownum = true,
	addk = true, subk = true, mulk = true, divk = true, idivk = true, modk = true, powk = true,
	addnumk = true, subnumk = true, mulnumk = true, divnumk = true, idivnumk = true, modnumk = true, pownumk = true,
	subrk = true, divrk = true,
	eq = true, ne = true, lt = true, le = true, gt = true, ge = true,
	eqnum = true, nenum = true, ltnum = true, lenum = true, gtnum = true, genum = true,
	muladdnumk = true,
}

local TERMINATOR: { [string]: boolean } = {
	["return"] = true,
	tailcall = true,
	tailself = true,
}

local LOOP_BRANCH: { [string]: boolean } = {
	forloop = true,
	forloop1 = true,
	forgloop = true,
	forgloop1 = true,
	forgloop2 = true,
}

local ALWAYS_JUMP: { [string]: boolean } = {
	jump = true,
	forprep = true,
	forprep1 = true,
	forgprep = true,
}

local MAY_CALL: { [string]: boolean } = {
	getglobal = true, getglobalreuse = true, getimport = true, getimport3 = true, setglobal = true,
	gettable = true, gettablek = true, gettablen = true,
	settable = true, settablek = true, settablen = true, self = true,
	call = true, callinternal = true, callself = true, tailcall = true, tailself = true,
	callnative0 = true, callnative1 = true, callnative2 = true, callnative3 = true,
	neg = true, len = true, concat = true,
	add = true, sub = true, mul = true, div = true, idiv = true, mod = true, pow = true,
	addk = true, subk = true, mulk = true, divk = true, idivk = true, modk = true, powk = true,
	subrk = true, divrk = true,
	eq = true, ne = true, lt = true, le = true, gt = true, ge = true,
	jumpifnoteq = true, jumpifnotne = true, jumpifnotlt = true,
	jumpifnotle = true, jumpifnotgt = true, jumpifnotge = true,
	jumpifnoteqk = true, jumpifnotnek = true, jumpifnotltk = true,
	jumpifnotlek = true, jumpifnotgtk = true, jumpifnotgek = true,
	forgprep = true, forgloop = true, forgloop1 = true, forgloop2 = true,
}

local function encode(value: Constant): LatticeValue
	return if value == nil then NIL else value
end

local function decode(value: LatticeValue): Constant
	return if value == NIL then nil else value :: Constant
end

local function known(value: LatticeValue): boolean
	return value ~= VARYING and value ~= TRUTHY and value ~= NONNIL
end

local function isNonNilVal(value: LatticeValue): boolean
	return value ~= VARYING and value ~= NIL
end

local function isTruthyVal(value: LatticeValue): boolean
	return value ~= VARYING and value ~= NONNIL and value ~= NIL and value ~= false
end

local function typeToLattice(t: TypeInfo.Type?): LatticeValue
	if t == nil then return VARYING end
	if t.kind == "singleton" then return encode(t.value) end
	if TypeInfo.isAlwaysTruthy(t) then return TRUTHY end
	if TypeInfo.isNonNil(t) then return NONNIL end
	return VARYING
end

local function truthy(value: LatticeValue): boolean
	return value ~= NIL and value ~= false
end

local function copyState(state: State, maxstack: number): State
	return table_clone(state)
end

local function mergeState(current: State?, incoming: State, maxstack: number, adopt: boolean): (State, boolean)
	if current == nil then
		return if adopt then incoming else copyState(incoming, maxstack), true
	end
	local changed = false
	for register = 1, maxstack do
		local old = current[register]
		if old ~= VARYING then
			local new = incoming[register]
			-- Treat -0.0 and 0.0 as distinct lattice values.
			if old ~= new or (type(old) == "number" and old == 0 and 1 / old ~= 1 / (new :: number)) then
				local merged: LatticeValue = VARYING
				if isTruthyVal(old) and isTruthyVal(new) then
					merged = TRUTHY
				elseif isNonNilVal(old) and isNonNilVal(new) then
					merged = NONNIL
				end
				if merged ~= old then
					current[register] = merged
					changed = true
				end
			end
		end
	end
	return current, changed
end

local function get(state: State, register: number?): LatticeValue
	if register == nil then
		return VARYING
	end
	local value = state[register + 1]
	return if value == nil then NIL else value
end

local function set(state: State, register: number, value: LatticeValue)
	state[register + 1] = value
end

local function orderedPair(a: Constant, b: Constant): boolean
	local ta = type(a)
	return (ta == "number" and type(b) == "number") or (ta == "string" and type(b) == "string")
end

local function evaluateComparison(op: string, left: LatticeValue, right: LatticeValue): (boolean, boolean?)
	if (op == "eq" or op == "ne") and ((left == NIL and isNonNilVal(right)) or (right == NIL and isNonNilVal(left))) then
		return true, op == "ne"
	end
	if not known(left) or not known(right) then
		return false, nil
	end
	local a = decode(left)
	local b = decode(right)
	if op == "eq" or op == "eqnum" then
		return true, a == b
	elseif op == "ne" or op == "nenum" then
		return true, a ~= b
	end
	if not orderedPair(a, b) then
		return false, nil
	end
	return true, compareOrdered(op, a :: number | string, b :: number | string)
end

local ALWAYS_TRUTHY_OPS: { [string]: boolean } = {
	newtable = true, duptable = true, closure = true,
	addnum = true, subnum = true, mulnum = true, divnum = true, idivnum = true, modnum = true, pownum = true,
	addnumk = true, subnumk = true, mulnumk = true, divnumk = true, idivnumk = true, modnumk = true, pownumk = true,
	muladdnumk = true,
}

local function evaluate(module: Module, insn: Insn, state: State): (boolean, LatticeValue)
	local op = insn.op
	if op == "loadnil" then
		return true, NIL
	elseif op == "loadbool" then
		return true, insn.b ~= 0
	elseif op == "loadn" then
		return true, insn.c
	elseif op == "loadk" then
		return true, encode(module.constants[insn.aux :: number])
	end

	local arithmetic = ARITH[op]
	if arithmetic ~= nil then
		local left = get(state, insn.b)
		local right = get(state, insn.c)
		if known(left) and known(right) and type(left) == "number" and type(right) == "number" then
			return true, arithmetic(left, right)
		end
		return false, nil
	end

	local base = ARITH_K[op]
	if base ~= nil then
		local left = get(state, insn.b)
		local right = module.constants[insn.c :: number]
		if known(left) and type(left) == "number" and type(right) == "number" then
			return true, (ARITH[base])(left, right)
		end
		return false, nil
	end

	if op == "subrk" or op == "divrk" then
		local left = module.constants[insn.b :: number]
		local right = get(state, insn.c)
		if type(left) == "number" and known(right) and type(right) == "number" then
			return true, if op == "subrk" then left - right else left / right
		end
		return false, nil
	end

	if op == "muladdnumk" then
		local accumulator = get(state, insn.a)
		local multiplicand = get(state, insn.b)
		local factor = module.constants[insn.c :: number]
		if known(accumulator) and known(multiplicand) and type(accumulator) == "number"
			and type(multiplicand) == "number" and type(factor) == "number" then
			return true, accumulator + multiplicand * factor
		end
		return false, nil
	end

	if op == "not" then
		local value = get(state, insn.b)
		if known(value) then return true, not truthy(value) end
		if value == TRUTHY then return true, false end
		return false, nil
	elseif op == "neg" then
		local value = get(state, insn.b)
		if known(value) and type(value) == "number" then return true, -value end
		return false, nil
	elseif op == "len" then
		local value = get(state, insn.b)
		if known(value) and type(value) == "string" then return true, #value end
		return false, nil
	elseif COMPARE[op] ~= nil then
		local ok, value = evaluateComparison(op, get(state, insn.b), get(state, insn.c))
		return ok, value
	elseif op == "concat" then
		local first = insn.b :: number
		local last = insn.c :: number
		local value = get(state, first)
		if not known(value) or (type(value) ~= "string" and type(value) ~= "number") then
			return false, nil
		end
		local result = tostring(decode(value))
		for register = first + 1, last do
			value = get(state, register)
			if not known(value) or (type(value) ~= "string" and type(value) ~= "number") then
				return false, nil
			end
			result ..= tostring(decode(value))
		end
		return true, result
	end
	return false, nil
end

local function setVaryingRange(state: State, first: number, last: number)
	for register = first, last do
		set(state, register, VARYING)
	end
end

local function transfer(module: Module, proto: Proto, insn: Insn, state: State, captured: { [number]: boolean }, hasCaptured: boolean, trustTypes: boolean): (boolean, LatticeValue)
	local op = insn.op
	if op == "move" then
		local value = state[(insn.b :: number) + 1]
		state[(insn.a :: number) + 1] = if value == nil then NIL else value
		return false, nil
	end
	local ok, value
	if EVALUABLE[op] then
		ok, value = evaluate(module, insn, state)
	end
	if ok then
		set(state, insn.a :: number, value)
		return true, value
	end

	if op == "self" then
		setVaryingRange(state, insn.a :: number, (insn.a :: number) + 1)
	elseif op == "call" or op == "callinternal" or op == "callself" or op == "callnative0" or op == "callnative1"
		or op == "callnative2" or op == "callnative3" then
		local a = insn.a :: number
		local c = insn.c :: number
		if c == 0 then
			setVaryingRange(state, a, proto.maxstack - 1)
		elseif c > 1 then
			setVaryingRange(state, a, a + c - 2)
		end
		if trustTypes and c == 2 and insn.typeHint ~= nil then
			set(state, a, typeToLattice(insn.typeHint))
		end
	elseif op == "newvararg" then
		local a = insn.a :: number
		local b = insn.b :: number
		setVaryingRange(state, a, if b == 0 then proto.maxstack - 1 else a + b - 2)
	elseif op == "forprep" then
		local a = insn.a :: number
		set(state, a, TRUTHY)
		set(state, a + 1, TRUTHY)
		set(state, a + 2, TRUTHY)
	elseif op == "forloop" then
		set(state, insn.a :: number, TRUTHY)
		set(state, (insn.a :: number) + 3, TRUTHY)
	elseif op == "forprep1" then
		local a = insn.a :: number
		set(state, a, TRUTHY)
		set(state, a + 1, TRUTHY)
	elseif op == "forloop1" then
		set(state, insn.a :: number, TRUTHY)
		set(state, (insn.a :: number) + 2, TRUTHY)
	elseif op == "forgprep" then
		setVaryingRange(state, insn.a :: number, (insn.a :: number) + 2)
	elseif op == "forgloop1" then
		local a = insn.a :: number
		set(state, a + 2, VARYING)
		local hints = insn.loopTypeHints
		set(state, a + 3, if trustTypes and hints ~= nil then typeToLattice(hints[1]) else VARYING)
	elseif op == "forgloop2" then
		local a = insn.a :: number
		set(state, a + 2, VARYING)
		local hints = insn.loopTypeHints
		set(state, a + 3, if trustTypes and hints ~= nil then typeToLattice(hints[1]) else VARYING)
		set(state, a + 4, if trustTypes and hints ~= nil then typeToLattice(hints[2]) else VARYING)
	elseif op == "forgloop" then
		local a = insn.a :: number
		local n = insn.aux :: number
		set(state, a + 2, VARYING)
		local hints = insn.loopTypeHints
		for i = 1, n do
			set(state, a + 2 + i, if trustTypes and hints ~= nil then typeToLattice(hints[i]) else VARYING)
		end
	elseif DEFINES_A[op] then
		local v: LatticeValue = if ALWAYS_TRUTHY_OPS[op] then TRUTHY else VARYING
		if trustTypes and insn.typeHint ~= nil then
			local tv = typeToLattice(insn.typeHint)
			if tv ~= VARYING then v = tv end
		end
		set(state, insn.a :: number, v)
	end

	if hasCaptured and MAY_CALL[op] then
		for register in captured do
			set(state, register, VARYING)
		end
	end
	return false, nil
end

local function branchDecision(module: Module, insn: Insn, state: State): boolean?
	local op = insn.op
	if op == "jumpif" or op == "jumpifnot" then
		local value = get(state, insn.a)
		if known(value) then
			local take = truthy(value)
			return if op == "jumpif" then take else not take
		elseif value == TRUTHY then
			return op == "jumpif"
		end
	else
		local comparison = BRANCH_COMPARE[op]
		if comparison ~= nil then
			local ok, result = evaluateComparison(comparison, get(state, insn.b), get(state, insn.c))
			if ok then
				return not result
			end
		else
			comparison = BRANCH_COMPARE_K[op]
			if comparison ~= nil then
				local right = encode(module.constants[insn.c :: number])
				local ok, result = evaluateComparison(comparison, get(state, insn.b), right)
				if ok then
					return not result
				end
			end
		end
	end
	return nil
end

local function successors(insn: Insn, pc: number, count: number, decision: boolean?): { number }
	local op = insn.op
	if TERMINATOR[op] then
		return {}
	elseif ALWAYS_JUMP[op] then
		return if insn.target ~= nil then { insn.target } else {}
	elseif op == "jumpif" or op == "jumpifnot" or BRANCH_COMPARE[op] ~= nil or BRANCH_COMPARE_K[op] ~= nil then
		if decision == true then
			return if insn.target ~= nil then { insn.target } else {}
		elseif decision == false then
			return if pc < count then { pc + 1 } else {}
		else
			local result = {}
			if pc < count then table_insert(result, pc + 1) end
			if insn.target ~= nil then table_insert(result, insn.target) end
			return result
		end
	elseif LOOP_BRANCH[op] then
		local result = {}
		if pc < count then table_insert(result, pc + 1) end
		if insn.target ~= nil then table_insert(result, insn.target) end
		return result
	elseif pc < count then
		return { pc + 1 }
	else
		return {}
	end
end

local function rewriteLoad(pool: ConstantPool.Pool, insn: Insn, encoded: LatticeValue)
	local value = decode(encoded)
	insn.b = nil
	insn.c = nil
	insn.aux = nil
	insn.target = nil
	if value == nil then
		insn.op = "loadnil"
	elseif type(value) == "boolean" then
		insn.op = "loadbool"
		insn.b = if value then 1 else 0
	elseif type(value) == "number" and value % 1 == 0 and value >= -32768 and value <= 32767
		and (value ~= 0 or 1 / value > 0) then
		insn.op = "loadn"
		insn.c = value
	else
		insn.op = "loadk"
		insn.aux = ConstantPool.intern(pool, value)
	end
end

local function rewriteNop(insn: Insn)
	insn.op = "nop"
	insn.a = nil
	insn.b = nil
	insn.c = nil
	insn.aux = nil
	insn.target = nil
end

local NEEDS_ANALYSIS: { [string]: number } = { jumpif = 1, jumpifnot = 1 }
for _, opset in { FOLDABLE, ALWAYS_JUMP, LOOP_BRANCH, BRANCH_COMPARE, BRANCH_COMPARE_K } do
	for op in opset do NEEDS_ANALYSIS[op] = 1 end
end
for op in TERMINATOR do NEEDS_ANALYSIS[op] = 2 end

function Sccp.optimize(module: Module, proto: Proto, sharedPool: ConstantPool.Pool?, trustTypesOpt: boolean?)
	local code = proto.code
	local count = #code
	if count == 0 then
		return
	end
	local trustTypes = trustTypesOpt == true or proto.isChecked == true
	local needed = false
	local terminal: number? = nil
	for pc, insn in code do
		local reason = NEEDS_ANALYSIS[insn.op]
		if reason == 1 then needed = true; break end
		if reason == 2 then terminal = pc; break end
	end
	if not needed then
		if terminal then
			for pc = terminal + 1, count do rewriteNop(code[pc]) end
		end
		return
	end
	local pool = sharedPool or ConstantPool.new(module.constants)
	local maxstack = proto.maxstack
	local entry: State = table_create(maxstack, NIL :: LatticeValue)
	for register = 1, maxstack do
		if register <= proto.numparams then
			entry[register] = if trustTypes and proto.paramTypes ~= nil then typeToLattice(proto.paramTypes[register]) else VARYING
		else
			entry[register] = NIL
		end
	end

	local leaders: { [number]: boolean } = { [1] = true }
	local candidates: { boolean } = table_create(count, false :: boolean)
	local rewrites: { LatticeValue } = {}
	for pc, insn in code do
		candidates[pc] = FOLDABLE[insn.op] == true and insn.target == nil
		if insn.target ~= nil then leaders[insn.target] = true end
		local op = insn.op
		if insn.target ~= nil or TERMINATOR[op] or ALWAYS_JUMP[op] or LOOP_BRANCH[op]
			or op == "jumpif" or op == "jumpifnot" or BRANCH_COMPARE[op] or BRANCH_COMPARE_K[op] then
			if pc < count then leaders[pc + 1] = true end
		end
	end
	local starts: { number }, finishes: { number } = {}, {}
	local blockOf: { number } = table_create(count, 0)
	local blockCount = 0
	for pc = 1, count do
		if leaders[pc] then
			if blockCount > 0 then finishes[blockCount] = pc - 1 end
			blockCount += 1
			starts[blockCount] = pc
		end
		blockOf[pc] = blockCount
	end
	finishes[blockCount] = count
	local incoming: { State? } = {}
	local captured: { [number]: boolean } = {}
	local hasCaptured = false
	for _, insn in code do
		if insn.op == "closure" then
			local child = module.protos[(insn.c :: number) + 1]
			if child ~= nil then
				for _, descriptor in child.upvals do
					if descriptor.kind == "local" then
						captured[descriptor.index] = true
						hasCaptured = true
					end
				end
			end
		end
	end
	incoming[1] = entry
	local queued: { boolean } = table_create(blockCount, false :: boolean)
	queued[1] = true
	local pending = 1
	local lowest = 1
	while pending > 0 do
		local passStart = lowest
		lowest = blockCount + 1
		for block = passStart, blockCount do
			if queued[block] then
				queued[block] = false
				pending -= 1
				local output = copyState(incoming[block] :: State, maxstack)
				local last = finishes[block]
				for pc = starts[block], last - 1 do
					local ok, value = transfer(module, proto, code[pc], output, captured, hasCaptured, trustTypes)
					if candidates[pc] then rewrites[pc] = if ok then value else nil end
				end
				local decision = branchDecision(module, code[last], output)
				local targets = successors(code[last], last, count, decision)
				local ok, value = transfer(module, proto, code[last], output, captured, hasCaptured, trustTypes)
				rewrites[last] = if candidates[last] then (if ok then value else nil) else decision
				for edge, target in targets do
					local destination = blockOf[target]
					local merged, changed = mergeState(incoming[destination], output, maxstack, edge == 1)
					incoming[destination] = merged
					if changed and not queued[destination] then
						queued[destination] = true
						pending += 1
						if destination <= block and destination < lowest then lowest = destination end
					end
				end
			end
		end
	end

	for block = 1, blockCount do
		local entryState = incoming[block]
		if entryState == nil then
			for pc = starts[block], finishes[block] do rewriteNop(code[pc]) end
		else
			for pc = starts[block], finishes[block] do
				local insn = code[pc]
				local replacement = rewrites[pc]
				if replacement ~= nil then
					if candidates[pc] then
						rewriteLoad(pool, insn, replacement)
					elseif replacement then
						insn.op = "jump"
						insn.a = nil
						insn.b = nil
						insn.c = nil
						insn.aux = nil
					else
						rewriteNop(insn)
					end
				end
			end
		end
	end
end

return Sccp
