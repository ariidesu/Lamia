--!strict
--!native

local IR = require("./IR")
local Sccp = require("./Sccp")
local DeadStore = require("./DeadStore")
local NumericSpecialize = require("./NumericSpecialize")
local ConstantPool = require("./ConstantPool")
local FuseISA = require("./FuseISA")
local SsaOpt = require("./SsaOpt")
local PreEval = require("./PreEval")

local math_min = math.min
local table_insert = table.insert

type Module = IR.Module
type Proto = IR.Proto
type Insn = IR.Insn

export type Options = {
	globalChains: boolean?,
	upvalChains: boolean?,
	constFold: boolean?,
	sccp: boolean?,
	deadStore: boolean?,
	peephole: boolean?,
	loopUnroll: boolean?,
	deadCode: boolean?,
	jumpThread: boolean?,
	inlining: boolean?,
	internalCalls: boolean?,
	nativeCalls: boolean?,
	copyProp: boolean?,
	comparisonJumps: boolean?,
	numericSpecialize: boolean?,
	fuseISA: boolean?,
	ssaOpt: boolean?,
	trustTypes: boolean?,
	preEval: boolean?,
	preEvalMaxSteps: number?,
	preEvalMaxEntries: number?,
}

local Optimizer = {}

-- Instructions that may reenter via metamethods or branch, breaking straight-line tracking.
local BLOCK_BREAKERS: { [string]: boolean } = {
	jump = true,
	jumpif = true,
	jumpifnot = true,
	jumpifnoteq = true,
	jumpifnotne = true,
	jumpifnotlt = true,
	jumpifnotle = true,
	jumpifnotgt = true,
	jumpifnotge = true,
	jumpnumifnoteq = true, jumpnumifnotne = true, jumpnumifnotlt = true,
	jumpnumifnotle = true, jumpnumifnotgt = true, jumpnumifnotge = true,
	jumpifnoteqk = true, jumpifnotnek = true, jumpifnotltk = true,
	jumpifnotlek = true, jumpifnotgtk = true, jumpifnotgek = true,
	jumpnumifnoteqk = true, jumpnumifnotnek = true, jumpnumifnotltk = true,
	jumpnumifnotlek = true, jumpnumifnotgtk = true, jumpnumifnotgek = true,

	call = true,
	callinternal = true,
	callself = true,
	callnative0 = true,
	callnative1 = true,
	callnative2 = true,
	callnative3 = true,
	getglobal = true,
	getglobalreuse = true,
	tailcall = true,
	tailself = true,
	forprep = true,
	forloop = true,
	forprep1 = true,
	forloop1 = true,
	forgprep = true,
	forgloop = true,
	forgloop1 = true,
	forgloop2 = true,
	setglobal = true,
	settable = true,
	settablek = true,
	settablen = true,
	setlist = true,
	gettable = true,
	gettablek = true,
	gettablen = true,
	getimport = true,
	getimport3 = true,
	self = true,
	setupval = true,
	closeupvals = true,
	neg = true,
	len = true,
	concat = true,
	add = true, sub = true, mul = true, div = true, idiv = true, mod = true, pow = true,
	addk = true, subk = true, mulk = true, divk = true, idivk = true, modk = true, powk = true,
	subrk = true, divrk = true,
	eq = true, ne = true, lt = true, le = true, gt = true, ge = true,
}

local NON_DEFINING: { [string]: boolean } = {
	setglobal = true,
	setupval = true,
	settable = true,
	settablek = true,
	settablen = true,
	setlist = true,
	jump = true,
	jumpif = true,
	jumpifnot = true,
	jumpifnoteq = true,
	jumpifnotne = true,
	jumpifnotlt = true,
	jumpifnotle = true,
	jumpifnotgt = true,
	jumpifnotge = true,
	jumpnumifnoteq = true, jumpnumifnotne = true, jumpnumifnotlt = true,
	jumpnumifnotle = true, jumpnumifnotgt = true, jumpnumifnotge = true,
	jumpifnoteqk = true, jumpifnotnek = true, jumpifnotltk = true,
	jumpifnotlek = true, jumpifnotgtk = true, jumpifnotgek = true,
	jumpnumifnoteqk = true, jumpnumifnotnek = true, jumpnumifnotltk = true,
	jumpnumifnotlek = true, jumpnumifnotgtk = true, jumpnumifnotgek = true,
	["return"] = true,
	tailcall = true,
	tailself = true,
	closeupvals = true,
	nop = true,
	forloop = true,
	forprep = true,
	forloop1 = true,
	forprep1 = true,
	forgprep = true,
}

local function passGlobalChains(proto: Proto)
	local code = proto.code
	local isTarget: { [number]: boolean } = {}
	for _, insn in code do
		if insn.target then
			isTarget[insn.target] = true
		end
	end

	local cache: { [number]: number } = {}

	local function flush()
		cache = {}
	end

	for i, insn in code do
		if isTarget[i] then
			flush()
		end
		local op = insn.op
		if op == "getglobal" then
			local key = insn.aux :: number
			local cachedReg = cache[key]
			local toClear
			for k, reg in cache do
				if reg == insn.a and k ~= key then
					toClear = toClear or {}
					table_insert(toClear, k)
				end
			end
			if toClear then
				for _, k in toClear do
					cache[k] = nil
				end
			end
			if cachedReg ~= nil and cachedReg ~= insn.a then
				insn.op = "getglobalreuse"
				insn.b = cachedReg
				cache[key] = insn.a
			else
				cache[key] = insn.a
			end
		else
			if not NON_DEFINING[op] then
				local defReg = insn.a
				local toClear
				for k, reg in cache do
					if reg == defReg then
						toClear = toClear or {}
						table_insert(toClear, k)
					end
				end
				if toClear then
					for _, k in toClear do
						cache[k] = nil
					end
				end
			end
			if BLOCK_BREAKERS[op] or insn.target ~= nil then
				flush()
			end
		end
	end
end

local function passUpvalChains(proto: Proto)
	local code = proto.code
	local isTarget: { [number]: boolean } = {}
	for _, insn in code do
		if insn.target then
			isTarget[insn.target] = true
		end
	end
	local cache: { [number]: number } = {}
	local function flush()
		cache = {}
	end
	for i, insn in code do
		if isTarget[i] then
			flush()
		end
		local op = insn.op
		if op == "getupval" then
			local idx = insn.b :: number
			local cachedReg = cache[idx]
			local toClear
			for k, reg in cache do
				if reg == insn.a and k ~= idx then
					toClear = toClear or {}
					table_insert(toClear, k)
				end
			end
			if toClear then
				for _, k in toClear do
					cache[k] = nil
				end
			end
			if cachedReg ~= nil and cachedReg ~= insn.a then
				insn.op = "move"
				insn.b = cachedReg
				cache[idx] = insn.a
			else
				cache[idx] = insn.a
			end
		elseif op == "setupval" or BLOCK_BREAKERS[op] or insn.target ~= nil then
			flush()
		elseif not NON_DEFINING[op] then
			local defReg = insn.a
			local toClear
			for k, reg in cache do
				if reg == defReg then
					toClear = toClear or {}
					table_insert(toClear, k)
				end
			end
			if toClear then
				for _, k in toClear do
					cache[k] = nil
				end
			end
		end
	end
end

local function passPeephole(proto: Proto)
	for _, insn in proto.code do
		if insn.op == "move" and insn.a == insn.b then
			insn.op = "nop"
		end
	end
end

local function linkTargets(code: { Insn })
	for _, insn in code do
		if insn.target then
			insn._tref = code[insn.target]
		end
	end
end

local function relinkTargets(code: { Insn })
	local indexOf: { [Insn]: number } = {}
	for i, insn in code do
		indexOf[insn] = i
	end
	for _, insn in code do
		local ref = insn._tref
		if ref ~= nil then
			insn.target = indexOf[ref]
			insn._tref = nil
		end
	end
end

local ARITH_FOLD: { [string]: (number, number) -> number } = {
	add = function(a, b) return a + b end,
	sub = function(a, b) return a - b end,
	mul = function(a, b) return a * b end,
	div = function(a, b) return a / b end,
	idiv = function(a, b) return a // b end,
	mod = function(a, b) return a % b end,
	pow = function(a, b) return a ^ b end,
}
local ARITHK_BASE: { [string]: string } = {
	addk = "add", subk = "sub", mulk = "mul", divk = "div",
	idivk = "idiv", modk = "mod", powk = "pow",
}

local function loadValue(module: Module, insn: Insn): (boolean, IR.Constant)
	if insn.op == "loadn" then
		return true, insn.c :: number
	elseif insn.op == "loadk" then
		local k = insn.aux
		if k ~= nil then
			return true, module.constants[k]
		end
	end
	return false, nil
end

local function setLoad(pool: ConstantPool.Pool, insn: Insn, value: IR.Constant)
	insn.b = nil
	insn.c = nil
	insn.aux = nil
	if type(value) == "number" and value % 1 == 0 and value >= -32768 and value <= 32767
		and (value ~= 0 or 1 / value > 0) then
		insn.op = "loadn"
		insn.c = value
	else
		insn.op = "loadk"
		insn.aux = ConstantPool.intern(pool, value)
	end
end

local function foldable(value: IR.Constant): boolean
	local t = type(value)
	return t == "number" or t == "string"
end

local function passConstFold(module: Module, proto: Proto, pool: ConstantPool.Pool)
	local code = proto.code
	local isTarget: { [number]: boolean } = {}
	for _, insn in code do
		if insn.target then
			isTarget[insn.target] = true
		end
	end

	local function prevReal(from: number): number?
		local j = from
		while j >= 1 do
			if isTarget[j] then
				return nil
			end
			if code[j].op ~= "nop" then
				return j
			end
			j -= 1
		end
		return nil
	end

	local function sweep(): boolean
		local changed = false
		for i = 1, #code do
			local insn = code[i]
			local op = insn.op
			if isTarget[i] then
				continue
			end

			local fn = ARITH_FOLD[op]
			if fn then
				local i2 = prevReal(i - 1)
				local i1 = if i2 then prevReal(i2 - 1) else nil
				if i1 and i2 then
					local l1 = code[i1]
					local l2 = code[i2]
					if insn.b ~= insn.c and l1.a == insn.b and l2.a == insn.c then
						local ok1, x = loadValue(module, l1)
						local ok2, y = loadValue(module, l2)
						if ok1 and ok2 and type(x) == "number" and type(y) == "number" then
							local r = fn(x, y)
							if foldable(r) then
								if l1.a == insn.a then l1.op = "nop"; l1.b = nil; l1.c = nil; l1.aux = nil end
								if l2.a == insn.a then l2.op = "nop"; l2.b = nil; l2.c = nil; l2.aux = nil end
								setLoad(pool, insn, r)
								changed = true
							end
						end
					end
				end
			end

			local kbase = ARITHK_BASE[op]
			if kbase then
				local i1 = prevReal(i - 1)
				if i1 then
					local l1 = code[i1]
					if l1.a == insn.b then
						local ok1, x = loadValue(module, l1)
						local y = module.constants[insn.c :: number]
						if ok1 and type(x) == "number" and type(y) == "number" then
							local r = (ARITH_FOLD[kbase])(x, y)
							if foldable(r) then
								if l1.a == insn.a then l1.op = "nop"; l1.b = nil; l1.c = nil; l1.aux = nil end
								setLoad(pool, insn, r)
								changed = true
							end
						end
					end
				end
			end

			if op == "neg" or op == "len" then
				local i1 = prevReal(i - 1)
				if i1 then
					local l1 = code[i1]
					if l1.a == insn.b then
						local ok1, x = loadValue(module, l1)
						if ok1 then
							local r: IR.Constant = nil
							if op == "neg" and type(x) == "number" then
								r = -x
							elseif op == "len" and type(x) == "string" then
								r = #x
							end
							if r ~= nil and foldable(r) then
								if l1.a == insn.a then l1.op = "nop"; l1.b = nil; l1.c = nil; l1.aux = nil end
								setLoad(pool, insn, r)
								changed = true
							end
						end
					end
				end
			end
		end
		return changed
	end

	for _ = 1, 8 do
		if not sweep() then
			break
		end
	end
end

local function passDeadCode(proto: Proto)
	local code = proto.code
	if #code == 0 then
		return
	end
	local isTarget: { [Insn]: boolean } = {}
	for _, insn in code do
		local ref = insn._tref
		if ref ~= nil then
			isTarget[ref] = true
		end
	end
	local out: { Insn } = {}
	local dropping = false
	for _, insn in code do
		if isTarget[insn] then
			dropping = false
		end
		if not dropping then
			table_insert(out, insn)
			local op = insn.op
			if op == "return" or op == "tailcall" or op == "tailself" or op == "jump" then
				dropping = true
			end
		end
	end
	proto.code = out
end

local MAX_UNROLL = 32

local function passLoopUnrollOnce(proto: Proto): boolean
	local code = proto.code
	local changed = false
	local i = 1
	while i <= #code do
		local prep = code[i]
		local unitStep = prep.op == "forprep1"
		local setupCount = if unitStep then 2 else 3
		if (unitStep or prep.op == "forprep") and i > setupCount then
			local l1 = code[i - setupCount]
			local l2 = code[i - setupCount + 1]
			local l3 = if unitStep then nil else code[i - 1]
			local base = prep.a :: number
			local Lref = prep._tref
			local L: number? = nil
			for j = i + 1, #code do
				if code[j] == Lref then
					L = j
					break
				end
			end
			if
				L ~= nil
				and Lref ~= nil
				and ((unitStep and Lref.op == "forloop1") or (not unitStep and Lref.op == "forloop"))
				and l1.op == "loadn" and l1.a == base
				and l2.op == "loadn" and l2.a == base + 1
				and (unitStep or ((l3 :: Insn).op == "loadn" and (l3 :: Insn).a == base + 2))
			then
				local A = l1.c :: number
				local B = l2.c :: number
				local S = if unitStep then 1 else (l3 :: Insn).c :: number
				local visible = base + if unitStep then 2 else 3
				local bodyLo, bodyHi = i + 1, L - 1
				local values: { number } = {}
				local okCount = S ~= 0
				if okCount then
					local v = A
					if S > 0 then
						while v <= B do
							table_insert(values, v)
							v += S
							if #values > MAX_UNROLL then
								okCount = false
								break
							end
						end
					else
						while v >= B do
							table_insert(values, v)
							v += S
							if #values > MAX_UNROLL then
								okCount = false
								break
							end
						end
					end
				end
				local bodySafe = true
				for j = bodyLo, bodyHi do
					local op = code[j].op
					if op == "closure" or op == "closeupvals" then
						bodySafe = false
						break
					end
					local ref = code[j]._tref
					if ref ~= nil then
						local inBody = ref == Lref
						if not inBody then
							for k = bodyLo, bodyHi do
								if code[k] == ref then
									inBody = true
									break
								end
							end
						end
						if not inBody then
							bodySafe = false
							break
						end
					end
				end
				if okCount and bodySafe and #values <= MAX_UNROLL then
					local replacement: { Insn } = {}
					for _, v in values do
						local setvar: Insn = { op = "loadn", a = visible, c = v, line = prep.line }
						table_insert(replacement, setvar)
						local copyEnd: Insn = { op = "nop", line = prep.line }
						local cloneMap: { [Insn]: Insn } = {}
						local clones: { Insn } = {}
						for j = bodyLo, bodyHi do
							local src = code[j]
							local c: Insn = {
								op = src.op, a = src.a, b = src.b, c = src.c,
								aux = src.aux, note = src.note, line = src.line,
							}
							cloneMap[src] = c
							table_insert(clones, c)
						end
						for idx = bodyLo, bodyHi do
							local src = code[idx]
							local ref = src._tref
							if ref == Lref then
								cloneMap[src]._tref = copyEnd
							elseif ref ~= nil and cloneMap[ref] then
								cloneMap[src]._tref = cloneMap[ref]
							end
						end
						for _, c in clones do
							table_insert(replacement, c)
						end
						table_insert(replacement, copyEnd)
					end
					local newcode: { Insn } = {}
					for j = 1, i - setupCount - 1 do
						table_insert(newcode, code[j])
					end
					local setupSafe = true
					local setup: { Insn } = { l1, l2 }
					if l3 ~= nil then table_insert(setup, l3) end
					table_insert(setup, prep)
					for _, insn in code do
						local ref = insn._tref
						for _, s in setup do
							if ref == s then setupSafe = false end
						end
					end
					if setupSafe then
						for _, c in replacement do
							table_insert(newcode, c)
						end
						for j = L + 1, #code do
							table_insert(newcode, code[j])
						end
						proto.code = newcode
						code = newcode
						changed = true
						i = (i - setupCount - 1) + #replacement
					end
				end
			end
		end
		i += 1
	end
	return changed
end

local function passLoopUnroll(proto: Proto)
	for _ = 1, 8 do
		if not passLoopUnrollOnce(proto) then
			break
		end
	end
end

local INLINE_MAX_INSNS = 40

local function isInlinable(proto: Proto): boolean
	if proto.numupvals ~= 0 or proto.isvararg then
		return false
	end
	if #proto.code > INLINE_MAX_INSNS then
		return false
	end
	for k, insn in proto.code do
		local op = insn.op
		if op == "closure" or op == "closeupvals" or op == "tailcall" or op == "newvararg" then
			return false
		end
		if op == "return" and insn.b == 0 then
			return false
		end
		if op == "forprep" or op == "forloop" or op == "forprep1" or op == "forloop1"
			or op == "forgprep" or op == "forgloop" or op == "forgloop1" or op == "forgloop2" then
			return false
		end
		local t = insn.target
		if t == nil then
			local ref = insn._tref
			if ref ~= nil then
				for kk, s in proto.code do
					if s == ref then
						t = kk
						break
					end
				end
			end
		end
		if t ~= nil and t <= k then
			return false
		end
	end
	return true
end

local REG_B: { [string]: boolean } = {
	move = true, getglobalreuse = true, gettable = true, settable = true,
	gettablek = true, settablek = true, gettablen = true, settablen = true,
	self = true, neg = true, ["not"] = true, len = true, concat = true,
	add = true, sub = true, mul = true, div = true, idiv = true, mod = true, pow = true,
	addnum = true, subnum = true, mulnum = true, divnum = true, idivnum = true, modnum = true, pownum = true,
	addk = true, subk = true, mulk = true, divk = true, idivk = true, modk = true, powk = true,
	addnumk = true, subnumk = true, mulnumk = true, divnumk = true, idivnumk = true, modnumk = true, pownumk = true,
	muladdnumk = true,
	eq = true, ne = true, lt = true, le = true, gt = true, ge = true,
	eqnum = true, nenum = true, ltnum = true, lenum = true, gtnum = true, genum = true, setlist = true,
	jumpifnoteq = true, jumpifnotne = true, jumpifnotlt = true,
	jumpifnotle = true, jumpifnotgt = true, jumpifnotge = true,
	jumpnumifnoteq = true, jumpnumifnotne = true, jumpnumifnotlt = true,
	jumpnumifnotle = true, jumpnumifnotgt = true, jumpnumifnotge = true,
	jumpifnoteqk = true, jumpifnotnek = true, jumpifnotltk = true,
	jumpifnotlek = true, jumpifnotgtk = true, jumpifnotgek = true,
	jumpnumifnoteqk = true, jumpnumifnotnek = true, jumpnumifnotltk = true,
	jumpnumifnotlek = true, jumpnumifnotgtk = true, jumpnumifnotgek = true,
}
local REG_C: { [string]: boolean } = {
	gettable = true, settable = true,
	concat = true, add = true, sub = true, mul = true, div = true, idiv = true,
	addnum = true, subnum = true, mulnum = true, divnum = true, idivnum = true, modnum = true, pownum = true,
	mod = true, pow = true, eq = true, ne = true, lt = true, le = true, gt = true, ge = true,
	eqnum = true, nenum = true, ltnum = true, lenum = true, gtnum = true, genum = true,
	jumpifnoteq = true, jumpifnotne = true, jumpifnotlt = true,
	jumpifnotle = true, jumpifnotgt = true, jumpifnotge = true,
	jumpnumifnoteq = true, jumpnumifnotne = true, jumpnumifnotlt = true,
	jumpnumifnotle = true, jumpnumifnotgt = true, jumpnumifnotge = true,
	subrk = true, divrk = true,
}

local function passInternalCalls(proto: Proto)
	local holdsClosure: { [number]: boolean } = {}
	local holdsSelf: { [number]: boolean } = {}
	for _, insn in proto.code do
		local op = insn.op
		local a = insn.a
		if op == "closure" then
			holdsClosure[a :: number] = true
			holdsSelf[a :: number] = false
		elseif op == "getupval" and proto.selfupval ~= nil and insn.b == proto.selfupval then
			holdsClosure[a :: number] = true
			holdsSelf[a :: number] = true
		elseif op == "move" then
			holdsClosure[a :: number] = holdsClosure[insn.b :: number]
			holdsSelf[a :: number] = holdsSelf[insn.b :: number]
		elseif op == "call" then
			if holdsSelf[a :: number] then
				insn.op = "callself"
			elseif holdsClosure[a :: number] or insn.__internal then
				insn.op = "callinternal"
			end
			holdsClosure[a :: number] = nil
			holdsSelf[a :: number] = nil
		elseif op == "tailcall" and holdsSelf[a :: number] then
			insn.op = "tailself"
		elseif a ~= nil and not NON_DEFINING[op] then
			holdsClosure[a] = nil
			holdsSelf[a] = nil
		end
	end
end

local COPY_USE_A: { [string]: boolean } = {
	setglobal = true,
	setupval = true,
	settable = true,
	settablek = true,
	settablen = true,
	setlist = true,
	jumpif = true,
	jumpifnot = true,
	muladdnumk = true,
}

local COPY_USE_B: { [string]: boolean } = {
	move = true,
	gettable = true,
	settable = true,
	gettablek = true,
	settablek = true,
	gettablen = true,
	settablen = true,
	self = true,
	neg = true,
	["not"] = true,
	len = true,
	add = true, sub = true, mul = true, div = true, idiv = true, mod = true, pow = true,
	addnum = true, subnum = true, mulnum = true, divnum = true, idivnum = true, modnum = true, pownum = true,
	addk = true, subk = true, mulk = true, divk = true, idivk = true, modk = true, powk = true,
	addnumk = true, subnumk = true, mulnumk = true, divnumk = true, idivnumk = true, modnumk = true, pownumk = true,
	muladdnumk = true,
	eq = true, ne = true, lt = true, le = true, gt = true, ge = true,
	eqnum = true, nenum = true, ltnum = true, lenum = true, gtnum = true, genum = true,
	jumpifnoteq = true, jumpifnotne = true, jumpifnotlt = true,
	jumpifnotle = true, jumpifnotgt = true, jumpifnotge = true,
	jumpnumifnoteq = true, jumpnumifnotne = true, jumpnumifnotlt = true,
	jumpnumifnotle = true, jumpnumifnotgt = true, jumpnumifnotge = true,
	jumpifnoteqk = true, jumpifnotnek = true, jumpifnotltk = true,
	jumpifnotlek = true, jumpifnotgtk = true, jumpifnotgek = true,
	jumpnumifnoteqk = true, jumpnumifnotnek = true, jumpnumifnotltk = true,
	jumpnumifnotlek = true, jumpnumifnotgtk = true, jumpnumifnotgek = true,
}

local COPY_USE_C: { [string]: boolean } = {
	gettable = true,
	settable = true,
	add = true, sub = true, mul = true, div = true, idiv = true, mod = true, pow = true,
	addnum = true, subnum = true, mulnum = true, divnum = true, idivnum = true, modnum = true, pownum = true,
	eq = true, ne = true, lt = true, le = true, gt = true, ge = true,
	eqnum = true, nenum = true, ltnum = true, lenum = true, gtnum = true, genum = true,
	jumpifnoteq = true, jumpifnotne = true, jumpifnotlt = true,
	jumpifnotle = true, jumpifnotgt = true, jumpifnotge = true,
	jumpnumifnoteq = true, jumpnumifnotne = true, jumpnumifnotlt = true,
	jumpnumifnotle = true, jumpnumifnotgt = true, jumpnumifnotge = true,
	subrk = true, divrk = true,
}

local COPY_BARRIER: { [string]: boolean } = {
	getglobal = true, getimport = true, getimport3 = true, setglobal = true,
	getglobalreuse = true,
	gettable = true, gettablek = true, gettablen = true,
	settable = true, settablek = true, settablen = true, self = true,
	call = true, callinternal = true, callself = true,
	callnative0 = true, callnative1 = true, callnative2 = true, callnative3 = true,
	tailcall = true,
	tailself = true,
	neg = true, len = true, concat = true,
	add = true, sub = true, mul = true, div = true, idiv = true, mod = true, pow = true,
	addk = true, subk = true, mulk = true, divk = true, idivk = true, modk = true, powk = true,
	subrk = true, divrk = true,
	eq = true, ne = true, lt = true, le = true, gt = true, ge = true,
	jumpifnoteq = true, jumpifnotne = true, jumpifnotlt = true,
	jumpifnotle = true, jumpifnotgt = true, jumpifnotge = true,
	newtable = true, duptable = true, closure = true,
	newvararg = true,
	jump = true, jumpif = true, jumpifnot = true,
	jumpnumifnoteq = true, jumpnumifnotne = true, jumpnumifnotlt = true,
	jumpnumifnotle = true, jumpnumifnotgt = true, jumpnumifnotge = true,
	jumpifnoteqk = true, jumpifnotnek = true, jumpifnotltk = true,
	jumpifnotlek = true, jumpifnotgtk = true, jumpifnotgek = true,
	jumpnumifnoteqk = true, jumpnumifnotnek = true, jumpnumifnotltk = true,
	jumpnumifnotlek = true, jumpnumifnotgtk = true, jumpnumifnotgek = true,
	forprep = true, forloop = true, forprep1 = true, forloop1 = true,
	forgprep = true, forgloop = true, forgloop1 = true, forgloop2 = true,
}

local COPY_CAPTURED_BARRIER: { [string]: boolean } = {
	getglobal = true, getimport = true, getimport3 = true, getglobalreuse = true,
	gettable = true, gettablek = true, gettablen = true,
	settable = true, settablek = true, settablen = true,
	neg = true, len = true, concat = true,
	add = true, sub = true, mul = true, div = true, idiv = true, mod = true, pow = true,
	addk = true, subk = true, mulk = true, divk = true, idivk = true, modk = true, powk = true,
	subrk = true, divrk = true,
	eq = true, ne = true, lt = true, le = true, gt = true, ge = true,
	jumpifnoteq = true, jumpifnotne = true, jumpifnotlt = true,
	jumpifnotle = true, jumpifnotgt = true, jumpifnotge = true,
	jumpifnoteqk = true, jumpifnotnek = true, jumpifnotltk = true,
	jumpifnotlek = true, jumpifnotgtk = true, jumpifnotgek = true,
	self = true,
}

local COPY_CALL: { [string]: boolean } = {
	call = true, callinternal = true, callself = true,
	callnative0 = true, callnative1 = true, callnative2 = true, callnative3 = true,
}

local COPY_NO_BARRIER: { [string]: boolean } = {
	jump = true, jumpif = true, jumpifnot = true,
	jumpnumifnoteq = true, jumpnumifnotne = true, jumpnumifnotlt = true,
	jumpnumifnotle = true, jumpnumifnotgt = true, jumpnumifnotge = true,
	jumpnumifnoteqk = true, jumpnumifnotnek = true, jumpnumifnotltk = true,
	jumpnumifnotlek = true, jumpnumifnotgtk = true, jumpnumifnotgek = true,
	newtable = true, duptable = true, closure = true,
}

local function passCopyProp(module: Module, proto: Proto)
	local code = proto.code
	local captured: { number } = {}
	local seenCaptured: { [number]: boolean } = {}
	for _, insn in code do
		if insn.op == "closure" and insn.c ~= nil then
			local child = module.protos[insn.c + 1]
			if child ~= nil then
				for _, descriptor in child.upvals do
					if descriptor.kind == "local" and not seenCaptured[descriptor.index] then
						seenCaptured[descriptor.index] = true
						table_insert(captured, descriptor.index)
					end
				end
			end
		end
	end
	local isTarget: { [Insn]: boolean } = {}
	for _, insn in code do
		local target = insn._tref
		if target ~= nil then isTarget[target] = true end
	end

	local aliases: { [number]: number } = {}
	local numbers: { [number]: number } = {}
	local function resolve(register: number): number
		return aliases[register] or register
	end
	local function invalidate(register: number)
		aliases[register] = nil
		numbers[register] = nil
		local stale
		for destination, source in aliases do
			if source == register then
				stale = stale or {}
				table_insert(stale, destination)
			end
		end
		if stale then
			for _, destination in stale do aliases[destination] = nil end
		end
	end

	for _, insn in code do
		if isTarget[insn] then
			aliases = {}
			numbers = {}
		end
		local op = insn.op

		if COPY_USE_A[op] and insn.a ~= nil then insn.a = resolve(insn.a) end
		if COPY_USE_B[op] and insn.b ~= nil then insn.b = resolve(insn.b) end
		if COPY_USE_C[op] and insn.c ~= nil then insn.c = resolve(insn.c) end
		if op == "return" and insn.b == 2 and insn.a ~= nil then
			insn.a = resolve(insn.a)
		elseif op == "tailcall" and insn.b == 1 and insn.a ~= nil then
			insn.a = resolve(insn.a)
		end
		if (op == "gettable" or op == "settable") and insn.c ~= nil then
			local key = numbers[insn.c]
			if key ~= nil and key >= 1 and key <= 256 and key % 1 == 0 then
				insn.op = if op == "gettable" then "gettablen" else "settablen"
				insn.c = key - 1
			end
		end

		local destination = insn.a
		if op == "move" then
			local source = insn.b :: number
			invalidate(destination :: number)
			if destination ~= source then aliases[destination :: number] = source end
		elseif destination ~= nil and not NON_DEFINING[op] then
			invalidate(destination)
			if op == "self" then invalidate(destination + 1) end
			if op == "loadn" and type(insn.c) == "number" then numbers[destination] = insn.c end
		end

		if COPY_CALL[op] then
			local first = insn.a :: number
			local results = insn.c :: number
			local lastResult = if results == 0 then proto.maxstack - 1 else first + results - 2
			for register = first, lastResult do invalidate(register) end
			for _, register in captured do invalidate(register) end
		elseif COPY_CAPTURED_BARRIER[op] then
			for _, register in captured do invalidate(register) end
		elseif COPY_NO_BARRIER[op] then
		elseif COPY_BARRIER[op] then
			aliases = {}
			numbers = {}
		end
	end
end

local function passNativeCalls(proto: Proto)
	local code = proto.code
	local isTarget: { [Insn]: boolean } = {}
	for _, insn in code do
		local target = insn._tref
		if target ~= nil then isTarget[target] = true end
	end

	local native: { [number]: boolean } = {}
	for _, insn in code do
		if isTarget[insn] then
			native = {}
		end

		local op = insn.op
		local a = insn.a
		if op == "getglobal" or op == "getglobalreuse" or op == "getimport" or op == "getimport3" then
			native[a :: number] = true
		elseif op == "move" then
			native[a :: number] = native[insn.b :: number]
		elseif op == "call" then
			local base = a :: number
			local args = (insn.b :: number) - 1
			if native[base] and args >= 0 and args <= 3 then
				insn.op = `callnative{args}`
			end
			native[base] = nil
		elseif a ~= nil and not NON_DEFINING[op] then
			native[a] = nil
		end

		if op == "jump" or op == "jumpif" or op == "jumpifnot"
			or op == "jumpifnoteq" or op == "jumpifnotne" or op == "jumpifnotlt"
			or op == "jumpifnotle" or op == "jumpifnotgt" or op == "jumpifnotge"
			or op == "jumpnumifnoteq" or op == "jumpnumifnotne" or op == "jumpnumifnotlt"
			or op == "jumpnumifnotle" or op == "jumpnumifnotgt" or op == "jumpnumifnotge"
			or op == "jumpifnoteqk" or op == "jumpifnotnek" or op == "jumpifnotltk"
			or op == "jumpifnotlek" or op == "jumpifnotgtk" or op == "jumpifnotgek"
			or op == "jumpnumifnoteqk" or op == "jumpnumifnotnek" or op == "jumpnumifnotltk"
			or op == "jumpnumifnotlek" or op == "jumpnumifnotgtk" or op == "jumpnumifnotgek"
			or op == "forprep" or op == "forloop" or op == "forprep1" or op == "forloop1"
			or op == "forgprep" or op == "forgloop" or op == "forgloop1" or op == "forgloop2" then
			native = {}
		end
	end
end

local function passInline(module: Module, proto: Proto)
	local code = proto.code
	local protos = module.protos
	local holds: { [number]: number } = {}
	local i = 1
	while i <= #code do
		local insn = code[i]
		local op = insn.op

		if op == "closure" then
			local pid = (insn.c :: number) + 1
			local cal = protos[pid]
			if cal ~= nil and isInlinable(cal) then
				holds[insn.a :: number] = pid
			else
				holds[insn.a :: number] = nil
			end
		elseif op == "move" and holds[insn.b :: number] ~= nil then
		elseif insn.a ~= nil and holds[insn.a :: number] ~= nil then
			holds[insn.a :: number] = nil
		end

		if op == "move" and holds[insn.b :: number] ~= nil then
			local protoId = holds[insn.b :: number]
			local callee = protos[protoId]
			do
				local mv = insn
				local call: Insn? = nil
				local callIdx: number? = nil
				local base = mv.a :: number
				for j = i + 1, math_min(#code, i + 1 + INLINE_MAX_INSNS) do
					local cand = code[j]
					if cand.a == base and cand.op ~= "call" and cand.op ~= "callinternal" then
						break
					end
					if (cand.op == "call" or cand.op == "callinternal") and cand.a == base then
						call = cand
						callIdx = j
						break
					end
					if cand.op == "jump" or cand.op == "return" or cand.op == "tailcall" then
						break
					end
				end
				if
					call ~= nil
					and callIdx ~= nil
					and (call.b :: number) >= 1 and (call.c :: number) >= 1
				then
					local nargs = (call.b :: number) - 1
					local nresults = (call.c :: number) - 1
					if nargs == callee.numparams and base + 1 + callee.maxstack <= 256 then
						if true then
							local shift = base + 1
							local cc = callee.code
							local ccIndexOf: { [Insn]: number } = {}
							for k, s in cc do
								ccIndexOf[s] = k
							end
							local function calleeTarget(s: Insn): number?
								if s.target ~= nil then
									return s.target
								end
								local ref = s._tref
								if ref ~= nil then
									return ccIndexOf[ref]
								end
								return nil
							end
							local clones: { Insn } = {}
							local endLabel: Insn = { op = "nop" }
							for k, src in cc do
								if src.op == "return" then
									clones[k] = { op = "return", a = src.a, b = src.b, line = src.line }
								else
									clones[k] = {
										op = src.op,
										a = if src.a ~= nil then src.a + shift else nil,
										b = if REG_B[src.op] and src.b ~= nil then src.b + shift else src.b,
										c = if REG_C[src.op] and src.c ~= nil then src.c + shift else src.c,
										aux = src.aux,
										note = src.note,
										line = src.line,
										typeHint = src.typeHint,
										pureRecord = src.pureRecord,
									}
								end
							end
							for k, src in cc do
								local t = calleeTarget(src)
								if t ~= nil then
									clones[k]._tref = clones[t]
								end
							end
							local returnHead: { [number]: Insn } = {}
							local body: { Insn } = {}
							for k, src in cc do
								if src.op == "return" then
									local head: Insn = { op = "nop", line = src.line }
									returnHead[k] = head
									table_insert(body, head)
									local b = src.b :: number
									local ra = src.a :: number
									local n = if b == 0 then 0 else b - 1
									for m = 0, n - 1 do
										local dst = base + m
										local srcReg = ra + m + shift
										if dst ~= srcReg then
											table_insert(body, { op = "move", a = dst, b = srcReg, line = src.line })
										end
									end
									for m = n, nresults - 1 do
										table_insert(body, { op = "loadnil", a = base + m, line = src.line })
									end
									local jmp: Insn = { op = "jump", line = src.line, _tref = endLabel }
									table_insert(body, jmp)
								else
									table_insert(body, clones[k])
								end
							end
							for kk, s2 in cc do
								local t2 = calleeTarget(s2)
								if t2 ~= nil and returnHead[t2] ~= nil then
									clones[kk]._tref = returnHead[t2]
								end
							end
							table_insert(body, endLabel)
							local ci: number = callIdx
							-- The callee move and the call stay as nop labels: jumps may
							-- target them (e.g. a loop whose body starts at the move), and
							-- a jump to the call now falls into the inlined body.
							for _, dead in { code[i], code[ci] } do
								dead.op = "nop"
								dead.a, dead.b, dead.c, dead.aux, dead.target = nil, nil, nil, nil, nil
								dead.__internal = nil
							end
							local newcode: { Insn } = {}
							for j = 1, ci do table_insert(newcode, code[j]) end
							for _, c in body do table_insert(newcode, c) end
							for j = ci + 1, #code do table_insert(newcode, code[j]) end
							proto.code = newcode
							code = newcode
							local need = shift + callee.maxstack
							if need > proto.maxstack then
								proto.maxstack = need
							end
							holds = {}
							i = 0
						end
					end
				end
			end
		end
		i += 1
	end
end

local LOOP_PREP_OPS: { [string]: boolean } = {
	forprep = true,
	forprep1 = true,
	forgprep = true,
}

local function passJumpThread(proto: Proto)
	local code = proto.code
	local indexOf: { [Insn]: number } = {}
	for i, insn in code do
		indexOf[insn] = i
	end
	for i, insn in code do
		local orig = insn._tref
		if orig ~= nil and not LOOP_PREP_OPS[insn.op] then
			if orig.op == "jump" then
				local seen: { [Insn]: boolean } = {}
				local dest: Insn? = orig
				while dest ~= nil and dest.op == "jump" and not seen[dest] do
					seen[dest] = true
					dest = dest._tref
				end
				if dest ~= nil and dest ~= orig then
					insn._tref = dest
				end
			end
			if insn.op == "jump" then
				local tgt = insn._tref
				if tgt ~= nil and indexOf[tgt] == i + 1 then
					insn.op = "nop"
					insn._tref = nil
				end
			end
		end
	end
end

local COMPARISON: { [string]: boolean } = {
	eq = true,
	ne = true,
	lt = true,
	le = true,
	gt = true,
	ge = true,
}

local COMPARISON_BRANCH: { [string]: string } = {
	eq = "jumpifnoteq",
	ne = "jumpifnotne",
	lt = "jumpifnotlt",
	le = "jumpifnotle",
	gt = "jumpifnotgt",
	ge = "jumpifnotge",
}

local function passComparisonJumps(proto: Proto)
	local code = proto.code
	local isTarget: { [Insn]: boolean } = {}
	for _, insn in code do
		local target = insn._tref
		if target ~= nil then
			isTarget[target] = true
		end
	end

	local out: { Insn } = {}
	local index = 1
	while index <= #code do
		local comparison = code[index]
		local branch = code[index + 1]
		if
			COMPARISON[comparison.op]
			and comparison.target == nil
			and comparison._tref == nil
			and branch ~= nil
			and branch.op == "jumpifnot"
			and branch.a == comparison.a
			and branch.note == "discardCondition"
			and branch._tref ~= nil
			and not isTarget[branch]
		then
			comparison.op = COMPARISON_BRANCH[comparison.op]
			comparison.a = 0
			comparison.note = nil
			comparison._tref = branch._tref
			table_insert(out, comparison)
			index += 2
		else
			table_insert(out, comparison)
			index += 1
		end
	end
	proto.code = out
end

local function passCompact(proto: Proto)
	local code = proto.code
	local nextReal: Insn? = nil
	local redirect: { [Insn]: Insn } = {}
	for i = #code, 1, -1 do
		local insn = code[i]
		if insn.op == "nop" then
			if nextReal ~= nil then
				redirect[insn] = nextReal
			end
		else
			nextReal = insn
		end
	end

	local targeted: { [Insn]: boolean } = {}
	for _, insn in code do
		local ref = insn._tref
		local dest = if ref ~= nil then redirect[ref] or ref else nil
		if dest ~= nil then
			insn._tref = dest
			targeted[dest] = true
		end
	end

	local out: { Insn } = {}
	for _, insn in code do
		if insn.op ~= "nop" or (targeted[insn] and redirect[insn] == nil) then
			table_insert(out, insn)
		end
	end
	proto.code = out
end

function Optimizer.optimize(module: Module, options: Options?): Module
	local opts: Options = options or {}
	local pool = if opts.sccp or opts.fuseISA or opts.preEval or (opts.globalChains and opts.constFold ~= false)
		then ConstantPool.new(module.constants) else nil
	for _, proto in module.protos do
		if opts.globalChains then
			passGlobalChains(proto)
		end
		if opts.upvalChains ~= false and opts.globalChains then
			passUpvalChains(proto)
		end
		if opts.constFold ~= false and opts.globalChains then
			passConstFold(module, proto, pool :: ConstantPool.Pool)
		end
		if opts.sccp then
			Sccp.optimize(module, proto, pool, opts.trustTypes)
		end
		if opts.internalCalls then
			passInternalCalls(proto)
		end
		if opts.inlining or opts.loopUnroll or opts.deadCode or opts.deadStore or opts.nativeCalls or opts.copyProp or opts.jumpThread or opts.comparisonJumps or opts.numericSpecialize or opts.ssaOpt or opts.fuseISA
			or opts.globalChains or opts.peephole or opts.constFold or opts.sccp then
			linkTargets(proto.code)
			local expanded = false
			if opts.inlining then
				local before = proto.code
				passInline(module, proto)
				expanded = proto.code ~= before
			end
			if opts.nativeCalls then
				passNativeCalls(proto)
			end
			if opts.jumpThread then
				passJumpThread(proto)
			end
			if opts.loopUnroll then
				local before = proto.code
				passLoopUnroll(proto)
				expanded = expanded or proto.code ~= before
			end
			if opts.sccp and expanded then
				local present: { [Insn]: boolean } = {}
				for _, insn in proto.code do present[insn] = true end
				local intact = true
				for _, insn in proto.code do
					local ref = insn._tref
					if ref ~= nil and not present[ref] then intact = false; break end
				end
				if intact then
					relinkTargets(proto.code)
					Sccp.optimize(module, proto, pool, opts.trustTypes)
					linkTargets(proto.code)
				end
			end
			if opts.deadCode then
				passDeadCode(proto)
			end
			if opts.comparisonJumps then
				passComparisonJumps(proto)
			end
			if opts.numericSpecialize then
				NumericSpecialize.optimize(module, proto, opts.trustTypes)
			end
			if opts.ssaOpt then
				local present: { [Insn]: boolean } = {}
				for _, insn in proto.code do present[insn] = true end
				local intact = true
				for _, insn in proto.code do
					local ref = insn._tref
					if ref ~= nil and not present[ref] then intact = false; break end
				end
				if intact then
					relinkTargets(proto.code)
					SsaOpt.optimize(module, proto, opts.trustTypes)
					linkTargets(proto.code)
				end
			end
			if opts.copyProp then
				passCopyProp(module, proto)
			end
			if opts.deadStore then
				DeadStore.optimize(module, proto)
			end
			if opts.globalChains or opts.peephole then
				passPeephole(proto)
			end
			passCompact(proto)
			relinkTargets(proto.code)
		elseif opts.globalChains or opts.peephole then
			passPeephole(proto)
		end
	end
	if opts.preEval then
		local pe = PreEval.optimize(module, pool, {
			maxSteps = opts.preEvalMaxSteps,
			maxEntries = opts.preEvalMaxEntries,
		})
		if pe.changed then
			for pid in pe.modifiedProtos do
				local proto = module.protos[pid]
				if proto == nil then continue end
				if opts.sccp then
					Sccp.optimize(module, proto, pool, opts.trustTypes)
				end
				linkTargets(proto.code)
				if opts.deadCode then
					passDeadCode(proto)
				end
				if opts.comparisonJumps then
					passComparisonJumps(proto)
				end
				if opts.numericSpecialize then
					NumericSpecialize.optimize(module, proto, opts.trustTypes)
				end
				if opts.copyProp then
					passCopyProp(module, proto)
				end
				if opts.deadStore then
					DeadStore.optimize(module, proto)
				end
				if opts.globalChains or opts.peephole then
					passPeephole(proto)
				end
				passCompact(proto)
				relinkTargets(proto.code)
			end
		end
	end
	if opts.fuseISA then
		for _, proto in module.protos do
			linkTargets(proto.code)
			FuseISA.optimize(module, proto, pool)
			passCompact(proto)
			relinkTargets(proto.code)
		end
		FuseISA.optimizeModule(module, pool)
	end
	return module
end

return Optimizer
