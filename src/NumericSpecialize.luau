--!strict
--!native

local IR = require("./IR")
local TypeInfo = require("./TypeInfo")

local bit32_band = bit32.band
local bit32_bnot = bit32.bnot
local bit32_bor = bit32.bor
local bit32_lshift = bit32.lshift
local math_ceil = math.ceil
local math_floor = math.floor
local math_max = math.max
local math_min = math.min
local table_clone = table.clone
local table_create = table.create

type Module = IR.Module
type Proto = IR.Proto
type Insn = IR.Insn
type Bits = number | { number }

local NumericSpecialize = {}

local ARITH: { [string]: string } = {
	add = "addnum",
	sub = "subnum",
	mul = "mulnum",
	div = "divnum",
	idiv = "idivnum",
	mod = "modnum",
	pow = "pownum",
}

local ARITH_K: { [string]: string } = {
	addk = "addnumk",
	subk = "subnumk",
	mulk = "mulnumk",
	divk = "divnumk",
	idivk = "idivnumk",
	modk = "modnumk",
	powk = "pownumk",
}

local COMPARE: { [string]: string } = {
	eq = "eqnum", ne = "nenum", lt = "ltnum", le = "lenum", gt = "gtnum", ge = "genum",
}

local BRANCH_COMPARE: { [string]: string } = {
	jumpifnoteq = "jumpnumifnoteq", jumpifnotne = "jumpnumifnotne",
	jumpifnotlt = "jumpnumifnotlt", jumpifnotle = "jumpnumifnotle",
	jumpifnotgt = "jumpnumifnotgt", jumpifnotge = "jumpnumifnotge",
}

local BRANCH_COMPARE_K: { [string]: string } = {
	jumpifnoteqk = "jumpnumifnoteqk", jumpifnotnek = "jumpnumifnotnek",
	jumpifnotltk = "jumpnumifnotltk", jumpifnotlek = "jumpnumifnotlek",
	jumpifnotgtk = "jumpnumifnotgtk", jumpifnotgek = "jumpnumifnotgek",
}

local DEFINES_A: { [string]: boolean } = {
	loadnil = true, loadbool = true, loadn = true, loadk = true, move = true,
	getglobal = true, getglobalreuse = true, getimport = true, getimport3 = true, getupval = true,
	newtable = true, duptable = true, gettable = true, gettablek = true, gettablen = true,
	closure = true, neg = true, ["not"] = true, len = true, concat = true,
	add = true, sub = true, mul = true, div = true, idiv = true, mod = true, pow = true,
	addk = true, subk = true, mulk = true, divk = true, idivk = true, modk = true, powk = true,
	addnum = true, subnum = true, mulnum = true, divnum = true, idivnum = true, modnum = true, pownum = true,
	addnumk = true, subnumk = true, mulnumk = true, divnumk = true, idivnumk = true, modnumk = true, pownumk = true,
	subrk = true, divrk = true,
	eq = true, ne = true, lt = true, le = true, gt = true, ge = true,
	eqnum = true, nenum = true, ltnum = true, lenum = true, gtnum = true, genum = true,
	muladdnumk = true,
}

local MAY_REENTER: { [string]: boolean } = {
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

local TERMINATOR: { [string]: boolean } = {
	["return"] = true,
	tailcall = true,
	tailself = true,
}

local ALWAYS_JUMP: { [string]: boolean } = {
	jump = true,
	forprep = true,
	forprep1 = true,
	forgprep = true,
}

local CONDITIONAL_JUMP: { [string]: boolean } = {
	jumpif = true, jumpifnot = true,
	jumpifnoteq = true, jumpifnotne = true, jumpifnotlt = true,
	jumpifnotle = true, jumpifnotgt = true, jumpifnotge = true,
	jumpnumifnoteq = true, jumpnumifnotne = true, jumpnumifnotlt = true,
	jumpnumifnotle = true, jumpnumifnotgt = true, jumpnumifnotge = true,
	jumpifnoteqk = true, jumpifnotnek = true, jumpifnotltk = true,
	jumpifnotlek = true, jumpifnotgtk = true, jumpifnotgek = true,
	jumpnumifnoteqk = true, jumpnumifnotnek = true, jumpnumifnotltk = true,
	jumpnumifnotlek = true, jumpnumifnotgtk = true, jumpnumifnotgek = true,
	forloop = true, forloop1 = true,
	forgloop = true, forgloop1 = true, forgloop2 = true,
}

-- Unboxed u32 bitmask for maxstack <= 32 (`words == 1`), word array otherwise.
local function clone(bits: Bits, words: number): Bits
	return if words == 1 then bits else table_clone(bits :: { number })
end

local function empty(words: number): Bits
	return if words == 1 then 0 else table_create(words, 0)
end

local function has(bits: Bits, register: number?): boolean
	if register == nil or register < 0 then return false end
	if type(bits) == "number" then
		return register < 32 and bit32_band(bits, bit32_lshift(1, register)) ~= 0
	end
	local word = math_floor(register / 32) + 1
	return bit32_band(bits[word] or 0, bit32_lshift(1, register % 32)) ~= 0
end

local function set(bits: Bits, register: number?, value: boolean): Bits
	if register == nil or register < 0 then return bits end
	if type(bits) == "number" then
		if register >= 32 then return bits end
		local mask = bit32_lshift(1, register)
		return if value then bit32_bor(bits, mask) else bit32_band(bits, bit32_bnot(mask))
	end
	local word = math_floor(register / 32) + 1
	local mask = bit32_lshift(1, register % 32)
	if value then
		bits[word] = bit32_bor(bits[word], mask)
	else
		bits[word] = bit32_band(bits[word], bit32_bnot(mask))
	end
	return bits
end

local function setRange(bits: Bits, first: number?, last: number?, value: boolean): Bits
	if first == nil or last == nil then return bits end
	if first > last then return bits end
	if first == last then return set(bits, first, value) end
	local lo = math_max(first, 0)
	if type(bits) == "number" then
		local hi = math_min(last, 31)
		if lo > hi then return bits end
		local width = hi - lo + 1
		local mask = if width == 32
			then bit32_bnot(0)
			else bit32_lshift(bit32_lshift(1, width) - 1, lo)
		return if value
			then bit32_bor(bits :: number, mask)
			else bit32_band(bits :: number, bit32_bnot(mask))
	end
	local words = bits :: { number }
	local hi = math_min(last, #words * 32 - 1)
	if lo > hi then return bits end
	local firstWord = math_floor(lo / 32) + 1
	local lastWord = math_floor(hi / 32) + 1
	for word = firstWord, lastWord do
		local low = if word == firstWord then lo % 32 else 0
		local high = if word == lastWord then hi % 32 else 31
		local width = high - low + 1
		local mask = if width == 32
			then bit32_bnot(0)
			else bit32_lshift(bit32_lshift(1, width) - 1, low)
		words[word] = if value
			then bit32_bor(words[word], mask)
			else bit32_band(words[word], bit32_bnot(mask))
	end
	return bits
end

local function capturedBits(module: Module, proto: Proto, words: number): Bits
	local bits = empty(words)
	for _, insn in proto.code do
		if insn.op == "closure" and insn.c ~= nil then
			local child = module.protos[insn.c + 1]
			if child ~= nil then
				for _, descriptor in child.upvals do
					if descriptor.kind == "local" then bits = set(bits, descriptor.index, true) end
				end
			end
		end
	end
	return bits
end

local function targetIndex(code: { Insn }): { [Insn]: number }
	local result: { [Insn]: number } = {}
	for pc, insn in code do result[insn] = pc end
	return result
end

local NATIVE_CALL: { [string]: boolean } = { callnative0 = true, callnative1 = true, callnative2 = true, callnative3 = true }

local function transfer(module: Module, proto: Proto, insn: Insn, input: Bits, words: number, captured: Bits, hasCaptured: boolean, trustTypes: boolean): (Bits, string?)
	local output = input
	local op = insn.op
	local a, b, c = insn.a, insn.b, insn.c
	local safe = false
	local specialized: string? = nil

	if op == "loadn" then
		output = set(output, a, true)
	elseif op == "loadk" then
		output = set(output, a, type(module.constants[(insn.aux :: number)]) == "number")
	elseif op == "move" then
		output = set(output, a, has(input, b))
	elseif ARITH[op] ~= nil then
		safe = has(input, b) and has(input, c)
		if safe then specialized = ARITH[op] end
		output = set(output, a, safe)
	elseif ARITH_K[op] ~= nil then
		safe = has(input, b) and type(module.constants[c :: number]) == "number"
		if safe then specialized = ARITH_K[op] end
		output = set(output, a, safe)
	elseif op == "addnum" or op == "subnum" or op == "mulnum" or op == "divnum"
		or op == "idivnum" or op == "modnum" or op == "pownum"
		or op == "addnumk" or op == "subnumk" or op == "mulnumk" or op == "divnumk"
		or op == "idivnumk" or op == "modnumk" or op == "pownumk" then
		output = set(output, a, true)
	elseif op == "neg" then
		safe = has(input, b)
		output = set(output, a, safe)
	elseif op == "subrk" or op == "divrk" then
		safe = has(input, c) and type(module.constants[b :: number]) == "number"
		output = set(output, a, safe)
	elseif COMPARE[op] ~= nil then
		safe = has(input, b) and has(input, c)
		if safe then specialized = COMPARE[op] end
		output = set(output, a, false)
	elseif BRANCH_COMPARE[op] ~= nil then
		safe = has(input, b) and has(input, c)
		if safe then specialized = BRANCH_COMPARE[op] end
	elseif BRANCH_COMPARE_K[op] ~= nil then
		safe = has(input, b) and type(module.constants[c :: number]) == "number"
		if safe then specialized = BRANCH_COMPARE_K[op] end
	elseif op == "eqnum" or op == "nenum" or op == "ltnum" or op == "lenum"
		or op == "gtnum" or op == "genum" then
		output = set(output, a, false)
	elseif op == "muladdnumk" then
		output = set(output, a, true)
	elseif op == "self" then
		output = setRange(output, a, (a :: number) + 1, false)
	elseif op == "call" or op == "callinternal" or op == "callself" then
		if c == 0 then output = setRange(output, a, proto.maxstack - 1, false)
		elseif (c :: number) > 1 then output = setRange(output, a, (a :: number) + (c :: number) - 2, false) end
		if trustTypes and c == 2 and TypeInfo.isNumeric(insn.typeHint) then
			output = set(output, a, true)
		end
	elseif NATIVE_CALL[op] then
		if c == 0 then output = setRange(output, a, proto.maxstack - 1, false)
		elseif (c :: number) > 1 then output = setRange(output, a, (a :: number) + (c :: number) - 2, false) end
		if trustTypes and c == 2 and TypeInfo.isNumeric(insn.typeHint) then
			output = set(output, a, true)
		end
	elseif op == "newvararg" then
		output = setRange(output, a, if b == 0 then proto.maxstack - 1 else (a :: number) + (b :: number) - 2, false)
	elseif op == "forprep" then
		output = setRange(output, a, (a :: number) + 2, true)
	elseif op == "forprep1" then
		output = setRange(output, a, (a :: number) + 1, true)
	elseif op == "forloop" then
		output = set(output, a, true)
		output = set(output, (a :: number) + 3, true)
	elseif op == "forloop1" then
		output = set(output, a, true)
		output = set(output, (a :: number) + 2, true)
	elseif op == "forgprep" then
		output = setRange(output, a, (a :: number) + 2, false)
	elseif op == "forgloop1" then
		output = setRange(output, (a :: number) + 2, (a :: number) + 3, false)
		local hints = insn.loopTypeHints
		if trustTypes and hints ~= nil and TypeInfo.isNumeric(hints[1]) then
			output = set(output, (a :: number) + 3, true)
		end
	elseif op == "forgloop2" then
		output = setRange(output, (a :: number) + 2, (a :: number) + 4, false)
		local hints = insn.loopTypeHints
		if trustTypes and hints ~= nil then
			if TypeInfo.isNumeric(hints[1]) then output = set(output, (a :: number) + 3, true) end
			if TypeInfo.isNumeric(hints[2]) then output = set(output, (a :: number) + 4, true) end
		end
	elseif op == "forgloop" then
		output = setRange(output, (a :: number) + 2, (a :: number) + 2 + (insn.aux :: number), false)
		local hints = insn.loopTypeHints
		if trustTypes and hints ~= nil then
			for i = 1, (insn.aux :: number) do
				if TypeInfo.isNumeric(hints[i]) then output = set(output, (a :: number) + 2 + i, true) end
			end
		end
	elseif op == "len" then
		output = set(output, a, true)
	elseif DEFINES_A[op] then
		output = set(output, a, trustTypes and TypeInfo.isNumeric(insn.typeHint))
	end

	if hasCaptured and MAY_REENTER[op] and not safe then
		if words == 1 then
			output = bit32_band(output :: number, bit32_bnot(captured :: number))
		else
			local result, capturedWords = output :: { number }, captured :: { number }
			for word = 1, words do
				result[word] = bit32_band(result[word], bit32_bnot(capturedWords[word]))
			end
		end
	end
	return output, specialized
end

local CANDIDATE: { [string]: boolean } = {}
for _, replacements in { ARITH, ARITH_K, COMPARE, BRANCH_COMPARE, BRANCH_COMPARE_K } do
	for op in replacements do CANDIDATE[op] = true end
end

function NumericSpecialize.optimize(module: Module, proto: Proto, trustTypesOpt: boolean?)
	local code = proto.code
	local count = #code
	if count == 0 then return end
	local needed = false
	for _, insn in code do
		if CANDIDATE[insn.op] then needed = true; break end
	end
	if not needed then return end
	local trustTypes = trustTypesOpt == true or proto.isChecked == true
	local words = math_max(1, math_ceil(proto.maxstack / 32))
	local captured = capturedBits(module, proto, words)
	local hasCaptured = false
	if words == 1 then
		hasCaptured = (captured :: number) ~= 0
	else
		for word = 1, words do
			if (captured :: { number })[word] ~= 0 then hasCaptured = true; break end
		end
	end
	local indexOf = targetIndex(code)

	local function targetOf(insn: Insn): number?
		local ref = insn._tref
		return if ref ~= nil then indexOf[ref] else insn.target
	end

	local leaders: { boolean } = table_create(count, false :: boolean)
	leaders[1] = true
	for pc, insn in code do
		local op = insn.op
		local jump = ALWAYS_JUMP[op]
		local conditional = CONDITIONAL_JUMP[op]
		if jump or conditional then
			local target = targetOf(insn)
			if target ~= nil and target >= 1 and target <= count then leaders[target] = true end
		end
		if pc < count and (TERMINATOR[op] or jump or conditional) then
			leaders[pc + 1] = true
		end
	end
	local starts: { number } = {}
	local finishes: { number } = {}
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

	local incoming: { [number]: Bits } = {}
	local queued: { boolean } = table_create(blockCount, false :: boolean)
	local pending = 1
	local lowest = 1
	local currentBlock = 0
	local replacements: { [number]: string } = {}
	local entryBits = empty(words)
	if trustTypes and proto.paramTypes ~= nil then
		for i = 1, proto.numparams do
			if TypeInfo.isNumeric(proto.paramTypes[i]) then
				entryBits = set(entryBits, i - 1, true)
			end
		end
	end
	incoming[1] = entryBits
	queued[1] = true

	local function enqueue(block: number)
		queued[block] = true
		pending += 1
		if block <= currentBlock and block < lowest then lowest = block end
	end

	local function merge(pc: number?, state: Bits, adopt: boolean)
		if pc == nil or pc < 1 or pc > count then return end
		local block = blockOf[pc]
		local current = incoming[block]
		if current == nil then
			incoming[block] = if adopt then state else clone(state, words)
			if not queued[block] then enqueue(block) end
			return
		end
		local changed = false
		if words == 1 then
			local joined = bit32_band(current :: number, state :: number)
			if joined ~= current then incoming[block] = joined; changed = true end
		else
			local currentWords, stateWords = current :: { number }, state :: { number }
			for word = 1, words do
				local joined = bit32_band(currentWords[word], stateWords[word])
				if joined ~= currentWords[word] then currentWords[word] = joined; changed = true end
			end
		end
		if changed and not queued[block] then enqueue(block) end
	end

	while pending > 0 do
		local passStart = lowest
		lowest = blockCount + 1
		for block = passStart, blockCount do
			if queued[block] then
				queued[block] = false
				pending -= 1
				currentBlock = block
				local output = clone(incoming[block], words)
				local last = finishes[block]
				for pc = starts[block], last do
					local specialized: string?
					output, specialized = transfer(module, proto, code[pc], output, words, captured, hasCaptured, trustTypes)
					replacements[pc] = specialized
				end
				local insn = code[last]
				if not TERMINATOR[insn.op] then
					if ALWAYS_JUMP[insn.op] then
						merge(targetOf(insn), output, true)
					elseif CONDITIONAL_JUMP[insn.op] then
						-- Sound control-flow narrowing for `if type(r) == "number" then`
						local narrowedReg: number? = nil
						local narrowFallthrough = false
						if trustTypes and (insn.op == "jumpifnoteqk" or insn.op == "jumpifnotnek")
							and module.constants[insn.c :: number] == "number"
							and last >= starts[block] + 2 then
							local callInsn = code[last - 1]
							if (callInsn.op == "call" or callInsn.op == "callnative1")
								and callInsn.a == insn.b and callInsn.b == 2 and callInsn.c == 2 then
								local fnLoad = code[last - 2]
								local argMove: Insn? = nil
								if fnLoad.op == "move" and fnLoad.a == (callInsn.a :: number) + 1 and last >= starts[block] + 3 then
									argMove = fnLoad
									fnLoad = code[last - 3]
								end
								if fnLoad.op == "getglobal" and fnLoad.a == callInsn.a
									and (module.constants[fnLoad.aux :: number] == "type" or module.constants[fnLoad.aux :: number] == "typeof") then
									narrowedReg = if argMove ~= nil then argMove.b else (callInsn.a :: number) + 1
									narrowFallthrough = insn.op == "jumpifnoteqk"
								end
							end
						end
						if narrowedReg ~= nil and not has(captured, narrowedReg) then
							if narrowFallthrough then
								merge(targetOf(insn), output, false)
								merge(last + 1, set(output, narrowedReg, true), true)
							else
								merge(targetOf(insn), set(clone(output, words), narrowedReg, true), true)
								merge(last + 1, output, true)
							end
						else
							merge(targetOf(insn), output, true)
							merge(last + 1, output, false)
						end
					else
						merge(last + 1, output, true)
					end
				end
			end
		end
	end

	for pc, op in replacements do code[pc].op = op end
	-- Interpreter `^` executes dynamic POW (C pow()); strength-reduce x^2 to x*x.
	for _, insn in code do
		if insn.op == "pownumk" and module.constants[insn.c :: number] == 2 then
			insn.op = "mulnum"
			insn.c = insn.b
		end
	end
end

return NumericSpecialize
