--!strict
--!native

local IR = require("./IR")

local bit32_band = bit32.band
local bit32_bnot = bit32.bnot
local bit32_bor = bit32.bor
local bit32_lshift = bit32.lshift
local bit32_rshift = bit32.rshift
local buffer_copy = buffer.copy
local buffer_create = buffer.create
local buffer_fill = buffer.fill
local buffer_readu32 = buffer.readu32
local buffer_writeu32 = buffer.writeu32
local math_ceil = math.ceil
local math_floor = math.floor
local table_create = table.create

type Module = IR.Module
type Proto = IR.Proto
type Insn = IR.Insn

local DeadStore = {}
DeadStore.gapRetarget = true

-- Only side-effect-free ops may be deleted when dead; generic arithmetic/index/global ops can invoke metamethods.
local REMOVABLE: { [string]: boolean } = {
	loadnil = true,
	loadbool = true,
	loadn = true,
	loadk = true,
	move = true,
	getupval = true,
	newtable = true,
	duptable = true,
	closure = true,
	["not"] = true,
	addnum = true,
	subnum = true,
	mulnum = true,
	divnum = true,
	idivnum = true,
	modnum = true,
	pownum = true,
	addnumk = true,
	subnumk = true,
	mulnumk = true,
	divnumk = true,
	idivnumk = true,
	modnumk = true,
	pownumk = true,
	eqnum = true,
	nenum = true,
	ltnum = true,
	lenum = true,
	gtnum = true,
	genum = true,
	muladdnumk = true,
}

-- Ops that write A exactly once after any user code can be retargeted straight into a later move's destination.
local RETARGETABLE: { [string]: boolean } = {
	loadnil = true, loadbool = true, loadn = true, loadk = true, move = true,
	getupval = true, newtable = true, duptable = true, closure = true, ["not"] = true,
	addnum = true, subnum = true, mulnum = true, divnum = true,
	idivnum = true, modnum = true, pownum = true,
	addnumk = true, subnumk = true, mulnumk = true, divnumk = true,
	idivnumk = true, modnumk = true, pownumk = true,
	eqnum = true, nenum = true, ltnum = true, lenum = true, gtnum = true, genum = true,
	add = true, sub = true, mul = true, div = true, idiv = true, mod = true, pow = true,
	addk = true, subk = true, mulk = true, divk = true, idivk = true, modk = true, powk = true,
	subrk = true, divrk = true, neg = true, len = true,
	gettable = true, gettablek = true, gettablen = true,
	getglobal = true, getimport = true, getimport3 = true, getglobalreuse = true,
	eq = true, ne = true, lt = true, le = true, gt = true, ge = true, concat = true,
}

local TERMINATOR: { [string]: boolean } = {
	["return"] = true,
	tailcall = true,
	tailself = true,
}

local ALWAYS_JUMP: { [string]: boolean } = {
	jump = true,
	addk_jump = true,
	forprep = true,
	forprep1 = true,
	forgprep = true,
}

local CONDITIONAL_JUMP: { [string]: boolean } = {
	jumpif = true,
	jumpifnot = true,
	jumpifnoteq = true,
	jumpifnotne = true,
	jumpifnotlt = true,
	jumpifnotle = true,
	jumpifnotgt = true,
	jumpifnotge = true,
	jumpnumifnoteq = true,
	jumpnumifnotne = true,
	jumpnumifnotlt = true,
	jumpnumifnotle = true,
	jumpnumifnotgt = true,
	jumpnumifnotge = true,
	jumpifnoteqk = true, jumpifnotnek = true, jumpifnotltk = true,
	jumpifnotlek = true, jumpifnotgtk = true, jumpifnotgek = true,
	jumpnumifnoteqk = true, jumpnumifnotnek = true, jumpnumifnotltk = true,
	jumpnumifnotlek = true, jumpnumifnotgtk = true, jumpnumifnotgek = true,
	gettable_jlt = true, gettable_jeqk = true,
	forloop = true,
	forloop1 = true,
	forgloop = true,
	forgloop1 = true,
	forgloop2 = true,
}

local NATIVE_ARGS: { [string]: number } = { callnative0 = 0, callnative1 = 1, callnative2 = 2, callnative3 = 3 }

local DEF_A_ONLY: { [string]: boolean } = {
	loadnil = true, loadbool = true, loadn = true, loadk = true,
	getglobal = true, getimport = true, getimport3 = true, getupval = true,
	newtable = true, duptable = true,
}
local USE_B_DEF_A: { [string]: boolean } = {
	move = true, getglobalreuse = true, gettablek = true, gettablen = true,
	addk = true, subk = true, mulk = true, divk = true, idivk = true, modk = true, powk = true,
	addnumk = true, subnumk = true, mulnumk = true, divnumk = true, idivnumk = true, modnumk = true, pownumk = true,
	neg = true, ["not"] = true, len = true,
}
local USE_BC_DEF_A: { [string]: boolean } = {
	gettable = true,
	add = true, sub = true, mul = true, div = true, idiv = true, mod = true, pow = true,
	addnum = true, subnum = true, mulnum = true, divnum = true, idivnum = true, modnum = true, pownum = true,
	eq = true, ne = true, lt = true, le = true, gt = true, ge = true,
	eqnum = true, nenum = true, ltnum = true, lenum = true, gtnum = true, genum = true,
}
local USE_BC_ONLY: { [string]: boolean } = {
	jumpifnoteq = true, jumpifnotne = true, jumpifnotlt = true, jumpifnotle = true, jumpifnotgt = true, jumpifnotge = true,
	jumpnumifnoteq = true, jumpnumifnotne = true, jumpnumifnotlt = true, jumpnumifnotle = true, jumpnumifnotgt = true, jumpnumifnotge = true,
}
local USE_B_ONLY: { [string]: boolean } = {
	jumpifnoteqk = true, jumpifnotnek = true, jumpifnotltk = true, jumpifnotlek = true, jumpifnotgtk = true, jumpifnotgek = true,
	jumpnumifnoteqk = true, jumpnumifnotnek = true, jumpnumifnotltk = true, jumpnumifnotlek = true, jumpnumifnotgtk = true, jumpnumifnotgek = true,
}
local USE_A_ONLY: { [string]: boolean } = {
	setglobal = true, setupval = true, jumpif = true, jumpifnot = true,
}

local function rewriteNop(insn: Insn)
	insn.op = "nop"
	insn.a = nil
	insn.b = nil
	insn.c = nil
	insn.aux = nil
	insn.target = nil
	insn.note = nil
end

local function hasMatchingMulnumkBefore(code: { Insn }, bStart: number, pc: number, sum: Insn): boolean
	local prev = pc - 1
	while prev >= bStart and code[prev].op == "nop" do
		prev -= 1
	end
	if prev < bStart then return false end
	local product = code[prev]
	if product.op ~= "mulnumk" then return false end
	local temporary = product.a
	local destination = sum.a
	return temporary ~= nil and destination ~= nil and destination ~= temporary
		and ((sum.b == destination and sum.c == temporary)
			or (sum.c == destination and sum.b == temporary))
end

local function buildBlocks(proto: Proto): (number, { number }, { number }, { number }, { number }, { { number } })
	local code = proto.code
	local count = #code
	local hasBranch = false
	for pc = 1, count do
		local op = code[pc].op
		if ALWAYS_JUMP[op] or CONDITIONAL_JUMP[op] or TERMINATOR[op] then
			if pc < count or ALWAYS_JUMP[op] or CONDITIONAL_JUMP[op] then
				hasBranch = true
				break
			end
		end
	end
	if not hasBranch then
		return 1, { 1 }, { count }, { 0 }, { 0 }, { {} }
	end

	local indexOf: { [Insn]: number } = {}
	for pc = 1, count do
		indexOf[code[pc]] = pc
	end

	local function targetOf(insn: Insn): number?
		local ref = insn._tref
		if ref ~= nil then
			return indexOf[ref]
		end
		return insn.target
	end

	local isLeader: { [number]: boolean } = { [1] = true }
	for pc = 1, count do
		local insn = code[pc]
		local op = insn.op
		if TERMINATOR[op] then
			if pc < count then isLeader[pc + 1] = true end
		elseif ALWAYS_JUMP[op] then
			local t = targetOf(insn)
			if t ~= nil and t >= 1 and t <= count then isLeader[t] = true end
			if pc < count then isLeader[pc + 1] = true end
		elseif CONDITIONAL_JUMP[op] then
			local t = targetOf(insn)
			if t ~= nil and t >= 1 and t <= count then isLeader[t] = true end
			if pc < count then isLeader[pc + 1] = true end
		end
	end

	local blockStart: { number } = {}
	local blockEnd: { number } = {}
	local blockOf: { number } = table_create(count, 0)
	local blockCount = 0
	for pc = 1, count do
		if isLeader[pc] then
			if blockCount > 0 then
				blockEnd[blockCount] = pc - 1
			end
			blockCount += 1
			blockStart[blockCount] = pc
		end
		blockOf[pc] = blockCount
	end
	if blockCount > 0 then
		blockEnd[blockCount] = count
	end

	local succ1: { number } = table_create(blockCount, 0)
	local succ2: { number } = table_create(blockCount, 0)
	local preds: { { number } } = {}
	for b = 1, blockCount do
		preds[b] = {}
	end

	local function addEdge(from: number, toPc: number?)
		if toPc == nil or toPc < 1 or toPc > count then return end
		local to = blockOf[toPc]
		if succ1[from] == 0 then
			succ1[from] = to
		elseif succ1[from] ~= to and succ2[from] == 0 then
			succ2[from] = to
		else
			return
		end
		local p = preds[to]
		p[#p + 1] = from
	end

	for b = 1, blockCount do
		local lastPc = blockEnd[b]
		local insn = code[lastPc]
		local op = insn.op
		if TERMINATOR[op] then
		elseif ALWAYS_JUMP[op] then
			addEdge(b, targetOf(insn))
		elseif CONDITIONAL_JUMP[op] then
			if lastPc < count then addEdge(b, lastPc + 1) end
			addEdge(b, targetOf(insn))
		else
			if lastPc < count then addEdge(b, lastPc + 1) end
		end
	end

	return blockCount, blockStart, blockEnd, succ1, succ2, preds
end

local function bit1(reg: number?, maxstack: number): number
	if reg == nil or reg < 0 or reg >= maxstack then return 0 end
	return bit32_lshift(1, reg)
end

local function range1(first: number?, last: number?, maxstack: number): number
	if first == nil or last == nil then return 0 end
	local lo = if first < 0 then 0 else first
	local hi = if last >= maxstack then maxstack - 1 else last
	if lo > hi then return 0 end
	local width = hi - lo + 1
	if width >= 32 then return 0xffffffff end
	return bit32_lshift(bit32_lshift(1, width) - 1, lo)
end

local function insnMasks1(module: Module, maxstack: number, insn: Insn): (number, number)
	local op = insn.op
	if op == "nop" or op == "jump" then return 0, 0 end
	local a, b, c = insn.a, insn.b, insn.c
	if DEF_A_ONLY[op] then
		return 0, bit1(a, maxstack)
	elseif USE_B_DEF_A[op] then
		return bit1(b, maxstack), bit1(a, maxstack)
	elseif USE_BC_DEF_A[op] then
		return bit32_bor(bit1(b, maxstack), bit1(c, maxstack)), bit1(a, maxstack)
	elseif USE_A_ONLY[op] then
		return bit1(a, maxstack), 0
	elseif USE_BC_ONLY[op] then
		return bit32_bor(bit1(b, maxstack), bit1(c, maxstack)), 0
	elseif USE_B_ONLY[op] then
		return bit1(b, maxstack), 0
	elseif op == "settablek" or op == "settablen" then
		return bit32_bor(bit1(a, maxstack), bit1(b, maxstack)), 0
	elseif op == "settable" then
		return bit32_bor(bit1(a, maxstack), bit1(b, maxstack), bit1(c, maxstack)), 0
	elseif op == "call" or op == "callinternal" or op == "callself" or NATIVE_ARGS[op] ~= nil then
		local args = NATIVE_ARGS[op]
		local u: number
		if args ~= nil then
			u = range1(a, (a :: number) + args, maxstack)
		else
			local firstUse = if op == "callself" then (a :: number) + 1 else a
			u = range1(firstUse, if b == 0 then maxstack - 1 else (a :: number) + (b :: number) - 1, maxstack)
		end
		local d = 0
		if c == 0 then
			d = range1(a, maxstack - 1, maxstack)
		elseif (c :: number) > 1 then
			d = range1(a, (a :: number) + (c :: number) - 2, maxstack)
		end
		return u, d
	elseif op == "tailcall" or op == "tailself" then
		local firstUse = if op == "tailself" then (a :: number) + 1 else a
		return range1(firstUse, if b == 0 then maxstack - 1 else (a :: number) + (b :: number) - 1, maxstack), 0
	elseif op == "return" then
		return range1(a, if b == 0 then maxstack - 1 else (a :: number) + (b :: number) - 2, maxstack), 0
	elseif op == "muladdnumk" then
		local ma = bit1(a, maxstack)
		return bit32_bor(ma, bit1(b, maxstack)), ma
	elseif op == "subrk" or op == "divrk" then
		return bit1(c, maxstack), bit1(a, maxstack)
	elseif op == "self" then
		return bit1(b, maxstack), range1(a, (a :: number) + 1, maxstack)
	elseif op == "setlist" then
		return bit32_bor(bit1(a, maxstack), range1(b, if c == 0 then maxstack - 1 else (b :: number) + (c :: number) - 2, maxstack)), 0
	elseif op == "concat" then
		return range1(b, c, maxstack), bit1(a, maxstack)
	elseif op == "closure" then
		local u = 0
		if c ~= nil then
			local child = module.protos[c + 1]
			if child ~= nil then
				for _, desc in child.upvals do
					if desc.kind == "local" then
						u = bit32_bor(u, bit1(desc.index, maxstack))
					end
				end
			end
		end
		return u, bit1(a, maxstack)
	elseif op == "closeupvals" then
		return range1(a, maxstack - 1, maxstack), 0
	elseif op == "newvararg" then
		return 0, range1(a, if b == 0 then maxstack - 1 else (a :: number) + (b :: number) - 2, maxstack)
	elseif op == "forprep" then
		local m = range1(a, (a :: number) + 2, maxstack)
		return m, m
	elseif op == "forprep1" then
		local m = range1(a, (a :: number) + 1, maxstack)
		return m, m
	elseif op == "forloop" then
		return range1(a, (a :: number) + 2, maxstack), 0
	elseif op == "forloop1" then
		return range1(a, (a :: number) + 1, maxstack), 0
	elseif op == "forgprep" or op == "forgloop" or op == "forgloop1" or op == "forgloop2" then
		return range1(a, (a :: number) + 2, maxstack), 0
	elseif op == "getupval_move" then
		return bit1(insn.aux, maxstack), bit32_bor(bit1(a, maxstack), bit1(c, maxstack))
	elseif op == "getupval_move2" then
		return bit32_bor(bit1(c, maxstack), bit1(insn.aux, maxstack)), range1(a, (a :: number) + 2, maxstack)
	elseif op == "getupval_move_load" then
		return bit1(c, maxstack), range1(a, (a :: number) + 2, maxstack)
	elseif op == "move2" then
		return bit32_bor(bit1(b, maxstack), bit1(insn.aux, maxstack)), bit32_bor(bit1(a, maxstack), bit1(c, maxstack))
	elseif op == "move3" then
		return bit32_bor(bit1(b, maxstack), bit1(c, maxstack), bit1(insn.aux, maxstack)), range1(a, (a :: number) + 2, maxstack)
	elseif op == "loadv2" then
		return 0, bit32_bor(bit1(a, maxstack), bit1(c, maxstack))
	elseif op == "gettable2" or op == "muladd" or op == "mulsub" or op == "add3" or op == "mul3"
		or op == "add_gettable" or op == "mul_gettable" or op == "add_gettable2" then
		return bit32_bor(bit1(b, maxstack), bit1(c, maxstack), bit1(insn.aux, maxstack)), bit1(a, maxstack)
	elseif op == "muladdk" or op == "add_gettablek" or op == "addk_gettable" or op == "fastcall2" then
		return bit32_bor(bit1(b, maxstack), bit1(c, maxstack)), bit1(a, maxstack)
	elseif op == "gettablek2" or op == "gettablen2" or op == "mulk_addk" or op == "addk_jump"
		or op == "fastcall1" or op == "fastcall2k" then
		return bit1(b, maxstack), bit1(a, maxstack)
	elseif op == "gettablek_pair" then
		return bit1(b, maxstack), range1(a, (a :: number) + 1, maxstack)
	elseif op == "subk_move" then
		return bit32_bor(bit1(b, maxstack), bit1(c, maxstack)), range1(a, (a :: number) + 1, maxstack)
	elseif op == "add_settablek" or op == "gettable_settable" then
		return bit32_bor(bit1(a, maxstack), bit1(b, maxstack), bit1(c, maxstack), bit1(insn.aux, maxstack)), 0
	elseif op == "mul_settable" or op == "sub_settable" or op == "mulsub_settable" then
		return bit32_bor(bit1(a, maxstack), bit1(b, maxstack), bit1(c, maxstack), bit1(insn.aux, maxstack)), 0
	elseif op == "gettable_jlt" then
		return bit32_bor(bit1(a, maxstack), bit1(b, maxstack), bit1(c, maxstack)), 0
	elseif op == "gettable_jeqk" or op == "fastcall_void2" then
		return bit32_bor(bit1(a, maxstack), bit1(b, maxstack)), 0
	elseif op == "fastcall_void3" then
		return range1(a, (a :: number) + 2, maxstack), 0
	elseif op == "fastcall3" then
		local rc = insn.aux or 1
		return range1(b, (b :: number) + 2, maxstack), range1(a, (a :: number) + rc - 1, maxstack)
	elseif op == "getimport_call1" then
		return bit1(c, maxstack), bit1(a, maxstack)
	elseif op == "getimport_call2" then
		return range1((a :: number) + 1, (a :: number) + 2, maxstack), bit1(a, maxstack)
	end
	return 0, 0
end

DeadStore.operandMasks = insnMasks1

local function collectCaptured1(module: Module, proto: Proto): number
	local maxstack = proto.maxstack
	local captured = 0
	for _, insn in proto.code do
		if insn.op == "closure" and insn.c ~= nil then
			local child = module.protos[insn.c + 1]
			if child ~= nil then
				for _, desc in child.upvals do
					if desc.kind == "local" then
						captured = bit32_bor(captured, bit1(desc.index, maxstack))
					end
				end
			end
		end
	end
	return captured
end

local function optimizeSmall(module: Module, proto: Proto)
	local code = proto.code
	local maxstack = proto.maxstack
	local blockCount, blockStart, blockEnd, succ1, succ2, preds = buildBlocks(proto)
	local captured = collectCaptured1(module, proto)

	local bUse = table_create(blockCount, 0)
	local bDef = table_create(blockCount, 0)
	local liveIn = table_create(blockCount, 0)
	local lastOut = table_create(blockCount, -1)
	local queue = table_create(blockCount, 0)
	local queued = table_create(blockCount, false)
	local dirtyBlock: { [number]: boolean } = {}
	for b = 1, blockCount do
		dirtyBlock[b] = true
	end

	for round = 1, 16 do
		local prevCaptured = captured
		if blockCount > 1 then
			for b in dirtyBlock do
				local u, d = 0, 0
				for pc = blockEnd[b], blockStart[b], -1 do
					local iu, id = insnMasks1(module, maxstack, code[pc])
					u = bit32_bor(bit32_band(u, bit32_bnot(id)), iu)
					d = bit32_bor(d, id)
				end
				bUse[b] = u
				bDef[b] = d
			end

			for b = 1, blockCount do
				liveIn[b] = 0
				queue[b] = b
				queued[b] = true
			end
			local top = blockCount
			while top > 0 do
				local b = queue[top]
				top -= 1
				queued[b] = false
				local out = captured
				local s1 = succ1[b]
				if s1 ~= 0 then out = bit32_bor(out, liveIn[s1]) end
				local s2 = succ2[b]
				if s2 ~= 0 then out = bit32_bor(out, liveIn[s2]) end
				local nextIn = bit32_bor(bit32_band(out, bit32_bnot(bDef[b])), bUse[b])
				if nextIn ~= liveIn[b] then
					liveIn[b] = nextIn
					for _, p in preds[b] do
						if not queued[p] then
							queued[p] = true
							top += 1
							queue[top] = p
						end
					end
				end
			end
		end

		local removed = false
		local closureRemoved = false
		local nextDirty: { [number]: boolean } = {}
		for b = 1, blockCount do
			local live = captured
			local s1 = succ1[b]
			if s1 ~= 0 then live = bit32_bor(live, liveIn[s1]) end
			local s2 = succ2[b]
			if s2 ~= 0 then live = bit32_bor(live, liveIn[s2]) end

			if not dirtyBlock[b] and live == lastOut[b] then
				continue
			end
			lastOut[b] = live

			local bStart = blockStart[b]
			local nextPc = 0
			local nextLive = 0
			local blockChanged = false
			local pendingMove: { [number]: number } = {}
			local pendingTouched: { [number]: number } = {}
			local function noteTouched(mask: number)
				for t, touched in pendingTouched do
					pendingTouched[t] = bit32_bor(touched, mask)
				end
			end

			for pc = blockEnd[b], bStart, -1 do
				local insn = code[pc]
				local op = insn.op
				if op == "nop" then continue end

				local movePc = if insn.a ~= nil then pendingMove[insn.a] else nil
				if movePc ~= nil and (code[movePc].op ~= "move" or code[movePc].b ~= insn.a or code[movePc].a == nil) then
					pendingMove[insn.a :: number] = nil
					pendingTouched[insn.a :: number] = nil
					movePc = nil
				end
				if movePc ~= nil and DeadStore.gapRetarget and RETARGETABLE[op] and movePc ~= nextPc then
					local consumer = code[movePc]
					local source, destination = insn.a :: number, consumer.a :: number
					local both = bit32_bor(bit1(source, maxstack), bit1(destination, maxstack))
					if bit32_band(pendingTouched[source], both) == 0 and bit32_band(captured, both) == 0
						and not (op == "addnum" and hasMatchingMulnumkBefore(code, bStart, pc, insn)) then
						insn.a = destination
						rewriteNop(consumer)
						pendingMove[source] = nil
						pendingTouched[source] = nil
						local iu, id = insnMasks1(module, maxstack, insn)
						noteTouched(bit32_bor(iu, id))
						nextPc = pc
						nextLive = live
						live = bit32_bor(bit32_band(live, bit32_bnot(id)), iu, captured)
						blockChanged = true
						removed = true
						continue
					end
				end

				if op == "mulnumk" and nextPc ~= 0 then
					local sum = code[nextPc]
					local temporary = insn.a
					local destination = sum.a
					if sum.op == "addnum" and temporary ~= nil and destination ~= nil
						and destination ~= temporary
						and ((sum.b == destination and sum.c == temporary)
							or (sum.c == destination and sum.b == temporary))
						and bit32_band(nextLive, bit1(temporary, maxstack)) == 0 then
						insn.op = "muladdnumk"
						insn.a = destination
						rewriteNop(sum)
						local iu, id = insnMasks1(module, maxstack, insn)
						noteTouched(bit32_bor(iu, id))
						live = bit32_bor(bit32_band(nextLive, bit32_bnot(id)), iu, captured)
						nextPc = pc
						blockChanged = true
						removed = true
						continue
					end
				end

				if RETARGETABLE[op] and nextPc ~= 0 then
					local consumer = code[nextPc]
					local source = insn.a
					local destination = consumer.a
					if consumer.op == "move" and source ~= nil and consumer.b == source
						and destination ~= nil and destination ~= source
						and bit32_band(nextLive, bit1(source, maxstack)) == 0
						and not (op == "addnum" and hasMatchingMulnumkBefore(code, bStart, pc, insn)) then
						insn.a = destination
						rewriteNop(consumer)
						local iu, id = insnMasks1(module, maxstack, insn)
						noteTouched(bit32_bor(iu, id))
						live = bit32_bor(bit32_band(nextLive, bit32_bnot(id)), iu, captured)
						nextPc = pc
						blockChanged = true
						removed = true
						continue
					end
				end

				local iu, id = insnMasks1(module, maxstack, insn)
				if REMOVABLE[op] and id ~= 0 and bit32_band(id, live) == 0 then
					if op == "closure" then closureRemoved = true end
					rewriteNop(insn)
					blockChanged = true
					removed = true
					continue
				end

				noteTouched(bit32_bor(iu, id))
				if op == "move" and insn.a ~= nil and insn.b ~= nil and insn.a ~= insn.b
					and bit32_band(live, bit1(insn.b, maxstack)) == 0 then
					pendingMove[insn.b] = pc
					pendingTouched[insn.b] = 0
				end
				if insn.a ~= nil and pendingMove[insn.a] ~= nil and pendingMove[insn.a] ~= pc and bit32_band(id, bit1(insn.a, maxstack)) ~= 0 then
					pendingMove[insn.a] = nil
					pendingTouched[insn.a] = nil
				end

				nextPc = pc
				nextLive = live
				live = bit32_bor(bit32_band(live, bit32_bnot(id)), iu, captured)
			end

			if blockChanged then
				nextDirty[b] = true
			end
		end

		if not removed then break end
		dirtyBlock = nextDirty
		if closureRemoved then
			captured = collectCaptured1(module, proto)
			if captured ~= prevCaptured then
				for b = 1, blockCount do
					lastOut[b] = -1
				end
			end
		end
	end
end

local function setBitBuf(buf: buffer, rowBase: number, maxstack: number, reg: number?)
	if reg == nil or reg < 0 or reg >= maxstack then return end
	local at = rowBase + math_floor(reg / 32) * 4
	buffer_writeu32(buf, at, bit32_bor(buffer_readu32(buf, at), bit32_lshift(1, reg % 32)))
end

local function setRangeBuf(buf: buffer, rowBase: number, maxstack: number, first: number?, last: number?)
	if first == nil or last == nil then return end
	local lo = if first < 0 then 0 else first
	local hi = if last >= maxstack then maxstack - 1 else last
	if lo > hi then return end
	local firstWord = math_floor(lo / 32)
	local lastWord = math_floor(hi / 32)
	for w = firstWord, lastWord do
		local low = if w == firstWord then lo % 32 else 0
		local high = if w == lastWord then hi % 32 else 31
		local mask = if low == 0 and high == 31 then 0xffffffff else bit32_lshift(bit32_lshift(1, high - low + 1) - 1, low)
		local at = rowBase + w * 4
		buffer_writeu32(buf, at, bit32_bor(buffer_readu32(buf, at), mask))
	end
end

local function writeInsnMasksBuf(module: Module, maxstack: number, stride: number, insn: Insn, uBuf: buffer, dBuf: buffer, rowBase: number)
	buffer_fill(uBuf, rowBase, 0, stride)
	buffer_fill(dBuf, rowBase, 0, stride)
	local op = insn.op
	if op == "nop" or op == "jump" then return end
	local a, b, c = insn.a, insn.b, insn.c
	if DEF_A_ONLY[op] then
		setBitBuf(dBuf, rowBase, maxstack, a)
	elseif USE_B_DEF_A[op] then
		setBitBuf(uBuf, rowBase, maxstack, b)
		setBitBuf(dBuf, rowBase, maxstack, a)
	elseif USE_BC_DEF_A[op] then
		setBitBuf(uBuf, rowBase, maxstack, b)
		setBitBuf(uBuf, rowBase, maxstack, c)
		setBitBuf(dBuf, rowBase, maxstack, a)
	elseif USE_A_ONLY[op] then
		setBitBuf(uBuf, rowBase, maxstack, a)
	elseif USE_BC_ONLY[op] then
		setBitBuf(uBuf, rowBase, maxstack, b)
		setBitBuf(uBuf, rowBase, maxstack, c)
	elseif USE_B_ONLY[op] then
		setBitBuf(uBuf, rowBase, maxstack, b)
	elseif op == "settablek" or op == "settablen" then
		setBitBuf(uBuf, rowBase, maxstack, a)
		setBitBuf(uBuf, rowBase, maxstack, b)
	elseif op == "settable" then
		setBitBuf(uBuf, rowBase, maxstack, a)
		setBitBuf(uBuf, rowBase, maxstack, b)
		setBitBuf(uBuf, rowBase, maxstack, c)
	elseif op == "call" or op == "callinternal" or op == "callself" or NATIVE_ARGS[op] ~= nil then
		local args = NATIVE_ARGS[op]
		if args ~= nil then
			setRangeBuf(uBuf, rowBase, maxstack, a, (a :: number) + args)
		else
			local firstUse = if op == "callself" then (a :: number) + 1 else a
			setRangeBuf(uBuf, rowBase, maxstack, firstUse, if b == 0 then maxstack - 1 else (a :: number) + (b :: number) - 1)
		end
		if c == 0 then
			setRangeBuf(dBuf, rowBase, maxstack, a, maxstack - 1)
		elseif (c :: number) > 1 then
			setRangeBuf(dBuf, rowBase, maxstack, a, (a :: number) + (c :: number) - 2)
		end
	elseif op == "tailcall" or op == "tailself" then
		local firstUse = if op == "tailself" then (a :: number) + 1 else a
		setRangeBuf(uBuf, rowBase, maxstack, firstUse, if b == 0 then maxstack - 1 else (a :: number) + (b :: number) - 1)
	elseif op == "return" then
		setRangeBuf(uBuf, rowBase, maxstack, a, if b == 0 then maxstack - 1 else (a :: number) + (b :: number) - 2)
	elseif op == "muladdnumk" then
		setBitBuf(uBuf, rowBase, maxstack, a)
		setBitBuf(uBuf, rowBase, maxstack, b)
		setBitBuf(dBuf, rowBase, maxstack, a)
	elseif op == "subrk" or op == "divrk" then
		setBitBuf(uBuf, rowBase, maxstack, c)
		setBitBuf(dBuf, rowBase, maxstack, a)
	elseif op == "self" then
		setBitBuf(uBuf, rowBase, maxstack, b)
		setRangeBuf(dBuf, rowBase, maxstack, a, (a :: number) + 1)
	elseif op == "setlist" then
		setBitBuf(uBuf, rowBase, maxstack, a)
		setRangeBuf(uBuf, rowBase, maxstack, b, if c == 0 then maxstack - 1 else (b :: number) + (c :: number) - 2)
	elseif op == "concat" then
		setRangeBuf(uBuf, rowBase, maxstack, b, c)
		setBitBuf(dBuf, rowBase, maxstack, a)
	elseif op == "closure" then
		setBitBuf(dBuf, rowBase, maxstack, a)
		if c ~= nil then
			local child = module.protos[c + 1]
			if child ~= nil then
				for _, desc in child.upvals do
					if desc.kind == "local" then
						setBitBuf(uBuf, rowBase, maxstack, desc.index)
					end
				end
			end
		end
	elseif op == "closeupvals" then
		setRangeBuf(uBuf, rowBase, maxstack, a, maxstack - 1)
	elseif op == "newvararg" then
		setRangeBuf(dBuf, rowBase, maxstack, a, if b == 0 then maxstack - 1 else (a :: number) + (b :: number) - 2)
	elseif op == "forprep" then
		setRangeBuf(uBuf, rowBase, maxstack, a, (a :: number) + 2)
		setRangeBuf(dBuf, rowBase, maxstack, a, (a :: number) + 2)
	elseif op == "forprep1" then
		setRangeBuf(uBuf, rowBase, maxstack, a, (a :: number) + 1)
		setRangeBuf(dBuf, rowBase, maxstack, a, (a :: number) + 1)
	elseif op == "forloop" then
		setRangeBuf(uBuf, rowBase, maxstack, a, (a :: number) + 2)
	elseif op == "forloop1" then
		setRangeBuf(uBuf, rowBase, maxstack, a, (a :: number) + 1)
	elseif op == "forgprep" or op == "forgloop" or op == "forgloop1" or op == "forgloop2" then
		setRangeBuf(uBuf, rowBase, maxstack, a, (a :: number) + 2)
	elseif op == "getupval_move" then
		setBitBuf(uBuf, rowBase, maxstack, insn.aux)
		setBitBuf(dBuf, rowBase, maxstack, a)
		setBitBuf(dBuf, rowBase, maxstack, c)
	elseif op == "getupval_move2" then
		setBitBuf(uBuf, rowBase, maxstack, c)
		setBitBuf(uBuf, rowBase, maxstack, insn.aux)
		setRangeBuf(dBuf, rowBase, maxstack, a, (a :: number) + 2)
	elseif op == "getupval_move_load" then
		setBitBuf(uBuf, rowBase, maxstack, c)
		setRangeBuf(dBuf, rowBase, maxstack, a, (a :: number) + 2)
	elseif op == "move2" then
		setBitBuf(uBuf, rowBase, maxstack, b)
		setBitBuf(uBuf, rowBase, maxstack, insn.aux)
		setBitBuf(dBuf, rowBase, maxstack, a)
		setBitBuf(dBuf, rowBase, maxstack, c)
	elseif op == "move3" then
		setBitBuf(uBuf, rowBase, maxstack, b)
		setBitBuf(uBuf, rowBase, maxstack, c)
		setBitBuf(uBuf, rowBase, maxstack, insn.aux)
		setRangeBuf(dBuf, rowBase, maxstack, a, (a :: number) + 2)
	elseif op == "loadv2" then
		setBitBuf(dBuf, rowBase, maxstack, a)
		setBitBuf(dBuf, rowBase, maxstack, c)
	elseif op == "gettable2" or op == "muladd" or op == "mulsub" or op == "add3" or op == "mul3"
		or op == "add_gettable" or op == "mul_gettable" or op == "add_gettable2" then
		setBitBuf(uBuf, rowBase, maxstack, b)
		setBitBuf(uBuf, rowBase, maxstack, c)
		setBitBuf(uBuf, rowBase, maxstack, insn.aux)
		setBitBuf(dBuf, rowBase, maxstack, a)
	elseif op == "muladdk" or op == "add_gettablek" or op == "addk_gettable" or op == "fastcall2" then
		setBitBuf(uBuf, rowBase, maxstack, b)
		setBitBuf(uBuf, rowBase, maxstack, c)
		setBitBuf(dBuf, rowBase, maxstack, a)
	elseif op == "gettablek2" or op == "gettablen2" or op == "mulk_addk" or op == "addk_jump"
		or op == "fastcall1" or op == "fastcall2k" then
		setBitBuf(uBuf, rowBase, maxstack, b)
		setBitBuf(dBuf, rowBase, maxstack, a)
	elseif op == "gettablek_pair" then
		setBitBuf(uBuf, rowBase, maxstack, b)
		setRangeBuf(dBuf, rowBase, maxstack, a, (a :: number) + 1)
	elseif op == "subk_move" then
		setBitBuf(uBuf, rowBase, maxstack, b)
		setBitBuf(uBuf, rowBase, maxstack, c)
		setRangeBuf(dBuf, rowBase, maxstack, a, (a :: number) + 1)
	elseif op == "add_settablek" or op == "gettable_settable"
		or op == "mul_settable" or op == "sub_settable" or op == "mulsub_settable" then
		setBitBuf(uBuf, rowBase, maxstack, a)
		setBitBuf(uBuf, rowBase, maxstack, b)
		setBitBuf(uBuf, rowBase, maxstack, c)
		setBitBuf(uBuf, rowBase, maxstack, insn.aux)
	elseif op == "gettable_jlt" then
		setBitBuf(uBuf, rowBase, maxstack, a)
		setBitBuf(uBuf, rowBase, maxstack, b)
		setBitBuf(uBuf, rowBase, maxstack, c)
	elseif op == "gettable_jeqk" or op == "fastcall_void2" then
		setBitBuf(uBuf, rowBase, maxstack, a)
		setBitBuf(uBuf, rowBase, maxstack, b)
	elseif op == "fastcall_void3" then
		setRangeBuf(uBuf, rowBase, maxstack, a, (a :: number) + 2)
	elseif op == "fastcall3" then
		local rc = insn.aux or 1
		setRangeBuf(uBuf, rowBase, maxstack, b, (b :: number) + 2)
		setRangeBuf(dBuf, rowBase, maxstack, a, (a :: number) + rc - 1)
	elseif op == "getimport_call1" then
		setBitBuf(uBuf, rowBase, maxstack, c)
		setBitBuf(dBuf, rowBase, maxstack, a)
	elseif op == "getimport_call2" then
		setRangeBuf(uBuf, rowBase, maxstack, (a :: number) + 1, (a :: number) + 2)
		setBitBuf(dBuf, rowBase, maxstack, a)
	end
end

local function collectCapturedBuf(module: Module, proto: Proto, captured: buffer, stride: number)
	buffer_fill(captured, 0, 0, stride)
	local maxstack = proto.maxstack
	for _, insn in proto.code do
		if insn.op == "closure" and insn.c ~= nil then
			local child = module.protos[insn.c + 1]
			if child ~= nil then
				for _, desc in child.upvals do
					if desc.kind == "local" then
						setBitBuf(captured, 0, maxstack, desc.index)
					end
				end
			end
		end
	end
end

local function hasBitBuf(buf: buffer, reg: number): boolean
	return bit32_band(buffer_readu32(buf, math_floor(reg / 32) * 4), bit32_lshift(1, reg % 32)) ~= 0
end

local function optimizeWide(module: Module, proto: Proto)
	local code = proto.code
	local maxstack = proto.maxstack
	local words = math_ceil(maxstack / 32)
	local stride = words * 4
	local blockCount, blockStart, blockEnd, succ1, succ2, preds = buildBlocks(proto)

	local captured = buffer_create(stride)
	collectCapturedBuf(module, proto, captured, stride)

	local bUse = buffer_create(blockCount * stride)
	local bDef = buffer_create(blockCount * stride)
	local liveIn = buffer_create(blockCount * stride)
	local lastOut = buffer_create(blockCount * stride)
	local hasLastOut = table_create(blockCount, false)
	local insnU = buffer_create(stride)
	local insnD = buffer_create(stride)
	local liveBuf = buffer_create(stride)
	local nextLiveBuf = buffer_create(stride)

	local queue = table_create(blockCount, 0)
	local queued = table_create(blockCount, false)
	local dirtyBlock: { [number]: boolean } = {}
	for b = 1, blockCount do
		dirtyBlock[b] = true
	end

	for round = 1, 16 do
		if blockCount > 1 then
			for b in dirtyBlock do
				local base = (b - 1) * stride
				buffer_fill(bUse, base, 0, stride)
				buffer_fill(bDef, base, 0, stride)
				for pc = blockEnd[b], blockStart[b], -1 do
					writeInsnMasksBuf(module, maxstack, stride, code[pc], insnU, insnD, 0)
					for w = 0, stride - 4, 4 do
						local iu = buffer_readu32(insnU, w)
						local id = buffer_readu32(insnD, w)
						local at = base + w
						buffer_writeu32(bUse, at, bit32_bor(bit32_band(buffer_readu32(bUse, at), bit32_bnot(id)), iu))
						buffer_writeu32(bDef, at, bit32_bor(buffer_readu32(bDef, at), id))
					end
				end
			end

			buffer_fill(liveIn, 0, 0, blockCount * stride)
			for b = 1, blockCount do
				queue[b] = b
				queued[b] = true
			end
			local top = blockCount
			while top > 0 do
				local b = queue[top]
				top -= 1
				queued[b] = false
				local changed = false
				local base = (b - 1) * stride
				local s1 = succ1[b]
				local s2 = succ2[b]
				local s1Base = if s1 ~= 0 then (s1 - 1) * stride else -1
				local s2Base = if s2 ~= 0 then (s2 - 1) * stride else -1
				for w = 0, stride - 4, 4 do
					local out = buffer_readu32(captured, w)
					if s1Base >= 0 then out = bit32_bor(out, buffer_readu32(liveIn, s1Base + w)) end
					if s2Base >= 0 then out = bit32_bor(out, buffer_readu32(liveIn, s2Base + w)) end
					local at = base + w
					local nextIn = bit32_bor(bit32_band(out, bit32_bnot(buffer_readu32(bDef, at))), buffer_readu32(bUse, at))
					if nextIn ~= buffer_readu32(liveIn, at) then
						buffer_writeu32(liveIn, at, nextIn)
						changed = true
					end
				end
				if changed then
					for _, p in preds[b] do
						if not queued[p] then
							queued[p] = true
							top += 1
							queue[top] = p
						end
					end
				end
			end
		end

		local removed = false
		local closureRemoved = false
		local nextDirty: { [number]: boolean } = {}
		for b = 1, blockCount do
			local base = (b - 1) * stride
			local s1 = succ1[b]
			local s2 = succ2[b]
			local s1Base = if s1 ~= 0 then (s1 - 1) * stride else -1
			local s2Base = if s2 ~= 0 then (s2 - 1) * stride else -1
			local outChanged = not hasLastOut[b] or dirtyBlock[b] == true
			for w = 0, stride - 4, 4 do
				local out = buffer_readu32(captured, w)
				if s1Base >= 0 then out = bit32_bor(out, buffer_readu32(liveIn, s1Base + w)) end
				if s2Base >= 0 then out = bit32_bor(out, buffer_readu32(liveIn, s2Base + w)) end
				buffer_writeu32(liveBuf, w, out)
				if not outChanged and out ~= buffer_readu32(lastOut, base + w) then
					outChanged = true
				end
			end
			if not outChanged then
				continue
			end
			buffer_copy(lastOut, base, liveBuf, 0, stride)
			hasLastOut[b] = true

			local bStart = blockStart[b]
			local nextPc = 0
			local blockChanged = false

			for pc = blockEnd[b], bStart, -1 do
				local insn = code[pc]
				local op = insn.op
				if op == "nop" then continue end

				if op == "mulnumk" and nextPc ~= 0 then
					local sum = code[nextPc]
					local temporary = insn.a
					local destination = sum.a
					if sum.op == "addnum" and temporary ~= nil and destination ~= nil
						and destination ~= temporary
						and ((sum.b == destination and sum.c == temporary)
							or (sum.c == destination and sum.b == temporary))
						and not hasBitBuf(nextLiveBuf, temporary) then
						insn.op = "muladdnumk"
						insn.a = destination
						rewriteNop(sum)
						writeInsnMasksBuf(module, maxstack, stride, insn, insnU, insnD, 0)
						for w = 0, stride - 4, 4 do
							local nl = buffer_readu32(nextLiveBuf, w)
							buffer_writeu32(liveBuf, w, bit32_bor(
								bit32_band(nl, bit32_bnot(buffer_readu32(insnD, w))),
								buffer_readu32(insnU, w),
								buffer_readu32(captured, w)
							))
						end
						nextPc = pc
						blockChanged = true
						removed = true
						continue
					end
				end

				if RETARGETABLE[op] and nextPc ~= 0 then
					local consumer = code[nextPc]
					local source = insn.a
					local destination = consumer.a
					if consumer.op == "move" and source ~= nil and consumer.b == source
						and destination ~= nil and destination ~= source
						and not hasBitBuf(nextLiveBuf, source)
						and not (op == "addnum" and hasMatchingMulnumkBefore(code, bStart, pc, insn)) then
						insn.a = destination
						rewriteNop(consumer)
						writeInsnMasksBuf(module, maxstack, stride, insn, insnU, insnD, 0)
						for w = 0, stride - 4, 4 do
							local nl = buffer_readu32(nextLiveBuf, w)
							buffer_writeu32(liveBuf, w, bit32_bor(
								bit32_band(nl, bit32_bnot(buffer_readu32(insnD, w))),
								buffer_readu32(insnU, w),
								buffer_readu32(captured, w)
							))
						end
						nextPc = pc
						blockChanged = true
						removed = true
						continue
					end
				end

				writeInsnMasksBuf(module, maxstack, stride, insn, insnU, insnD, 0)
				if REMOVABLE[op] then
					local hasDef = false
					local anyLive = false
					for w = 0, stride - 4, 4 do
						local d = buffer_readu32(insnD, w)
						if d ~= 0 then
							hasDef = true
							if bit32_band(d, buffer_readu32(liveBuf, w)) ~= 0 then
								anyLive = true
								break
							end
						end
					end
					if hasDef and not anyLive then
						if op == "closure" then closureRemoved = true end
						rewriteNop(insn)
						blockChanged = true
						removed = true
						continue
					end
				end

				nextPc = pc
				buffer_copy(nextLiveBuf, 0, liveBuf, 0, stride)
				for w = 0, stride - 4, 4 do
					local l = buffer_readu32(liveBuf, w)
					buffer_writeu32(liveBuf, w, bit32_bor(
						bit32_band(l, bit32_bnot(buffer_readu32(insnD, w))),
						buffer_readu32(insnU, w),
						buffer_readu32(captured, w)
					))
				end
			end

			if blockChanged then
				nextDirty[b] = true
			end
		end

		if not removed then break end
		dirtyBlock = nextDirty
		if closureRemoved then
			collectCapturedBuf(module, proto, captured, stride)
			for b = 1, blockCount do
				hasLastOut[b] = false
			end
		end
	end
end

export type Liveness = {
	blockCount: number,
	blockStart: { number },
	blockEnd: { number },
	isLiveAfter: (pc: number, reg: number) -> boolean,
	isCaptured: (reg: number) -> boolean,
}

function DeadStore.analyzeLiveness(module: Module, proto: Proto): Liveness
	local code = proto.code
	local count = #code
	local maxstack = proto.maxstack
	local blockCount, blockStart, blockEnd, succ1, succ2, preds = buildBlocks(proto)

	if maxstack <= 32 then
		local captured = collectCaptured1(module, proto)
		local bUse = table_create(blockCount, 0)
		local bDef = table_create(blockCount, 0)
		local liveIn = table_create(blockCount, 0)
		if blockCount > 1 then
			for b = 1, blockCount do
				local u, d = 0, 0
				for pc = blockEnd[b], blockStart[b], -1 do
					local iu, id = insnMasks1(module, maxstack, code[pc])
					u = bit32_bor(bit32_band(u, bit32_bnot(id)), iu)
					d = bit32_bor(d, id)
				end
				bUse[b] = u
				bDef[b] = d
			end
			local queue = table_create(blockCount, 0)
			local queued = table_create(blockCount, true)
			for b = 1, blockCount do queue[b] = b end
			local top = blockCount
			while top > 0 do
				local b = queue[top]
				top -= 1
				queued[b] = false
				local out = captured
				local s1 = succ1[b]
				if s1 ~= 0 then out = bit32_bor(out, liveIn[s1]) end
				local s2 = succ2[b]
				if s2 ~= 0 then out = bit32_bor(out, liveIn[s2]) end
				local nextIn = bit32_bor(bit32_band(out, bit32_bnot(bDef[b])), bUse[b])
				if nextIn ~= liveIn[b] then
					liveIn[b] = nextIn
					for _, p in preds[b] do
						if not queued[p] then
							queued[p] = true
							top += 1
							queue[top] = p
						end
					end
				end
			end
		end

		local liveAfter = table_create(count, 0)
		for b = 1, blockCount do
			local live = captured
			local s1 = succ1[b]
			if s1 ~= 0 then live = bit32_bor(live, liveIn[s1]) end
			local s2 = succ2[b]
			if s2 ~= 0 then live = bit32_bor(live, liveIn[s2]) end
			for pc = blockEnd[b], blockStart[b], -1 do
				liveAfter[pc] = live
				local insn = code[pc]
				if insn.op ~= "nop" then
					local iu, id = insnMasks1(module, maxstack, insn)
					live = bit32_bor(bit32_band(live, bit32_bnot(id)), iu, captured)
				end
			end
		end

		return {
			blockCount = blockCount,
			blockStart = blockStart,
			blockEnd = blockEnd,
			isLiveAfter = function(pc: number, reg: number): boolean
				return bit32_band(liveAfter[pc], bit1(reg, maxstack)) ~= 0
			end,
			isCaptured = function(reg: number): boolean
				return bit32_band(captured, bit1(reg, maxstack)) ~= 0
			end,
		}
	else
		local words = (maxstack + 31) // 32
		local stride = words * 4
		local captured = buffer_create(stride)
		collectCapturedBuf(module, proto, captured, stride)
		local bUse = buffer_create(blockCount * stride)
		local bDef = buffer_create(blockCount * stride)
		local liveIn = buffer_create(blockCount * stride)
		local insnU = buffer_create(stride)
		local insnD = buffer_create(stride)
		local liveBuf = buffer_create(stride)

		if blockCount > 1 then
			for b = 1, blockCount do
				local bo = (b - 1) * stride
				for pc = blockEnd[b], blockStart[b], -1 do
					writeInsnMasksBuf(module, maxstack, stride, code[pc], insnU, insnD, 0)
					for w = 0, stride - 4, 4 do
						local iu = buffer_readu32(insnU, w)
						local id = buffer_readu32(insnD, w)
						local u = buffer_readu32(bUse, bo + w)
						local d = buffer_readu32(bDef, bo + w)
						buffer_writeu32(bUse, bo + w, bit32_bor(bit32_band(u, bit32_bnot(id)), iu))
						buffer_writeu32(bDef, bo + w, bit32_bor(d, id))
					end
				end
			end
			local queue = table_create(blockCount, 0)
			local queued = table_create(blockCount, true)
			for b = 1, blockCount do queue[b] = b end
			local top = blockCount
			while top > 0 do
				local b = queue[top]
				top -= 1
				queued[b] = false
				local bo = (b - 1) * stride
				local s1 = succ1[b]
				local s2 = succ2[b]
				local s1o = (s1 - 1) * stride
				local s2o = (s2 - 1) * stride
				local changed = false
				for w = 0, stride - 4, 4 do
					local out = buffer_readu32(captured, w)
					if s1 ~= 0 then out = bit32_bor(out, buffer_readu32(liveIn, s1o + w)) end
					if s2 ~= 0 then out = bit32_bor(out, buffer_readu32(liveIn, s2o + w)) end
					local nextIn = bit32_bor(
						bit32_band(out, bit32_bnot(buffer_readu32(bDef, bo + w))),
						buffer_readu32(bUse, bo + w)
					)
					if nextIn ~= buffer_readu32(liveIn, bo + w) then
						buffer_writeu32(liveIn, bo + w, nextIn)
						changed = true
					end
				end
				if changed then
					for _, p in preds[b] do
						if not queued[p] then
							queued[p] = true
							top += 1
							queue[top] = p
						end
					end
				end
			end
		end

		local liveAfter = buffer_create(count * stride)
		for b = 1, blockCount do
			local s1 = succ1[b]
			local s2 = succ2[b]
			local s1o = (s1 - 1) * stride
			local s2o = (s2 - 1) * stride
			for w = 0, stride - 4, 4 do
				local l = buffer_readu32(captured, w)
				if s1 ~= 0 then l = bit32_bor(l, buffer_readu32(liveIn, s1o + w)) end
				if s2 ~= 0 then l = bit32_bor(l, buffer_readu32(liveIn, s2o + w)) end
				buffer_writeu32(liveBuf, w, l)
			end
			for pc = blockEnd[b], blockStart[b], -1 do
				buffer_copy(liveAfter, (pc - 1) * stride, liveBuf, 0, stride)
				local insn = code[pc]
				if insn.op ~= "nop" then
					writeInsnMasksBuf(module, maxstack, stride, insn, insnU, insnD, 0)
					for w = 0, stride - 4, 4 do
						local l = buffer_readu32(liveBuf, w)
						buffer_writeu32(liveBuf, w, bit32_bor(
							bit32_band(l, bit32_bnot(buffer_readu32(insnD, w))),
							buffer_readu32(insnU, w),
							buffer_readu32(captured, w)
						))
					end
				end
			end
		end

		return {
			blockCount = blockCount,
			blockStart = blockStart,
			blockEnd = blockEnd,
			isLiveAfter = function(pc: number, reg: number): boolean
				if reg < 0 or reg >= maxstack then return false end
				local w = bit32_rshift(reg, 5) * 4
				local bit = bit32_lshift(1, bit32_band(reg, 31))
				return bit32_band(buffer_readu32(liveAfter, (pc - 1) * stride + w), bit) ~= 0
			end,
			isCaptured = function(reg: number): boolean
				return hasBitBuf(captured, reg)
			end,
		}
	end
end

function DeadStore.optimize(module: Module, proto: Proto)
	if #proto.code == 0 or proto.maxstack == 0 then return end
	if proto.maxstack <= 32 then
		optimizeSmall(module, proto)
	else
		optimizeWide(module, proto)
	end
end

return DeadStore
