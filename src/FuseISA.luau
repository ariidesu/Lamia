--!strict
--!native

local IR = require("./IR")
local Constants = require("./Constants")
local DeadStore = require("./DeadStore")
local ConstantPool = require("./ConstantPool")

local bit32_btest = bit32.btest
local math_max = math.max
local math_min = math.min
local table_sort = table.sort

type Module = IR.Module
type Proto = IR.Proto
type Insn = IR.Insn

local FuseISA = {}

local PURE_NO_RAISE: { [string]: boolean } = {
	move = true,
	loadnil = true,
	loadbool = true,
	loadn = true,
	loadk = true,
	getupval = true,
	["not"] = true,
	addnum = true, subnum = true, mulnum = true, divnum = true, idivnum = true, modnum = true, pownum = true,
	addnumk = true, subnumk = true, mulnumk = true, divnumk = true, idivnumk = true, modnumk = true, pownumk = true,
	eqnum = true, nenum = true, ltnum = true, lenum = true, gtnum = true, genum = true,
	muladdnumk = true,
}

local PURE_READS_B: { [string]: boolean } = {
	move = true, ["not"] = true,
	addnum = true, subnum = true, mulnum = true, divnum = true, idivnum = true, modnum = true, pownum = true,
	addnumk = true, subnumk = true, mulnumk = true, divnumk = true, idivnumk = true, modnumk = true, pownumk = true,
	eqnum = true, nenum = true, ltnum = true, lenum = true, gtnum = true, genum = true,
	muladdnumk = true,
}

local PURE_READS_C: { [string]: boolean } = {
	addnum = true, subnum = true, mulnum = true, divnum = true, idivnum = true, modnum = true, pownum = true,
	eqnum = true, nenum = true, ltnum = true, lenum = true, gtnum = true, genum = true,
}

local function pureReadsReg(insn: Insn, r: number): boolean
	local op = insn.op
	if op == "muladdnumk" and insn.a == r then return true end
	if PURE_READS_B[op] and insn.b == r then return true end
	if PURE_READS_C[op] and insn.c == r then return true end
	return false
end

local function rewriteNop(insn: Insn)
	insn.op = "nop"
	insn.a = nil
	insn.b = nil
	insn.c = nil
	insn.aux = nil
	insn.target = nil
	insn._tref = nil
end

local function loadConstIndex(insn: Insn, pool: ConstantPool.Pool): number?
	local op = insn.op
	if op == "loadk" then
		return insn.aux :: number
	elseif op == "loadn" then
		return ConstantPool.intern(pool, insn.c :: number)
	elseif op == "loadbool" then
		return ConstantPool.intern(pool, (insn.b :: number) ~= 0)
	end
	return nil
end

local function collectLive(code: { Insn }, list: { number }): { number }
	local out: { number } = {}
	for _, pc in list do
		if code[pc].op ~= "nop" then
			out[#out + 1] = pc
		end
	end
	return out
end

function FuseISA.optimize(module: Module, proto: Proto, pool: ConstantPool.Pool?)
	local code = proto.code
	if #code < 2 or proto.maxstack == 0 then
		return
	end

	local cpool = pool or ConstantPool.new(module.constants)
	local liveness = DeadStore.analyzeLiveness(module, proto)
	local isLiveAfter = liveness.isLiveAfter
	local isCaptured = liveness.isCaptured
	local blockStart = liveness.blockStart
	local blockEnd = liveness.blockEnd

	-- Tracks last original pc merged into each fused op so liveness is queried at group exit.
	local endPc: { [number]: number } = {}

	for b = 1, liveness.blockCount do
		local real: { number } = {}
		for pc = blockStart[b], blockEnd[b] do
			if code[pc].op ~= "nop" then
				real[#real + 1] = pc
				endPc[pc] = pc
			end
		end
		local n = #real
		if n < 2 then
			continue
		end

		for k = 1, n - 1 do
			local pc1 = real[k]
			local i1 = code[pc1]
			if i1.op ~= "getimport" then
				continue
			end
			local base = i1.a :: number
			local k1 = i1.b :: number
			local k2 = i1.aux :: number
			local limit = math_min(n, k + 6)
			for callK = k + 1, limit do
				local callPc = real[callK]
				local ic = code[callPc]
				local cop = ic.op
				if cop == "nop" then
					continue
				end
				if (cop == "callnative1" or cop == "callnative2") and ic.a == base then
					local want = ic.c :: number
					local okResult = want == 2 or (want == 1 and not isLiveAfter(callPc, base) and not isCaptured(base))
					if okResult and cop == "callnative1" and ic.b == 2 then
						local arg1 = base + 1
						local absorb1: Insn? = nil
						local moveIdx1 = 0
						local writeCount1 = 0
						for m = k + 1, callK - 1 do
							local im = code[real[m]]
							if im.op ~= "nop" and im.a == base + 1 then
								writeCount1 += 1
								moveIdx1 = m
							end
						end
						if writeCount1 == 1 and code[real[moveIdx1]].op == "move"
							and not isLiveAfter(callPc, base + 1) and not isCaptured(base + 1) then
							local src1 = code[real[moveIdx1]].b :: number
							if src1 ~= base and src1 ~= base + 1 and not isCaptured(src1) then
								local safe = true
								for m = moveIdx1 + 1, callK - 1 do
									local im = code[real[m]]
									if im.op ~= "nop" and (im.a == src1 or pureReadsReg(im, base + 1)) then
										safe = false
										break
									end
								end
								if safe then
									arg1 = src1
									absorb1 = code[real[moveIdx1]]
								end
							end
						end
						if absorb1 ~= nil then
							rewriteNop(absorb1)
						end
						ic.op = "getimport_call1"
						ic.a = base
						ic.b = k1
						ic.c = arg1
						ic.aux = k2
						rewriteNop(i1)
						break
					elseif okResult and cop == "callnative2" and ic.b == 3 and k1 <= 256 and k2 <= 256 then
						ic.op = "getimport_call2"
						ic.a = base
						ic.b = k1
						ic.c = k2
						ic.aux = nil
						rewriteNop(i1)
						break
					end
					break
				end
				if not PURE_NO_RAISE[cop] or ic.a == base or pureReadsReg(ic, base) then
					break
				end
			end
		end

		local seq = collectLive(code, real)
		local m = #seq
		local idx = 1
		while idx < m do
			local pc1 = seq[idx]
			local pc2 = seq[idx + 1]
			local i1 = code[pc1]
			local i2 = code[pc2]
			local op1 = i1.op
			local op2 = i2.op
			local a1 = i1.a :: number
			local a2 = i2.a :: number
			local last2 = endPc[pc2]

			if (op1 == "mul" or op1 == "mulnum") and (op2 == "add" or op2 == "addnum" or op2 == "sub" or op2 == "subnum") then
				local b2 = i2.b :: number
				local c2 = i2.c :: number
				local dead = a1 == a2 or (not isLiveAfter(last2, a1) and not isCaptured(a1))
				if dead then
					-- Only commute non-numeric add/mul when proven numeric; metamethods may be asymmetric.
					if (op2 == "addnum" and (b2 == a1 or c2 == a1) and b2 ~= c2)
						or (op2 == "add" and c2 == a1 and b2 ~= a1) then
						local other = if b2 == a1 then c2 else b2
						if not isCaptured(other) then
							i1.op = "muladd"
							i1.a = a2
							i1.aux = other
							endPc[pc1] = last2
							rewriteNop(i2)
							idx += 2
							continue
						end
					elseif (op2 == "sub" or op2 == "subnum") and c2 == a1 and b2 ~= a1 and not isCaptured(b2) then
						i1.op = "mulsub"
						i1.a = a2
						i1.aux = b2
						endPc[pc1] = last2
						rewriteNop(i2)
						idx += 2
						continue
					end
				end
			end

			if (op1 == "mulk" or op1 == "mulnumk") and (op2 == "add" or op2 == "addnum") then
				local b2 = i2.b :: number
				local c2 = i2.c :: number
				local dead = a1 == a2 or (not isLiveAfter(last2, a1) and not isCaptured(a1))
				if dead and ((op2 == "addnum" and (b2 == a1 or c2 == a1) and b2 ~= c2)
					or (op2 == "add" and b2 == a1 and c2 ~= a1)) then
					local other = if b2 == a1 then c2 else b2
					if not isCaptured(other) then
						i1.op = "muladdk"
						i1.a = a2
						i1.aux = i1.c
						i1.c = other
						endPc[pc1] = last2
						rewriteNop(i2)
						idx += 2
						continue
					end
				end
			end

			if (op1 == "mulk" or op1 == "mulnumk") and (op2 == "addk" or op2 == "addnumk") then
				local dead = a1 == a2 or (not isLiveAfter(last2, a1) and not isCaptured(a1))
				if dead and i2.b == a1 then
					local k1 = i1.c :: number
					local k2 = i2.c :: number
					if k1 <= 256 then
						i1.op = "mulk_addk"
						i1.a = a2
						i1.c = k1
						i1.aux = k2
						endPc[pc1] = last2
						rewriteNop(i2)
						idx += 2
						continue
					end
				end
			end

			if ((op1 == "add" or op1 == "addnum") and (op2 == "add" or op2 == "addnum"))
				or ((op1 == "mul" or op1 == "mulnum") and (op2 == "mul" or op2 == "mulnum")) then
				local b2 = i2.b :: number
				local c2 = i2.c :: number
				local dead = a1 == a2 or (not isLiveAfter(last2, a1) and not isCaptured(a1))
				if dead and b2 == a1 and c2 ~= a1 and not isCaptured(c2) then
					i1.op = if op1 == "add" or op1 == "addnum" then "add3" else "mul3"
					i1.a = a2
					i1.aux = c2
					endPc[pc1] = last2
					rewriteNop(i2)
					idx += 2
					continue
				end
			end

			if op1 == "gettable" and op2 == "gettable" and i2.b == a1 then
				local k2 = i2.c :: number
				if k2 ~= a1 and not isCaptured(k2) and (a1 == a2 or (not isLiveAfter(last2, a1) and not isCaptured(a1))) then
					i1.op = "gettable2"
					i1.a = a2
					i1.aux = k2
					endPc[pc1] = last2
					rewriteNop(i2)
					idx += 2
					continue
				end
			elseif op1 == "gettablek" and op2 == "gettablek" and i2.b == a1 then
				local k1 = i1.aux :: number
				if k1 <= 256 and (a1 == a2 or (not isLiveAfter(last2, a1) and not isCaptured(a1))) then
					i1.op = "gettablek2"
					i1.a = a2
					i1.c = k1
					i1.aux = i2.aux
					endPc[pc1] = last2
					rewriteNop(i2)
					idx += 2
					continue
				end
			elseif op1 == "gettablen" and op2 == "gettablen" and i2.b == a1 then
				if a1 == a2 or (not isLiveAfter(last2, a1) and not isCaptured(a1)) then
					i1.op = "gettablen2"
					i1.a = a2
					i1.aux = i2.c
					endPc[pc1] = last2
					rewriteNop(i2)
					idx += 2
					continue
				end
			end

			if (op1 == "addk" or op1 == "addnumk") and op2 == "gettable" and i2.c == a1 and i2.b ~= a1 then
				if not isCaptured(i2.b :: number) and (a1 == a2 or (not isLiveAfter(last2, a1) and not isCaptured(a1))) then
					i1.op = "addk_gettable"
					i1.a = a2
					i1.aux = i1.c
					i1.c = i1.b
					i1.b = i2.b
					endPc[pc1] = last2
					rewriteNop(i2)
					idx += 2
					continue
				end
			end

			if op1 == "gettable" and op2 == "settable" and a2 == a1 then
				local tDst = i2.b :: number
				local kDst = i2.c :: number
				if tDst ~= a1 and kDst ~= a1 and not isCaptured(tDst) and not isCaptured(kDst)
					and not isLiveAfter(last2, a1) and not isCaptured(a1) then
					local tSrc = i1.b :: number
					local kSrc = i1.c :: number
					i1.op = "gettable_settable"
					i1.a = tDst
					i1.b = kDst
					i1.c = tSrc
					i1.aux = kSrc
					endPc[pc1] = last2
					rewriteNop(i2)
					idx += 2
					continue
				end
			end

			if op1 == "getupval" and op2 == "gettablek" and i2.b == a1 then
				local k = i2.aux :: number
				if k <= 256 and (a1 == a2 or (not isLiveAfter(last2, a1) and not isCaptured(a1))) then
					i1.op = "getupval_gettablek"
					i1.a = a2
					i1.c = k
					i1.aux = nil
					endPc[pc1] = last2
					rewriteNop(i2)
					idx += 2
					continue
				end
			elseif op1 == "getupval" and op2 == "move" and i2.b ~= a1 and a2 ~= a1 then
				i1.op = "getupval_move"
				i1.c = a2
				i1.aux = i2.b
				endPc[pc1] = last2
				rewriteNop(i2)
				idx += 2
				continue
			end

			if op1 == "gettable" and (op2 == "add" or op2 == "addnum" or op2 == "mul" or op2 == "mulnum") then
				local b2 = i2.b :: number
				local c2 = i2.c :: number
				local dead = a1 == a2 or (not isLiveAfter(last2, a1) and not isCaptured(a1))
				local canCommute = op2 == "addnum" or op2 == "mulnum"
				if dead and ((canCommute and (b2 == a1 or c2 == a1) and b2 ~= c2)
					or (not canCommute and c2 == a1 and b2 ~= a1)) then
					local other = if b2 == a1 then c2 else b2
					if not isCaptured(other) then
						local t = i1.b :: number
						local k = i1.c :: number
						i1.op = if op2 == "add" or op2 == "addnum" then "add_gettable" else "mul_gettable"
						i1.a = a2
						i1.b = other
						i1.c = t
						i1.aux = k
						endPc[pc1] = last2
						rewriteNop(i2)
						idx += 2
						continue
					end
				end
			end

			if op1 == "gettablek" and (op2 == "add" or op2 == "addnum" or op2 == "sub" or op2 == "subnum" or op2 == "mul" or op2 == "mulnum") then
				local b2 = i2.b :: number
				local c2 = i2.c :: number
				local dead = a1 == a2 or (not isLiveAfter(last2, a1) and not isCaptured(a1))
				if dead and (b2 == a1 or c2 == a1) and b2 ~= c2 then
					local t = i1.b :: number
					if (op2 == "addnum" or (op2 == "add" and c2 == a1))
						and not isCaptured(if b2 == a1 then c2 else b2) then
						i1.op = "add_gettablek"
						i1.a = a2
						i1.b = if b2 == a1 then c2 else b2
						i1.c = t
						endPc[pc1] = last2
						rewriteNop(i2)
						idx += 2
						continue
					elseif (op2 == "sub" or op2 == "subnum") and c2 == a1 and not isCaptured(b2) then
						i1.op = "sub_gettablek"
						i1.a = a2
						i1.b = b2
						i1.c = t
						endPc[pc1] = last2
						rewriteNop(i2)
						idx += 2
						continue
					elseif (op2 == "mul" or op2 == "mulnum") then
						if c2 == a1 and not isCaptured(b2) then
							i1.op = "mul_gettablek"
							i1.a = a2
							i1.b = b2
							i1.c = t
							endPc[pc1] = last2
							rewriteNop(i2)
							idx += 2
							continue
						elseif b2 == a1 and not isCaptured(c2) then
							i1.op = "gettablek_mul"
							i1.a = a2
							i1.b = t
							i1.c = c2
							endPc[pc1] = last2
							rewriteNop(i2)
							idx += 2
							continue
						end
					end
				end
			end

			if (op1 == "add" or op1 == "addnum") and op2 == "settablek" and a2 == a1 then
				local tDst = i2.b :: number
				if tDst ~= a1 and not isCaptured(tDst) and not isLiveAfter(last2, a1) and not isCaptured(a1) then
					i1.op = "add_settablek"
					i1.a = tDst
					i1.aux = i2.aux
					endPc[pc1] = last2
					rewriteNop(i2)
					idx += 2
					continue
				end
			elseif (op1 == "mul" or op1 == "mulnum" or op1 == "sub" or op1 == "subnum") and op2 == "settable" and a2 == a1 then
				local tDst = i2.b :: number
				local kDst = i2.c :: number
				if tDst ~= a1 and kDst ~= a1 and not isCaptured(tDst) and not isCaptured(kDst)
					and not isLiveAfter(last2, a1) and not isCaptured(a1) then
					local lhs = i1.b :: number
					local rhs = i1.c :: number
					i1.op = if op1 == "mul" or op1 == "mulnum" then "mul_settable" else "sub_settable"
					i1.a = tDst
					i1.b = kDst
					i1.c = lhs
					i1.aux = rhs
					endPc[pc1] = last2
					rewriteNop(i2)
					idx += 2
					continue
				end
			end

			if op1 == "gettable" and (op2 == "jumpifnotlt" or op2 == "jumpnumifnotlt") and i2.c == a1 and i2.b ~= a1 then
				local lhs = i2.b :: number
				if not isCaptured(lhs) and not isLiveAfter(last2, a1) and not isCaptured(a1) then
					i1.op = "gettable_jlt"
					i1.a = lhs
					i1._tref = i2._tref
					i1.target = i2.target
					endPc[pc1] = last2
					rewriteNop(i2)
					idx += 2
					continue
				end
			elseif op1 == "gettable" and (op2 == "jumpifnoteqk" or op2 == "jumpnumifnoteqk") and i2.b == a1 then
				local k = i2.c :: number
				if k <= 256 and not isLiveAfter(last2, a1) and not isCaptured(a1) then
					i1.op = "gettable_jeqk"
					i1.a = i1.b
					i1.b = i1.c
					i1.c = k
					i1.aux = nil
					i1._tref = i2._tref
					i1.target = i2.target
					endPc[pc1] = last2
					rewriteNop(i2)
					idx += 2
					continue
				end
			end

			if (op1 == "subk" or op1 == "subnumk") and op2 == "callself"
				and i2.b == 2 and i2.c == 2 and a1 == a2 + 1
				and not isLiveAfter(last2, a1) and not isCaptured(a1) then
				i1.op = "subk_callself1"
				i1.a = a2
				endPc[pc1] = last2
				rewriteNop(i2)
				idx += 2
				continue
			end

			if (op1 == "addk" or op1 == "addnumk") and op2 == "jump" then
				i1.op = "addk_jump"
				i1._tref = i2._tref
				i1.target = i2.target
				endPc[pc1] = last2
				rewriteNop(i2)
				idx += 2
				continue
			end

			if op1 == "move" and op2 == "move" and i2.b ~= a1 and a2 ~= a1 then
				i1.op = "move2"
				i1.c = a2
				i1.aux = i2.b
				endPc[pc1] = last2
				rewriteNop(i2)
				idx += 2
				continue
			end

			idx += 1
		end

		local seq3 = collectLive(code, real)
		local m3 = #seq3
		idx = 1
		while idx < m3 do
			local pc1 = seq3[idx]
			local pc2 = seq3[idx + 1]
			local i1 = code[pc1]
			local i2 = code[pc2]
			local op1 = i1.op
			local op2 = i2.op
			local a1 = i1.a :: number
			local a2 = i2.a :: number

			if idx + 2 <= m3 and op1 == "gettable" and op2 == "mul_gettable" then
				local pc3 = seq3[idx + 2]
				local i3 = code[pc3]
				if i3.op == "sub_settable" then
					local last3 = endPc[pc3]
					local arrA = i1.b :: number
					local idxReg = i1.c :: number
					local scale = i2.b :: number
					local arrB = i2.c :: number
					local idxB = i2.aux :: number
					if i3.a == arrA and i3.b == idxReg and idxB == idxReg
						and i3.c == a1 and i3.aux == a2 and a1 ~= a2
						and arrA ~= a1 and arrA ~= a2 and idxReg ~= a1 and idxReg ~= a2
						and scale ~= a1 and arrB ~= a1
						and not isCaptured(arrA) and not isCaptured(idxReg) and not isCaptured(scale) and not isCaptured(arrB)
						and not isLiveAfter(last3, a1) and not isCaptured(a1)
						and not isLiveAfter(last3, a2) and not isCaptured(a2) then
						i1.op = "mulsub_settable"
						i1.a = arrA
						i1.b = idxReg
						i1.c = scale
						i1.aux = arrB
						endPc[pc1] = last3
						rewriteNop(i2)
						rewriteNop(i3)
						idx += 3
						continue
					end
				end
			end

			local last2 = endPc[pc2]

			if op1 == "gettable2" and (op2 == "add" or op2 == "addnum") then
				local b2 = i2.b :: number
				local c2 = i2.c :: number
				local dead = not isLiveAfter(last2, a1) and not isCaptured(a1)
				local orderOk = (b2 == a2 and c2 == a1) or (op2 == "addnum" and c2 == a2 and b2 == a1)
				if dead and a1 ~= a2 and orderOk and not isCaptured(a2) then
					i1.op = "add_gettable2"
					i1.a = a2
					endPc[pc1] = last2
					rewriteNop(i2)
					idx += 2
					continue
				end
			end

			if op1 == "gettablek" and (op2 == "mul_gettablek" or op2 == "sub_gettablek" or op2 == "add_gettablek")
				and i2.b == a1 and i1.aux == i2.aux
				and (a1 == a2 or (not isLiveAfter(last2, a1) and not isCaptured(a1))) then
				local obj2 = i2.c :: number
				if obj2 ~= a1 and not isCaptured(obj2) then
					i1.op = op2 .. "2"
					i1.a = a2
					i1.c = obj2
					endPc[pc1] = last2
					rewriteNop(i2)
					idx += 2
					continue
				end
			end

			if op1 == "getupval_move" and op2 == "move" and i1.c == a1 + 1 and a2 == a1 + 2 then
				local s2 = i2.b :: number
				if s2 ~= a1 and s2 ~= a1 + 1 then
					i1.op = "getupval_move2"
					i1.c = i1.aux
					i1.aux = s2
					endPc[pc1] = last2
					rewriteNop(i2)
					idx += 2
					continue
				end
			end

			if op1 == "getupval_move" and i1.c == a1 + 1 and a2 == a1 + 2 then
				local k2 = loadConstIndex(i2, cpool)
				if k2 ~= nil then
					i1.op = "getupval_move_load"
					i1.c = i1.aux
					i1.aux = k2
					endPc[pc1] = last2
					rewriteNop(i2)
					idx += 2
					continue
				end
			end

			if op1 == "move2" and op2 == "move" and i1.c == a1 + 1 and a2 == a1 + 2 then
				local s3 = i2.b :: number
				if s3 ~= a1 and s3 ~= a1 + 1 then
					i1.op = "move3"
					i1.c = i1.aux
					i1.aux = s3
					endPc[pc1] = last2
					rewriteNop(i2)
					idx += 2
					continue
				end
			end

			idx += 1
		end

		local seq4 = collectLive(code, real)
		local m4 = #seq4
		idx = 1
		while idx < m4 do
			local pc1 = seq4[idx]
			local pc2 = seq4[idx + 1]
			local i1 = code[pc1]
			local i2 = code[pc2]
			local op1 = i1.op
			local op2 = i2.op
			local a1 = i1.a :: number
			local a2 = i2.a :: number
			local last2 = endPc[pc2]

			if a1 ~= a2 then
				local k1 = loadConstIndex(i1, cpool)
				if k1 ~= nil and k1 <= 256 then
					local k2 = loadConstIndex(i2, cpool)
					if k2 ~= nil then
						i1.op = "loadv2"
						i1.b = k1
						i1.c = a2
						i1.aux = k2
						endPc[pc1] = last2
						rewriteNop(i2)
						idx += 2
						continue
					end
				end
			end

			if op1 == "gettablek" and op2 == "gettablek" and a2 == a1 + 1 and i1.b == i2.b and i1.b ~= a1
				and not isCaptured(i1.b :: number) then
				local k1 = i1.aux :: number
				if k1 <= 256 then
					i1.op = "gettablek_pair"
					i1.c = k1
					i1.aux = i2.aux
					endPc[pc1] = last2
					rewriteNop(i2)
					idx += 2
					continue
				end
			end

			if (op1 == "subk" or op1 == "subnumk") and op2 == "move" and a2 == a1 + 1 and i2.b ~= a1 then
				i1.op = "subk_move"
				i1.aux = i1.c
				i1.c = i2.b
				endPc[pc1] = last2
				rewriteNop(i2)
				idx += 2
				continue
			end

			idx += 1
		end
	end
end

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

local NO_WRITE_A: { [string]: boolean } = {
	nop = true, jump = true, setglobal = true, setupval = true,
	settable = true, settablek = true, settablen = true, setlist = true,
	closeupvals = true, fastcall_void2 = true, fastcall_void3 = true,
	add_settablek = true, mul_settable = true, sub_settable = true, mulsub_settable = true,
	gettable_settable = true,
}

local function lookupBuiltinId(root: any, field: any): number?
	if type(root) ~= "string" or type(field) ~= "string" then
		return nil
	end
	local key = if root == "" then field else `{root}.{field}`
	return Constants.BUILTIN_ID[key]
end

local function insnReadsReg(insn: Insn, r: number): boolean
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
		local a = insn.a :: number
		if r >= a and r <= a + 2 then return true end
	elseif op == "fastcall3" then
		local b = insn.b :: number
		if r >= b and r <= b + 2 then return true end
	elseif op == "call" or op == "callinternal" or op == "callself" or op == "tailcall" or op == "tailself"
		or op == "callnative0" or op == "callnative1" or op == "callnative2" or op == "callnative3"
		or op == "return" or op == "setlist" or op == "concat" then
		local a = insn.a :: number
		if r >= a then return true end
	elseif op == "getimport_call2" then
		local a = insn.a :: number
		if r == a + 1 or r == a + 2 then return true end
	end
	if Constants.B_KIND[op] == "r" and insn.b == r then return true end
	if Constants.C_KIND[op] == "r" and insn.c == r then return true end
	if Constants.AUX_FMT[op] == "r" and insn.aux == r then return true end
	return false
end

local function insnWritesReg(insn: Insn, r: number): boolean
	local op = insn.op
	if NO_WRITE_A[op] or BRANCH_SET[op] or TERMINATOR_SET[op] then
		return false
	end
	local a = insn.a
	if a == nil then return false end
	if op == "call" or op == "callinternal" or op == "callself"
		or op == "callnative0" or op == "callnative1" or op == "callnative2" or op == "callnative3" then
		local c = insn.c or 1
		if c == 0 then return r >= a end
		return r >= a and r < a + c - 1
	elseif op == "fastcall3" then
		local rc = insn.aux or 1
		return r >= a and r < a + rc
	elseif op == "move2" then
		return r == a or r == insn.c
	elseif op == "move3" or op == "getupval_move2" or op == "getupval_move_load" then
		return r >= a and r <= a + 2
	elseif op == "getupval_move" then
		return r == a or r == insn.c
	elseif op == "loadv2" then
		return r == a or r == insn.c
	elseif op == "gettablek_pair" or op == "subk_move" or op == "self" then
		return r == a or r == a + 1
	elseif op == "newvararg" then
		local b = insn.b or 0
		if b == 0 then return r >= a end
		return r >= a and r < a + b - 1
	elseif op == "forprep1" or op == "forloop1" then
		return r >= a and r <= a + 2
	elseif op == "forprep" or op == "forloop" then
		return r >= a and r <= a + 3
	elseif op == "forgprep" or op == "forgloop" or op == "forgloop1" or op == "forgloop2" then
		return r >= a
	end
	return r == a
end

local function fuseProtoFastcalls(
	module: Module,
	proto: Proto,
	upvalBuiltins: { [number]: number }?,
	writtenGlobals: { [any]: boolean },
	usedRoots: { [string]: boolean },
	pool: ConstantPool.Pool
): boolean
	local code = proto.code
	local count = #code
	if count == 0 then return false end

	local constants = module.constants
	local caps = Constants.BUILTIN_CAPS
	local roots = Constants.BUILTIN_ROOT
	local liveness = DeadStore.analyzeLiveness(module, proto)
	local isLiveAfter = liveness.isLiveAfter
	local isCaptured = liveness.isCaptured

	local isTarget: { [number]: boolean } = {}
	for pc = 1, count do
		local t = code[pc].target
		if t ~= nil then isTarget[t] = true end
	end

	local knownCallTop: { [number]: number } = {}
	local changed = false

	local function recordRoot(bid: number)
		usedRoots[roots[bid]] = true
	end

	local function canConsumeC0(pc: number, a: number): boolean
		if pc + 1 > count or isTarget[pc + 1] then return false end
		local nxt = code[pc + 1]
		if (nxt.op == "call" or nxt.op == "callinternal") and nxt.b == 0 and (nxt.a :: number) < a then
			return true
		end
		return false
	end

	for pc = 1, count do
		local insn = code[pc]
		local op = insn.op
		if op == "getimport_call1" then
			local root = constants[insn.b :: number]
			local field = constants[insn.aux :: number]
			if type(root) == "string" and not writtenGlobals[root] then
				local bid = lookupBuiltinId(root, field)
				if bid ~= nil and bit32_btest(caps[bid], Constants.CAP_F1) then
					insn.op = "fastcall1"
					insn.b = insn.c
					insn.c = bid
					insn.aux = nil
					recordRoot(bid)
					changed = true
				end
			end
		elseif op == "getimport_call2" then
			local root = constants[insn.b :: number]
			local field = constants[insn.c :: number]
			if type(root) == "string" and not writtenGlobals[root] then
				local bid = lookupBuiltinId(root, field)
				if bid ~= nil and bit32_btest(caps[bid], Constants.CAP_F2) then
					local a = insn.a :: number
					insn.op = "fastcall2"
					insn.b = a + 1
					insn.c = a + 2
					insn.aux = bid
					recordRoot(bid)
					changed = true
				end
			end
		elseif upvalBuiltins ~= nil and pc + 1 <= count and not isTarget[pc + 1] then
			local nxt = code[pc + 1]
			local nop = nxt.op
			local a = insn.a :: number
			if op == "getupval_move_load" then
				local bid = upvalBuiltins[insn.b :: number]
				if bid ~= nil and bit32_btest(caps[bid], Constants.CAP_F2K)
					and (nop == "callnative2" or (nop == "call" and nxt.b == 3))
					and nxt.a == a and (nxt.c == 2 or (nxt.c == 0 and canConsumeC0(pc + 1, a))) then
					local kIdx = insn.aux :: number
					local isC0 = nxt.c == 0
					-- C=0 feeds pc+2 (B=0) with top=a+1, so a+1..a+2 are unread by pc+2.
					local livePc = if isC0 then pc + 2 else pc + 1
					if kIdx <= 256 and not isLiveAfter(livePc, a + 1) and not isLiveAfter(livePc, a + 2)
						and not isCaptured(a + 1) and not isCaptured(a + 2) then
						insn.op = "fastcall2k"
						insn.b = insn.c
						insn.c = kIdx
						insn.aux = bid
						rewriteNop(nxt)
						if isC0 then knownCallTop[pc] = a + 1 end
						recordRoot(bid)
						changed = true
					end
				end
			elseif op == "getupval_move2" then
				local bid = upvalBuiltins[insn.b :: number]
				if bid ~= nil and bit32_btest(caps[bid], Constants.CAP_F2)
					and (nop == "callnative2" or (nop == "call" and nxt.b == 3))
					and nxt.a == a and (nxt.c == 2 or (nxt.c == 0 and canConsumeC0(pc + 1, a))) then
					local isC0 = nxt.c == 0
					-- C=0 feeds pc+2 (B=0) with top=a+1, so a+1..a+2 are unread by pc+2.
					local livePc = if isC0 then pc + 2 else pc + 1
					if not isLiveAfter(livePc, a + 1) and not isLiveAfter(livePc, a + 2)
						and not isCaptured(a + 1) and not isCaptured(a + 2) then
						insn.op = "fastcall2"
						insn.b = insn.c
						insn.c = insn.aux
						insn.aux = bid
						rewriteNop(nxt)
						if isC0 then knownCallTop[pc] = a + 1 end
						recordRoot(bid)
						changed = true
					end
				end
			elseif op == "getupval_move" and insn.c == a + 1 then
				local bid = upvalBuiltins[insn.b :: number]
				if bid ~= nil and bit32_btest(caps[bid], Constants.CAP_F1)
					and (nop == "callnative1" or (nop == "call" and nxt.b == 2))
					and nxt.a == a and (nxt.c == 2 or (nxt.c == 0 and canConsumeC0(pc + 1, a))) then
					local isC0 = nxt.c == 0
					-- C=0 feeds pc+2 (B=0) with top=a+1, so a+1..a+2 are unread by pc+2.
					local livePc = if isC0 then pc + 2 else pc + 1
					if not isLiveAfter(livePc, a + 1) and not isCaptured(a + 1) then
						insn.op = "fastcall1"
						insn.b = insn.aux
						insn.c = bid
						insn.aux = nil
						rewriteNop(nxt)
						if isC0 then knownCallTop[pc] = a + 1 end
						recordRoot(bid)
						changed = true
					end
				end
			end
		end
	end

	for pc = 1, count do
		local insn = code[pc]
		local op = insn.op
		if op == "call" or op == "callnative1" or op == "callnative2" or op == "callnative3" then
			local a = insn.a :: number
			local res = insn.c :: number
			local argc: number
			if op == "callnative1" then
				argc = 1
			elseif op == "callnative2" then
				argc = 2
			elseif op == "callnative3" then
				argc = 3
			else
				local b = insn.b :: number
				if b == 0 then
					local prevNonNop = pc - 1
					while prevNonNop >= 1 and code[prevNonNop].op == "nop" do
						prevNonNop -= 1
					end
					local kt = if prevNonNop >= 1 then knownCallTop[prevNonNop] else nil
					if kt ~= nil and kt > a + 1 then
						argc = kt - a - 1
					else
						argc = -1
					end
				else
					argc = b - 1
				end
			end
			local okRes = res == 1 or res == 2 or res == 5 or (res == 0 and canConsumeC0(pc, a))
			if argc >= 1 and argc <= 3 and okRes then
				local limit = math_max(1, pc - 24)
				local prev = pc - 1
				while prev >= limit do
					if isTarget[prev + 1] then break end
					local pi = code[prev]
					local pop = pi.op
					if pop == "nop" then
						prev -= 1
						continue
					end
					if BRANCH_SET[pop] or TERMINATOR_SET[pop] or pop == "jump" or pop == "addk_jump"
						or pop == "forprep1" or pop == "forloop1" or pop == "forprep" or pop == "forloop"
						or pop == "forgprep" or pop == "forgloop" or pop == "forgloop1" or pop == "forgloop2" then
						break
					end
					if insnWritesReg(pi, a) then
						local bid: number? = nil
						if pop == "getupval" and pi.a == a and upvalBuiltins ~= nil then
							bid = upvalBuiltins[pi.b :: number]
						elseif pop == "getimport" and pi.a == a then
							local root = constants[pi.b :: number]
							local field = constants[pi.aux :: number]
							if type(root) == "string" and not writtenGlobals[root] then
								bid = lookupBuiltinId(root, field)
							end
						elseif pop == "getglobal" and pi.a == a then
							local gname = constants[pi.aux :: number]
							if type(gname) == "string" and not writtenGlobals[gname] then
								bid = lookupBuiltinId("", gname)
							end
						end
						if bid ~= nil then
							local safe = not isCaptured(a)
							if safe and res == 1 and isLiveAfter(pc, a) then
								safe = false
							end
							if safe then
								for mid = prev + 1, pc - 1 do
									if insnReadsReg(code[mid], a) then
										safe = false
										break
									end
								end
							end
							if safe then
								local cap = caps[bid]
								local fused = false
								if res == 1 then
									if argc == 2 and bit32_btest(cap, Constants.CAP_V2) then
										insn.op = "fastcall_void2"
										insn.a = a + 1
										insn.b = a + 2
										insn.c = bid
										insn.aux = nil
										fused = true
									elseif argc == 3 and bit32_btest(cap, Constants.CAP_V3) then
										insn.op = "fastcall_void3"
										insn.a = a + 1
										insn.b = bid
										insn.c = 0
										insn.aux = nil
										fused = true
									end
								elseif res == 5 then
									if argc == 3 and bit32_btest(cap, Constants.CAP_F3_RET4) then
										insn.op = "fastcall3"
										insn.b = a + 1
										insn.c = bid
										insn.aux = 4
										fused = true
									end
								else
									local isC0 = res == 0
									if argc == 1 and bit32_btest(cap, Constants.CAP_F1) then
										insn.op = "fastcall1"
										insn.b = a + 1
										insn.c = bid
										insn.aux = nil
										fused = true
									elseif argc == 2 and bit32_btest(cap, Constants.CAP_F2) then
										insn.op = "fastcall2"
										insn.b = a + 1
										insn.c = a + 2
										insn.aux = bid
										fused = true
									elseif argc == 3 and bit32_btest(cap, Constants.CAP_F3) then
										insn.op = "fastcall3"
										insn.b = a + 1
										insn.c = bid
										insn.aux = 1
										fused = true
									end
									if fused and isC0 then
										knownCallTop[pc] = a + 1
									end
								end
								if fused then
									rewriteNop(pi)
									recordRoot(bid)
									changed = true
								end
							end
						end
						break
					end
					if insnReadsReg(pi, a) then break end
					prev -= 1
				end
			end
		end
	end
	for pc = 2, count do
		local insn = code[pc]
		local op = insn.op
		if (op == "call" or op == "callinternal" or op == "callself" or op == "tailcall" or op == "tailself") and insn.b == 0 then
			local prev = pc - 1
			while prev >= 1 and code[prev].op == "nop" do
				prev -= 1
			end
			local kt = if prev >= 1 then knownCallTop[prev] else nil
			if kt ~= nil and kt > (insn.a :: number) then
				insn.b = kt - (insn.a :: number)
				changed = true
			end
		end
	end
	return changed
end

local function fuseProtoWholeLoops(module: Module, proto: Proto, pool: ConstantPool.Pool): boolean
	local code = proto.code
	local count = #code
	if count < 3 then return false end

	local liveness = DeadStore.analyzeLiveness(module, proto)
	local isLiveAfter = liveness.isLiveAfter
	local isCaptured = liveness.isCaptured

	local isTarget: { [number]: boolean } = {}
	for pc = 1, count do
		local t = code[pc].target
		if t ~= nil then isTarget[t] = true end
	end

	local changed = false
	for lp = 1, count do
		local lpi = code[lp]
		local lpop = lpi.op
		if lpop ~= "forprep1" and lpop ~= "forprep" then continue end
		local le = lpi.target
		if le == nil or le <= lp or le > count then continue end
		local lei = code[le]
		local stepKind = if lpop == "forprep1" then 1 else 2
		local expectedEnd = if stepKind == 1 then "forloop1" else "forloop"
		if lei.op ~= expectedEnd or lei.a ~= lpi.a or lei.target ~= lp + 1 then continue end

		local clean = true
		for q = 1, count do
			if q < lp or q > le then
				local d = code[q].target
				if d ~= nil and d > lp and d <= le then
					clean = false
					break
				end
			end
		end
		if not clean then continue end

		local lpA = lpi.a :: number
		local vis = if stepKind == 1 then lpA + 2 else lpA + 3
		if isCaptured(lpA) or isCaptured(vis) then continue end

		local bodyPcs: { number } = {}
		local straight = true
		for i = lp + 1, le - 1 do
			local bi = code[i]
			local bop = bi.op
			if bop == "nop" then continue end
			if insnReadsReg(bi, lpA) or BRANCH_SET[bop] or TERMINATOR_SET[bop]
				or bop == "jump" or bop == "addk_jump"
				or bop == "forprep1" or bop == "forprep" or bop == "forgprep"
				or (i > lp + 1 and isTarget[i]) then
				straight = false
				break
			end
			bodyPcs[#bodyPcs + 1] = i
			if #bodyPcs > 3 then
				straight = false
				break
			end
		end
		if not straight then continue end

		local fused = false
		if #bodyPcs == 1 then
			local i1 = code[bodyPcs[1]]
			local op1 = i1.op
			local a1, b1, c1, x1 = i1.a :: number, i1.b :: number, i1.c :: number, i1.aux
			if op1 == "mulsub_settable" and stepKind == 1 and b1 == vis
				and a1 ~= vis and c1 ~= vis and x1 ~= vis
				and not isCaptured(a1) and not isCaptured(c1) and not isCaptured(x1 :: number) then
				lpi.op = "for_mulsub_settable"
				lpi.b = a1
				lpi.c = c1
				lpi.aux = x1
				fused = true
			elseif op1 == "gettable_settable" and b1 == vis and x1 == vis
				and a1 ~= vis and c1 ~= vis
				and not isCaptured(a1) and not isCaptured(c1) then
				lpi.op = "for_copy_table"
				lpi.b = a1
				lpi.c = c1
				lpi.aux = stepKind
				fused = true
			elseif op1 == "settable" and c1 == vis and b1 ~= vis and a1 ~= vis
				and not isCaptured(b1) and not isCaptured(a1) then
				lpi.op = "for_fill_reg"
				lpi.b = b1
				lpi.c = a1
				lpi.aux = stepKind
				fused = true
			elseif op1 == "add_gettable" and b1 == a1 and x1 == vis and c1 ~= vis and a1 ~= vis
				and not isCaptured(a1) and not isCaptured(c1) then
				lpi.op = "for_sum_table"
				lpi.b = a1
				lpi.c = c1
				lpi.aux = stepKind
				fused = true
			elseif (op1 == "mul_settable" or op1 == "sub_settable") and b1 == vis
				and a1 ~= vis and c1 ~= vis and x1 ~= vis
				and not isCaptured(a1) and not isCaptured(c1) and not isCaptured(x1 :: number) then
				lpi.op = if op1 == "mul_settable" then "for_mul_settable" else "for_sub_settable"
				lpi.b = a1
				lpi.c = c1
				lpi.aux = (x1 :: number) + stepKind * 256
				fused = true
			end
		elseif #bodyPcs == 2 then
			local i1 = code[bodyPcs[1]]
			local i2 = code[bodyPcs[2]]
			if i2.op == "settable" and i2.a == i1.a and i2.c == vis
				and i2.b ~= vis and i2.b ~= i1.a
				and not isCaptured(i2.b :: number) and not isCaptured(i1.a :: number)
				and not isLiveAfter(le, i1.a :: number) then
				local kIdx = loadConstIndex(i1, pool)
				if kIdx ~= nil and kIdx <= 256 then
					lpi.op = "for_fill_const"
					lpi.b = i2.b
					lpi.c = kIdx
					lpi.aux = stepKind
					fused = true
				end
			end
		elseif #bodyPcs == 3 and stepKind == 1 then
			local i1, i2, i3 = code[bodyPcs[1]], code[bodyPcs[2]], code[bodyPcs[3]]
			local op1, op2, op3 = i1.op, i2.op, i3.op
			if op1 == "gettable2" and op2 == "gettable2" and op3 == "muladd"
				and i1.aux == vis and i2.c == vis
				and i3.a == i3.aux
				and ((i3.b == i1.a and i3.c == i2.a) or (i3.b == i2.a and i3.c == i1.a))
				and i1.b ~= i3.a and i1.c ~= i3.a and i2.b ~= i3.a and i2.aux ~= i3.a
				and not isCaptured(i3.a :: number) and not isCaptured(i1.b :: number) and not isCaptured(i1.c :: number)
				and not isCaptured(i2.b :: number) and not isCaptured(i2.aux :: number)
				and not isLiveAfter(le, i1.a :: number) and not isLiveAfter(le, i2.a :: number) then
				local matA = i1.b :: number
				local idxI = i1.c :: number
				local matB = i2.b :: number
				local idxJ = i2.aux :: number
				if matA < 256 and idxI < 256 and matB < 256 and idxJ < 256 then
					lpi.op = "for_matmul_dot"
					lpi.b = i3.a
					lpi.c = 0
					lpi.aux = matA + idxI * 256 + matB * 65536 + idxJ * 16777216
					fused = true
				end
			elseif op1 == "gettable" and op2 == "gettable" and op3 == "muladd"
				and i1.c == vis and i2.c == vis
				and i3.a == i3.aux
				and ((i3.b == i1.a and i3.c == i2.a) or (i3.b == i2.a and i3.c == i1.a))
				and i1.b ~= i3.a and i2.b ~= i3.a
				and not isCaptured(i3.a :: number) and not isCaptured(i1.b :: number) and not isCaptured(i2.b :: number)
				and not isLiveAfter(le, i1.a :: number) and not isLiveAfter(le, i2.a :: number) then
				lpi.op = "for_vec_dot"
				lpi.b = i3.a
				lpi.c = i1.b
				lpi.aux = i2.b
				fused = true
			end
		end

		if fused then
			lpi.target = nil
			lpi._tref = nil
			for k = lp + 1, le do
				rewriteNop(code[k])
			end
			changed = true
		end
	end
	return changed
end

function FuseISA.optimizeModule(module: Module, pool: ConstantPool.Pool?)
	local cpool = pool or ConstantPool.new(module.constants)
	local constants = module.constants

	local usesFenv = false
	local hasEnvEscape = false
	for _, k in constants do
		if k == "getfenv" or k == "setfenv" then
			usesFenv = true
			hasEnvEscape = true
		elseif k == "_G" then
			hasEnvEscape = true
		end
	end

	local writtenGlobals: { [any]: boolean } = {}
	for _, proto in module.protos do
		for _, insn in proto.code do
			if insn.op == "setglobal" and insn.aux ~= nil then
				writtenGlobals[constants[insn.aux]] = true
			end
		end
	end

	module.usesFenv = usesFenv
	module.hasEnvEscape = hasEnvEscape

	local upvalBuiltins: { [number]: { [number]: number } } = {}
	if not hasEnvEscape then
		local mutatedUv: { [number]: { [number]: boolean } } = {}
		local mutatedReg: { [number]: { [number]: boolean } } = {}
		for pid, proto in module.protos do
			for _, insn in proto.code do
				if insn.op == "setupval" and insn.b ~= nil then
					local m = mutatedUv[pid]
					if m == nil then
						m = {}
						mutatedUv[pid] = m
					end
					m[insn.b] = true
				end
			end
		end
		for _pass = 1, 4 do
			local changed = false
			for pid, proto in module.protos do
				for _, insn in proto.code do
					if insn.op == "closure" and insn.c ~= nil then
						local cid = insn.c + 1
						local cm = mutatedUv[cid]
						if cm ~= nil then
							local child = module.protos[cid]
							for ui, _ in cm do
								local desc = child.upvals[ui + 1]
								if desc ~= nil then
									if desc.kind == "local" then
										local rm = mutatedReg[pid]
										if rm == nil then
											rm = {}
											mutatedReg[pid] = rm
										end
										if not rm[desc.index] then
											rm[desc.index] = true
											changed = true
										end
									else
										local pm = mutatedUv[pid]
										if pm == nil then
											pm = {}
											mutatedUv[pid] = pm
										end
										if not pm[desc.index] then
											pm[desc.index] = true
											changed = true
										end
									end
								end
							end
						end
					end
				end
			end
			if not changed then break end
		end

		for _pass = 1, 3 do
			local changed = false
			for pid, proto in module.protos do
				local writes: { [number]: number } = {}
				for r = 0, proto.numparams - 1 do
					writes[r] = 2
				end
				local candidate: { [number]: number } = {}
				local myUv = upvalBuiltins[pid]
				local myMutReg = mutatedReg[pid]
				local myMutUv = mutatedUv[pid]
				for _, insn in proto.code do
					local op = insn.op
					local a = insn.a
					if a == nil then continue end
					if op == "getimport" then
						writes[a] = (writes[a] or 0) + 1
						local root = constants[insn.b :: number]
						local field = constants[insn.aux :: number]
						if type(root) == "string" and not writtenGlobals[root] then
							local bid = lookupBuiltinId(root, field)
							if bid ~= nil then candidate[a] = bid end
						end
					elseif op == "getglobal" then
						writes[a] = (writes[a] or 0) + 1
						local gname = constants[insn.aux :: number]
						if type(gname) == "string" and not writtenGlobals[gname] then
							local bid = lookupBuiltinId("", gname)
							if bid ~= nil then candidate[a] = bid end
						end
					elseif op == "getupval" and myUv ~= nil then
						local ui = insn.b :: number
						writes[a] = (writes[a] or 0) + 1
						if myUv[ui] ~= nil and (myMutUv == nil or not myMutUv[ui]) then
							candidate[a] = myUv[ui]
						end
					elseif not NO_WRITE_A[op] and not BRANCH_SET[op] and not TERMINATOR_SET[op] then
						writes[a] = (writes[a] or 0) + 2
						if op == "move2" or op == "loadv2" or op == "getupval_move" then
							local c = insn.c :: number
							writes[c] = (writes[c] or 0) + 2
						elseif op == "move3" or op == "getupval_move2" or op == "getupval_move_load" then
							writes[a + 1] = (writes[a + 1] or 0) + 2
							writes[a + 2] = (writes[a + 2] or 0) + 2
						elseif op == "self" or op == "gettablek_pair" or op == "subk_move" then
							writes[a + 1] = (writes[a + 1] or 0) + 2
						elseif op == "call" or op == "callinternal" or op == "callself"
							or op == "callnative0" or op == "callnative1" or op == "callnative2" or op == "callnative3" then
							local c = insn.c or 1
							local hi = if c == 0 then proto.maxstack else a + c - 2
							for r = a + 1, hi do
								writes[r] = (writes[r] or 0) + 2
							end
						elseif op == "newvararg" then
							local b = insn.b or 0
							local hi = if b == 0 then proto.maxstack else a + b - 2
							for r = a + 1, hi do
								writes[r] = (writes[r] or 0) + 2
							end
						elseif op == "forprep1" or op == "forloop1" then
							writes[a + 1] = (writes[a + 1] or 0) + 2
							writes[a + 2] = (writes[a + 2] or 0) + 2
						elseif op == "forprep" or op == "forloop" then
							writes[a + 1] = (writes[a + 1] or 0) + 2
							writes[a + 2] = (writes[a + 2] or 0) + 2
							writes[a + 3] = (writes[a + 3] or 0) + 2
						elseif op == "forgprep" or op == "forgloop" or op == "forgloop1" or op == "forgloop2" then
							for r = a + 1, proto.maxstack do
								writes[r] = (writes[r] or 0) + 2
							end
						end
					end
				end
				local resolved: { [number]: number } = {}
				for r, bid in candidate do
					if writes[r] == 1 and (myMutReg == nil or not myMutReg[r]) then
						resolved[r] = bid
					end
				end
				for _, insn in proto.code do
					if insn.op == "closure" and insn.c ~= nil then
						local cid = insn.c + 1
						local child = module.protos[cid]
						local childMutUv = mutatedUv[cid]
						for u, desc in child.upvals do
							local ui = u - 1
							if childMutUv ~= nil and childMutUv[ui] then continue end
							local bid: number? = nil
							if desc.kind == "local" then
								bid = resolved[desc.index]
							elseif desc.kind == "upval" and myUv ~= nil and (myMutUv == nil or not myMutUv[desc.index]) then
								bid = myUv[desc.index]
							end
							if bid ~= nil then
								local cu = upvalBuiltins[cid]
								if cu == nil then
									cu = {}
									upvalBuiltins[cid] = cu
								end
								if cu[ui] ~= bid then
									cu[ui] = bid
									changed = true
								end
							end
						end
					end
				end
			end
			if not changed then break end
		end
	end

	local usedRoots: { [string]: boolean } = {}
	for pid, proto in module.protos do
		local c1 = if not hasEnvEscape
			then fuseProtoFastcalls(module, proto, upvalBuiltins[pid], writtenGlobals, usedRoots, cpool)
			else false
		local c2 = fuseProtoWholeLoops(module, proto, cpool)
		if c1 or c2 then
			local code = proto.code
			local oldToNew: { [number]: number } = {}
			local out: { Insn } = {}
			for i = 1, #code do
				if code[i].op ~= "nop" then
					out[#out + 1] = code[i]
					oldToNew[i] = #out
				end
			end
			local nextLive = #out + 1
			for i = #code, 1, -1 do
				if oldToNew[i] ~= nil then
					nextLive = oldToNew[i]
				else
					oldToNew[i] = nextLive
				end
			end
			oldToNew[#code + 1] = #out + 1
			for _, insn in out do
				if insn.target ~= nil then
					insn.target = oldToNew[insn.target]
				end
			end
			proto.code = out
		end
	end

	local rootList: { string } = {}
	for r in usedRoots do
		rootList[#rootList + 1] = r
	end
	table_sort(rootList)
	module.usedStdlibRoots = rootList
end

return FuseISA
