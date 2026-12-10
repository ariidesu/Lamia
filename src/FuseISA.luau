--!strict

local IR = require("@lamia/IR")
local DeadStore = require("@lamia/DeadStore")
local ConstantPool = require("@lamia/ConstantPool")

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
	;(insn :: any)._tref = nil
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
			local limit = math.min(n, k + 6)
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
					;(i1 :: any)._tref = (i2 :: any)._tref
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
					;(i1 :: any)._tref = (i2 :: any)._tref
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
				;(i1 :: any)._tref = (i2 :: any)._tref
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

return FuseISA
