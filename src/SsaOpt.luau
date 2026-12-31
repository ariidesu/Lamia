--!strict
--!native

local IR = require("./IR")
local Ssa = require("./Ssa")

local next = next
local tostring = tostring
local string_sub = string.sub
local table_clear = table.clear

type Module = IR.Module
type Proto = IR.Proto
type Insn = IR.Insn
type AvailEntry = { reg: number, val: number }

local SsaOpt = {}

local PURE_NUM_BIN: { [string]: boolean } = {
	addnum = true, subnum = true, mulnum = true, divnum = true,
	idivnum = true, modnum = true, pownum = true,
	eqnum = true, nenum = true, ltnum = true, lenum = true, gtnum = true, genum = true,
}

local COMMUTATIVE: { [string]: boolean } = {
	addnum = true, mulnum = true, eqnum = true, nenum = true,
}

local PURE_NUM_K: { [string]: boolean } = {
	addnumk = true, subnumk = true, mulnumk = true, divnumk = true,
	idivnumk = true, modnumk = true, pownumk = true,
}

local MAY_WRITE_TABLE: { [string]: boolean } = {
	settable = true, settablek = true, settablen = true, setlist = true,
	call = true, callinternal = true, callself = true, tailcall = true, tailself = true,
	callnative0 = true, callnative1 = true, callnative2 = true, callnative3 = true,
	forgprep = true, forgloop = true, forgloop1 = true, forgloop2 = true,
	getglobal = true, getglobalreuse = true, getimport = true, getimport3 = true, setglobal = true,
	gettable = true, gettablek = true, gettablen = true, self = true,
	add = true, sub = true, mul = true, div = true, idiv = true, mod = true, pow = true,
	addk = true, subk = true, mulk = true, divk = true, idivk = true, modk = true, powk = true,
	subrk = true, divrk = true, neg = true, len = true, concat = true,
	eq = true, ne = true, lt = true, le = true, gt = true, ge = true,
	jumpifnoteq = true, jumpifnotne = true, jumpifnotlt = true,
	jumpifnotle = true, jumpifnotgt = true, jumpifnotge = true,
	jumpifnoteqk = true, jumpifnotnek = true, jumpifnotltk = true,
	jumpifnotlek = true, jumpifnotgtk = true, jumpifnotgek = true,
}

local function dominates(idom: { [number]: number }, a: number, b: number): boolean
	local x = b
	while true do
		if x == a then return true end
		local up = idom[x]
		if up == nil or up == x then return false end
		x = up
	end
end

local function pureExprKey(insn: Insn, uses: { [number]: number }, trustTypes: boolean): string?
	local op = insn.op
	if op == "loadn" then
		return "N:" .. tostring(insn.c)
	elseif op == "loadbool" then
		return if insn.b ~= 0 then "B:1" else "B:0"
	elseif op == "loadnil" then
		return "Z"
	elseif op == "loadk" then
		return "K:" .. tostring(insn.aux)
	elseif op == "not" then
		local bv = uses[insn.b :: number]
		if bv ~= nil then return "not:" .. tostring(bv) end
	elseif PURE_NUM_BIN[op] then
		local bv = uses[insn.b :: number]
		local cv = uses[insn.c :: number]
		if bv ~= nil and cv ~= nil then
			if COMMUTATIVE[op] and bv > cv then bv, cv = cv, bv end
			return op .. ":" .. tostring(bv) .. ":" .. tostring(cv)
		end
	elseif PURE_NUM_K[op] then
		local bv = uses[insn.b :: number]
		if bv ~= nil then
			return op .. ":" .. tostring(bv) .. ":" .. tostring(insn.c)
		end
	elseif trustTypes and op == "gettablek" and insn.pureRecord then
		local bv = uses[insn.b :: number]
		if bv ~= nil then
			return "R:" .. tostring(bv) .. ":" .. tostring(insn.aux)
		end
	end
	return nil
end

local function isPureMovable(insn: Insn): boolean
	local op = insn.op
	return op == "loadn" or op == "loadk" or op == "loadbool" or op == "loadnil"
		or op == "not" or PURE_NUM_BIN[op] == true or PURE_NUM_K[op] == true
end

-- Dominator-tree GVN/CSE: rewrite duplicate pure ops whose prior result register still holds the same SSA value.
local function passGvn(module: Module, proto: Proto, form: Ssa.Form, trustTypes: boolean): boolean
	local code = proto.code
	local graph = form.graph
	local idom = form.idom
	local pinned = form.pinned
	local rpo = form.rpo
	if #rpo == 0 then return false end

	local children: { [number]: { number } } = {}
	for _, b in rpo do children[b] = {} end
	for _, b in rpo do
		local d = idom[b]
		if d ~= nil and d ~= b then
			local ch = children[d]
			ch[#ch + 1] = b
		end
	end

	local curVal: { [number]: number } = {}
	local entryVal = 0
	for r = 0, proto.maxstack - 1 do
		if not pinned[r] then
			entryVal += 1
			curVal[r] = entryVal
		end
	end

	local avail: { [string]: AvailEntry } = {}
	local NIL_SENTINEL: AvailEntry = { reg = -1, val = -1 }
	local changed = false

	local function dfs(b: number)
		local savedVal: { [number]: number } = {}
		local savedAvail: { [string]: AvailEntry } = {}

		local function setReg(r: number, v: number)
			if savedVal[r] == nil then savedVal[r] = curVal[r] end
			curVal[r] = v
		end

		local function setAvail(k: string, entry: AvailEntry)
			if savedAvail[k] == nil then
				savedAvail[k] = if avail[k] == nil then NIL_SENTINEL else avail[k]
			end
			avail[k] = entry
		end

		local phiRow = form.phis[b]
		if phiRow ~= nil then
			for r, phi in phiRow do
				setReg(r, phi.value)
			end
		end

		-- Pure-record field cache stays intra-block and clears across table-writing or reentrant ops.
		local recAvail: { [string]: { reg: number, val: number } } = {}

		for pc = graph.starts[b], graph.finishes[b] do
			local insn = code[pc]
			local op = insn.op
			if op ~= "nop" then
				local defs = form.defs[pc]
				local uses = form.uses[pc]
				local a = insn.a
				if a ~= nil and not pinned[a] and defs ~= nil and defs[a] ~= nil and uses ~= nil then
					local key = pureExprKey(insn, uses, trustTypes)
					if key ~= nil then
						local isRec = string_sub(key, 1, 2) == "R:"
						local isConstLoad = op == "loadn" or op == "loadk" or op == "loadbool" or op == "loadnil"
						local hit = if isRec then recAvail[key] else avail[key]
						if hit ~= nil and curVal[hit.reg] == hit.val and (hit.reg == a or not isConstLoad) then
							if hit.reg == a then
								insn.op = "nop"
								insn.a, insn.b, insn.c, insn.aux = nil, nil, nil, nil
								insn.typeHint, insn.pureRecord = nil, nil
							else
								insn.op = "move"
								insn.b = hit.reg
								insn.c = nil
								insn.aux = nil
								insn.pureRecord = nil
							end
							changed = true
						else
							local entry = { reg = a, val = defs[a] }
							if isRec then
								recAvail[key] = entry
							else
								setAvail(key, entry)
							end
						end
					end
				end

				if trustTypes and MAY_WRITE_TABLE[op] and not (op == "gettablek" and insn.pureRecord) then
					table_clear(recAvail)
				end

				if defs ~= nil then
					for r, v in defs do
						setReg(r, v)
					end
				end
			end
		end

		for _, child in children[b] do
			dfs(child)
		end

		for k, prev in savedAvail do
			avail[k] = if prev == NIL_SENTINEL then nil else prev
		end
		for r, v in savedVal do
			curVal[r] = v
		end
	end

	dfs(rpo[1])
	return changed
end

-- Natural-loop LICM: hoist pure single-def header ops into a dedicated single-entry preheader.
local function passLicm(module: Module, proto: Proto, form: Ssa.Form): boolean
	local code = proto.code
	local graph = form.graph
	local idom = form.idom
	local pinned = form.pinned
	local rpo = form.rpo
	if #rpo < 2 then return false end

	local loopBlocksOf: { [number]: { [number]: boolean } } = {}
	for _, b in rpo do
		for _, h in graph.succ[b] do
			if dominates(idom, h, b) then
				local body = loopBlocksOf[h]
				if body == nil then
					body = { [h] = true }
					loopBlocksOf[h] = body
				end
				if not body[b] then
					body[b] = true
					local work = { b }
					while #work > 0 do
						local cur = work[#work]
						work[#work] = nil
						for _, p in graph.pred[cur] do
							if not body[p] and idom[p] ~= nil then
								body[p] = true
								work[#work + 1] = p
							end
						end
					end
				end
			end
		end
	end

	if next(loopBlocksOf) == nil then return false end

	local hoistedAny = false
	local insertAfter: { [number]: { Insn } } = {}

	for header, body in loopBlocksOf do
		local preheader: number? = nil
		local outsideCount = 0
		for _, p in graph.pred[header] do
			if not body[p] and idom[p] ~= nil then
				outsideCount += 1
				preheader = p
			end
		end
		if preheader == nil or outsideCount ~= 1 then continue end
		local pre: number = preheader
		local preSucc = graph.succ[pre]
		if #preSucc ~= 1 or preSucc[1] ~= header then continue end
		-- Skip preheaders ending in forprep*/forgprep because they define loop registers right before header.
		local preLast = code[graph.finishes[pre]]
		local preLastOp = preLast.op
		if preLastOp == "forprep" or preLastOp == "forprep1" or preLastOp == "forgprep" then
			continue
		end

		local loopDefCount: { [number]: number } = {}
		local loopVals: { [number]: boolean } = {}
		for b in body do
			local phiRow = form.phis[b]
			if phiRow ~= nil then
				for r, phi in phiRow do
					loopDefCount[r] = (loopDefCount[r] or 0) + 2
					loopVals[phi.value] = true
				end
			end
			for pc = graph.starts[b], graph.finishes[b] do
				local defs = form.defs[pc]
				if defs ~= nil then
					for r, v in defs do
						loopDefCount[r] = (loopDefCount[r] or 0) + 1
						loopVals[v] = true
					end
				end
			end
		end

		local headerPhis = form.phis[header]
		local preList: { Insn }? = nil
		local hStart, hFinish = graph.starts[header], graph.finishes[header]
		for pc = hStart, hFinish do
			local insn = code[pc]
			if not isPureMovable(insn) then continue end
			local a = insn.a
			if a == nil or pinned[a] then continue end
			if loopDefCount[a] ~= 1 then continue end
			if headerPhis ~= nil and headerPhis[a] ~= nil then continue end
			local readBefore = false
			for prev = hStart, pc - 1 do
				local pu = form.uses[prev]
				if pu ~= nil and pu[a] ~= nil then readBefore = true; break end
			end
			if readBefore then continue end
			local uses = form.uses[pc]
			local invariant = true
			if uses ~= nil then
				for _, v in uses do
					if loopVals[v] then invariant = false; break end
				end
			end
			if not invariant then continue end
			local cloneInsn: Insn = {
				op = insn.op,
				a = insn.a,
				b = insn.b,
				c = insn.c,
				aux = insn.aux,
				line = insn.line,
				typeHint = insn.typeHint,
			}
			insn.op = "nop"
			insn.a, insn.b, insn.c, insn.aux = nil, nil, nil, nil
			insn.typeHint, insn.pureRecord = nil, nil
			local defs = form.defs[pc]
			if defs ~= nil and defs[a] ~= nil then
				loopVals[defs[a]] = nil
			end
			local list: { Insn }
			if preList ~= nil then
				list = preList
			else
				local existing = insertAfter[pre]
				if existing ~= nil then
					list = existing
				else
					list = {}
					insertAfter[pre] = list
				end
				preList = list
			end
			list[#list + 1] = cloneInsn
			hoistedAny = true
		end
	end

	if not hoistedAny then return false end

	local targetRef: { [Insn]: Insn } = {}
	for _, insn in code do
		if insn.target ~= nil then
			targetRef[insn] = code[insn.target]
		end
	end

	local newCode: { Insn } = {}
	for b = 1, graph.count do
		local bStart, bEnd = graph.starts[b], graph.finishes[b]
		local toInsert = insertAfter[b]
		if toInsert ~= nil then
			local lastOp = code[bEnd].op
			local beforeLast = (lastOp == "jump")
			local copyEnd = if beforeLast then bEnd - 1 else bEnd
			for pc = bStart, copyEnd do
				newCode[#newCode + 1] = code[pc]
			end
			for _, h in toInsert do
				newCode[#newCode + 1] = h
			end
			if beforeLast then
				newCode[#newCode + 1] = code[bEnd]
			end
		else
			for pc = bStart, bEnd do
				newCode[#newCode + 1] = code[pc]
			end
		end
	end

	local indexOf: { [Insn]: number } = {}
	for i, insn in newCode do indexOf[insn] = i end
	for _, insn in newCode do
		local ref = targetRef[insn]
		if ref ~= nil then insn.target = indexOf[ref] end
	end
	proto.code = newCode
	return true
end

function SsaOpt.optimize(module: Module, proto: Proto, trustTypesOpt: boolean?): boolean
	local code = proto.code
	if #code < 4 or proto.maxstack == 0 then return false end
	local trustTypes = trustTypesOpt == true or proto.isChecked == true
	local hasCandidate = false
	for _, insn in code do
		local op = insn.op
		if isPureMovable(insn) or (trustTypes and op == "gettablek" and insn.pureRecord) then
			hasCandidate = true
			break
		end
	end
	if not hasCandidate then return false end

	local form = Ssa.build(module, proto, false)
	local c1 = passGvn(module, proto, form, trustTypes)
	local c2 = passLicm(module, proto, form)
	return c1 or c2
end

return SsaOpt
