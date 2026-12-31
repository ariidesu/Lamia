--!strict
--!native

local IR = require("./IR")
local Cfg = require("./Cfg")
local Operands = require("./Operands")

local table_clone = table.clone
local table_create = table.create
local table_insert = table.insert
local table_remove = table.remove

type Module = IR.Module
type Proto = IR.Proto

local Ssa = {}

export type Phi = { value: number, args: { [number]: number } }
export type Form = {
	graph: Cfg.Graph,
	rpo: { number },
	idom: { [number]: number },
	pinned: { [number]: boolean },
	phis: { [number]: { [number]: Phi } },
	uses: { [number]: { [number]: number } },
	defs: { [number]: { [number]: number } },
	valueBlock: { [number]: number },
	valuePc: { [number]: number },
	values: number,
	reaching: { [number]: { [number]: number } }?,
}

local function dominators(graph: Cfg.Graph, rpo: { number }): { [number]: number }
	local index: { [number]: number } = {}
	for i, b in rpo do index[b] = i end
	local idom: { [number]: number } = {}
	if #rpo == 0 then return idom end
	idom[rpo[1]] = rpo[1]
	local function intersect(x: number, y: number): number
		while x ~= y do
			while index[x] > index[y] do x = idom[x] end
			while index[y] > index[x] do y = idom[y] end
		end
		return x
	end
	local changed = true
	while changed do
		changed = false
		for i = 2, #rpo do
			local b = rpo[i]
			local new: number? = nil
			for _, p in graph.pred[b] do
				if idom[p] ~= nil then
					new = if new == nil then p else intersect(p, new)
				end
			end
			if new ~= nil and idom[b] ~= new then
				idom[b] = new
				changed = true
			end
		end
	end
	return idom
end

function Ssa.build(module: Module, proto: Proto, recordReaching: boolean?): Form
	local code = proto.code
	local maxstack = proto.maxstack
	local graph = Cfg.build(proto)
	local rpo = Cfg.reversePostorder(graph)
	local idom = dominators(graph, rpo)
	local reachable: { [number]: boolean } = {}
	for _, b in rpo do reachable[b] = true end

	-- Captured and loop-managed registers stay out of SSA because closures or back-edges mutate them outside normal defs.
	local pinned = Operands.captured(module, proto)
	for _, insn in code do
		local first, last = Operands.loopWrites(insn)
		if first ~= nil then
			for r = insn.a :: number, last :: number do pinned[r] = true end
		end
		local op = insn.op
		if op == "forprep" or op == "forprep1" or op == "forgprep" then
			for r = insn.a :: number, (insn.a :: number) + 3 do pinned[r] = true end
		end
	end

	local frontier: { [number]: { [number]: boolean } } = {}
	for _, b in rpo do frontier[b] = {} end
	for _, b in rpo do
		local preds = graph.pred[b]
		if #preds >= 2 then
			for _, p in preds do
				if reachable[p] then
					local runner = p
					while runner ~= idom[b] do
						frontier[runner][b] = true
						if runner == idom[runner] then break end
						runner = idom[runner]
					end
				end
			end
		end
	end

	local emptyNums: { number } = {}
	local useList: { { number } } = table_create(#code, emptyNums)
	local defList: { { number } } = table_create(#code, emptyNums)
	local defBlocks: { [number]: { [number]: boolean } } = {}
	for pc, insn in code do
		local uses, defs = Operands.of(module, maxstack, insn)
		useList[pc], defList[pc] = uses, defs
		local b = graph.blockOf[pc]
		if reachable[b] then
			for _, r in defs do
				if not pinned[r] then
					local set = defBlocks[r]
					if set == nil then set = {}; defBlocks[r] = set end
					set[b] = true
				end
			end
		end
	end

	local phis: { [number]: { [number]: Phi } } = {}
	local valueBlock: { [number]: number } = {}
	local valuePc: { [number]: number } = {}
	local values = 0
	local function newValue(block: number, pc: number): number
		values += 1
		valueBlock[values] = block
		valuePc[values] = pc
		return values
	end
	for r, blocks in defBlocks do
		local work: { number } = {}
		for b in blocks do work[#work + 1] = b end
		local placed: { [number]: boolean } = {}
		while #work > 0 do
			local b = table_remove(work) :: number
			for f in frontier[b] do
				if not placed[f] then
					placed[f] = true
					local row = phis[f]
					if row == nil then row = {}; phis[f] = row end
					row[r] = { value = 0, args = {} }
					if not blocks[f] then work[#work + 1] = f end
				end
			end
		end
	end

	local children: { [number]: { number } } = {}
	for _, b in rpo do children[b] = {} end
	for _, b in rpo do
		local d = idom[b]
		if d ~= nil and d ~= b then table_insert(children[d], b) end
	end
	local current: { [number]: number } = {}
	for r = 0, maxstack - 1 do
		if not pinned[r] then current[r] = newValue(0, 0) end
	end
	local usesOut: { [number]: { [number]: number } } = {}
	local reachingOut: { [number]: { [number]: number } }? = if recordReaching then {} else nil
	local defsOut: { [number]: { [number]: number } } = {}
	local function rename(b: number)
		local saved: { [number]: number } = {}
		local row = phis[b]
		if row then
			for r, phi in row do
				phi.value = newValue(b, 0)
				if saved[r] == nil then saved[r] = current[r] end
				current[r] = phi.value
			end
		end
		for pc = graph.starts[b], graph.finishes[b] do
			local reach = reachingOut
			if reach ~= nil then reach[pc] = table_clone(current) end
			local u = {}
			for _, r in useList[pc] do
				if not pinned[r] then u[r] = current[r] end
			end
			usesOut[pc] = u
			local d = {}
			for _, r in defList[pc] do
				if not pinned[r] then
					local v = newValue(b, pc)
					d[r] = v
					if saved[r] == nil then saved[r] = current[r] end
					current[r] = v
				end
			end
			defsOut[pc] = d
		end
		for _, s in graph.succ[b] do
			local srow = phis[s]
			if srow then
				for r, phi in srow do phi.args[b] = current[r] end
			end
		end
		for _, child in children[b] do rename(child) end
		for r, v in saved do current[r] = v end
	end
	if #rpo > 0 then rename(rpo[1]) end

	return {
		graph = graph, rpo = rpo, idom = idom, pinned = pinned, phis = phis,
		uses = usesOut, defs = defsOut, valueBlock = valueBlock, valuePc = valuePc, values = values,
		reaching = reachingOut,
	}
end

function Ssa.verify(form: Form): string?
	local graph, idom = form.graph, form.idom
	local function dominates(a: number, b: number): boolean
		if a == 0 then return true end
		local x = b
		while true do
			if x == a then return true end
			local up = idom[x]
			if up == nil or up == x then return false end
			x = up
		end
	end
	for _, b in form.rpo do
		for pc = graph.starts[b], graph.finishes[b] do
			for r, v in form.uses[pc] or {} do
				if v == nil then return `pc {pc}: register {r} has no value` end
				local db, dpc = form.valueBlock[v], form.valuePc[v]
				if db == b then
					if dpc ~= 0 and dpc >= pc then return `pc {pc}: register {r} read before its definition at {dpc}` end
				elseif not dominates(db, b) then
					return `pc {pc}: register {r} value from block {db} does not dominate block {b}`
				end
			end
		end
		local row = form.phis[b]
		if row then
			for r, phi in row do
				for _, p in graph.pred[b] do
					if idom[p] ~= nil or p == form.rpo[1] then
						local v = phi.args[p]
						if v == nil then return `block {b}: phi for register {r} missing argument from block {p}` end
						if not dominates(form.valueBlock[v], p) then
							return `block {b}: phi argument for register {r} from block {p} is not dominated by its definition`
						end
					end
				end
			end
		end
	end
	return nil
end

return Ssa
