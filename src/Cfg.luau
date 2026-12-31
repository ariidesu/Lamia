--!strict
--!native

local IR = require("./IR")

local table_create = table.create
local table_insert = table.insert

type Proto = IR.Proto

local Cfg = {}

export type Graph = {
	count: number,
	starts: { number },
	finishes: { number },
	blockOf: { number },
	succ: { { number } },
	pred: { { number } },
}

local TERMINATOR: { [string]: boolean } = { ["return"] = true, tailcall = true, tailself = true }
local UNCONDITIONAL: { [string]: boolean } = { jump = true, forprep = true, forprep1 = true, forgprep = true }

function Cfg.build(proto: Proto): Graph
	local code = proto.code
	local n = #code
	local leader = table_create(n + 1, false)
	if n > 0 then leader[1] = true end
	for pc, insn in code do
		local t = insn.target
		if t ~= nil and t >= 1 and t <= n then leader[t] = true end
		if (t ~= nil or TERMINATOR[insn.op]) and pc < n then leader[pc + 1] = true end
	end
	local starts: { number }, finishes: { number }, blockOf: { number } = {}, {}, table_create(n, 0)
	local count = 0
	for pc = 1, n do
		if leader[pc] then
			if count > 0 then finishes[count] = pc - 1 end
			count += 1
			starts[count] = pc
		end
		blockOf[pc] = count
	end
	if count > 0 then finishes[count] = n end
	local succ: { { number } } = {}
	local pred: { { number } } = {}
	for b = 1, count do
		succ[b] = {}
		pred[b] = {}
	end
	local function edge(from: number, toPc: number?)
		if toPc == nil or toPc < 1 or toPc > n then return end
		local to = blockOf[toPc]
		table_insert(succ[from], to)
		table_insert(pred[to], from)
	end
	for b = 1, count do
		local last = finishes[b]
		local insn = code[last]
		local op = insn.op
		if TERMINATOR[op] then
		elseif UNCONDITIONAL[op] then
			edge(b, insn.target)
		elseif insn.target ~= nil then
			edge(b, last + 1)
			edge(b, insn.target)
		else
			edge(b, last + 1)
		end
	end
	return { count = count, starts = starts, finishes = finishes, blockOf = blockOf, succ = succ, pred = pred }
end

function Cfg.reversePostorder(graph: Graph): { number }
	local order: { number } = {}
	if graph.count == 0 then return order end
	local seen: { [number]: boolean } = {}
	local stack, cursor = { 1 }, { 1 }
	seen[1] = true
	while #stack > 0 do
		local b = stack[#stack]
		local i = cursor[#cursor]
		local s = graph.succ[b][i]
		if s ~= nil then
			cursor[#cursor] = i + 1
			if not seen[s] then
				seen[s] = true
				stack[#stack + 1] = s
				cursor[#cursor + 1] = 1
			end
		else
			order[#order + 1] = b
			stack[#stack] = nil
			cursor[#cursor] = nil
		end
	end
	local n = #order
	for i = 1, n // 2 do
		order[i], order[n - i + 1] = order[n - i + 1], order[i]
	end
	return order
end

return Cfg
