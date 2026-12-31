--!strict
--!native

local IR = require("./IR")

local math_max = math.max
local math_min = math.min

type Module = IR.Module
type Proto = IR.Proto
type Insn = IR.Insn

local Operands = {}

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
	jumpnumifnoteq = true, jumpnumifnotne = true, jumpnumifnotlt = true, jumpnumifnotle = true,
	jumpnumifnotgt = true, jumpnumifnotge = true,
}
local USE_B_ONLY: { [string]: boolean } = {
	jumpifnoteqk = true, jumpifnotnek = true, jumpifnotltk = true, jumpifnotlek = true, jumpifnotgtk = true, jumpifnotgek = true,
	jumpnumifnoteqk = true, jumpnumifnotnek = true, jumpnumifnotltk = true, jumpnumifnotlek = true,
	jumpnumifnotgtk = true, jumpnumifnotgek = true,
}
local USE_A_ONLY: { [string]: boolean } = {
	setglobal = true, setupval = true, jumpif = true, jumpifnot = true,
}
local NATIVE_ARGS: { [string]: number } = { callnative0 = 0, callnative1 = 1, callnative2 = 2, callnative3 = 3 }

local function push(list: { number }, r: number?, maxstack: number)
	if r ~= nil and r >= 0 and r < maxstack then
		list[#list + 1] = r
	end
end
local function pushRange(list: { number }, first: number?, last: number?, maxstack: number)
	if first == nil or last == nil then return end
	for r = math_max(first, 0), math_min(last, maxstack - 1) do
		list[#list + 1] = r
	end
end

function Operands.of(module: Module, maxstack: number, insn: Insn): ({ number }, { number })
	local uses, defs = {}, {}
	local op = insn.op
	local a, b, c = insn.a, insn.b, insn.c
	if op == "nop" or op == "jump" then
		return uses, defs
	elseif DEF_A_ONLY[op] then
		push(defs, a, maxstack)
	elseif USE_B_DEF_A[op] then
		push(uses, b, maxstack)
		push(defs, a, maxstack)
	elseif USE_BC_DEF_A[op] then
		push(uses, b, maxstack)
		push(uses, c, maxstack)
		push(defs, a, maxstack)
	elseif USE_A_ONLY[op] then
		push(uses, a, maxstack)
	elseif USE_BC_ONLY[op] then
		push(uses, b, maxstack)
		push(uses, c, maxstack)
	elseif USE_B_ONLY[op] then
		push(uses, b, maxstack)
	elseif op == "settablek" or op == "settablen" then
		push(uses, a, maxstack)
		push(uses, b, maxstack)
	elseif op == "settable" then
		push(uses, a, maxstack)
		push(uses, b, maxstack)
		push(uses, c, maxstack)
	elseif op == "call" or op == "callinternal" or op == "callself" or NATIVE_ARGS[op] ~= nil then
		local args = NATIVE_ARGS[op]
		if args ~= nil then
			pushRange(uses, a, (a :: number) + args, maxstack)
		else
			local firstUse = if op == "callself" then (a :: number) + 1 else a
			pushRange(uses, firstUse, if b == 0 then maxstack - 1 else (a :: number) + (b :: number) - 1, maxstack)
		end
		if c == 0 then
			pushRange(defs, a, maxstack - 1, maxstack)
		elseif (c :: number) > 1 then
			pushRange(defs, a, (a :: number) + (c :: number) - 2, maxstack)
		end
	elseif op == "tailcall" or op == "tailself" then
		local firstUse = if op == "tailself" then (a :: number) + 1 else a
		pushRange(uses, firstUse, if b == 0 then maxstack - 1 else (a :: number) + (b :: number) - 1, maxstack)
	elseif op == "return" then
		pushRange(uses, a, if b == 0 then maxstack - 1 else (a :: number) + (b :: number) - 2, maxstack)
	elseif op == "muladdnumk" then
		push(uses, a, maxstack)
		push(uses, b, maxstack)
		push(defs, a, maxstack)
	elseif op == "subrk" or op == "divrk" then
		push(uses, c, maxstack)
		push(defs, a, maxstack)
	elseif op == "self" then
		push(uses, b, maxstack)
		pushRange(defs, a, (a :: number) + 1, maxstack)
	elseif op == "setlist" then
		push(uses, a, maxstack)
		pushRange(uses, b, if c == 0 then maxstack - 1 else (b :: number) + (c :: number) - 2, maxstack)
	elseif op == "concat" then
		pushRange(uses, b, c, maxstack)
		push(defs, a, maxstack)
	elseif op == "closure" then
		if c ~= nil then
			local child = module.protos[c + 1]
			if child ~= nil then
				for _, desc in child.upvals do
					if desc.kind == "local" then push(uses, desc.index, maxstack) end
				end
			end
		end
		push(defs, a, maxstack)
	elseif op == "closeupvals" then
		pushRange(uses, a, maxstack - 1, maxstack)
	elseif op == "newvararg" then
		pushRange(defs, a, if b == 0 then maxstack - 1 else (a :: number) + (b :: number) - 2, maxstack)
	elseif op == "forprep" then
		pushRange(uses, a, (a :: number) + 2, maxstack)
		pushRange(defs, a, (a :: number) + 2, maxstack)
	elseif op == "forprep1" then
		pushRange(uses, a, (a :: number) + 1, maxstack)
		pushRange(defs, a, (a :: number) + 1, maxstack)
	elseif op == "forloop" then
		pushRange(uses, a, (a :: number) + 2, maxstack)
	elseif op == "forloop1" then
		pushRange(uses, a, (a :: number) + 1, maxstack)
	elseif op == "forgprep" or op == "forgloop" or op == "forgloop1" or op == "forgloop2" then
		pushRange(uses, a, (a :: number) + 2, maxstack)
	elseif op == "getupval_move" then
		push(uses, insn.aux, maxstack)
		push(defs, a, maxstack)
		push(defs, c, maxstack)
	elseif op == "getupval_move2" then
		push(uses, c, maxstack)
		push(uses, insn.aux, maxstack)
		pushRange(defs, a, (a :: number) + 2, maxstack)
	elseif op == "getupval_move_load" then
		push(uses, c, maxstack)
		pushRange(defs, a, (a :: number) + 2, maxstack)
	elseif op == "move2" then
		push(uses, b, maxstack)
		push(uses, insn.aux, maxstack)
		push(defs, a, maxstack)
		push(defs, c, maxstack)
	elseif op == "move3" then
		push(uses, b, maxstack)
		push(uses, c, maxstack)
		push(uses, insn.aux, maxstack)
		pushRange(defs, a, (a :: number) + 2, maxstack)
	elseif op == "loadv2" then
		push(defs, a, maxstack)
		push(defs, c, maxstack)
	elseif op == "gettable2" or op == "muladd" or op == "mulsub" or op == "add3" or op == "mul3"
		or op == "add_gettable" or op == "mul_gettable" or op == "add_gettable2" then
		push(uses, b, maxstack)
		push(uses, c, maxstack)
		push(uses, insn.aux, maxstack)
		push(defs, a, maxstack)
	elseif op == "muladdk" or op == "add_gettablek" or op == "addk_gettable" or op == "fastcall2" then
		push(uses, b, maxstack)
		push(uses, c, maxstack)
		push(defs, a, maxstack)
	elseif op == "gettablek2" or op == "gettablen2" or op == "mulk_addk" or op == "addk_jump"
		or op == "fastcall1" or op == "fastcall2k" then
		push(uses, b, maxstack)
		push(defs, a, maxstack)
	elseif op == "gettablek_pair" then
		push(uses, b, maxstack)
		pushRange(defs, a, (a :: number) + 1, maxstack)
	elseif op == "subk_move" then
		push(uses, b, maxstack)
		push(uses, c, maxstack)
		pushRange(defs, a, (a :: number) + 1, maxstack)
	elseif op == "add_settablek" or op == "gettable_settable"
		or op == "mul_settable" or op == "sub_settable" or op == "mulsub_settable" then
		push(uses, a, maxstack)
		push(uses, b, maxstack)
		push(uses, c, maxstack)
		push(uses, insn.aux, maxstack)
	elseif op == "gettable_jlt" then
		push(uses, a, maxstack)
		push(uses, b, maxstack)
		push(uses, c, maxstack)
	elseif op == "gettable_jeqk" or op == "fastcall_void2" then
		push(uses, a, maxstack)
		push(uses, b, maxstack)
	elseif op == "fastcall_void3" then
		pushRange(uses, a, (a :: number) + 2, maxstack)
	elseif op == "fastcall3" then
		local rc = insn.aux or 1
		pushRange(uses, b, (b :: number) + 2, maxstack)
		pushRange(defs, a, (a :: number) + rc - 1, maxstack)
	elseif op == "getimport_call1" then
		push(uses, c, maxstack)
		push(defs, a, maxstack)
	elseif op == "getimport_call2" then
		pushRange(uses, (a :: number) + 1, (a :: number) + 2, maxstack)
		push(defs, a, maxstack)
	end
	return uses, defs
end

-- Loop back-edge writes occur only on the taken edge, kept separate from fallthrough defs.
function Operands.loopWrites(insn: Insn): (number?, number?)
	local op, a = insn.op, insn.a
	if a == nil then return nil, nil end
	if op == "forloop1" then return a, a + 2 end
	if op == "forloop" then return a, a + 3 end
	if op == "forgloop1" then return a + 2, a + 3 end
	if op == "forgloop2" then return a + 2, a + 4 end
	if op == "forgloop" then return a + 2, a + 2 + (insn.aux or 0) end
	return nil, nil
end

function Operands.captured(module: Module, proto: Proto): { [number]: boolean }
	local captured: { [number]: boolean } = {}
	for _, insn in proto.code do
		if insn.op == "closure" and insn.c ~= nil then
			local child = module.protos[insn.c + 1]
			if child ~= nil then
				for _, desc in child.upvals do
					if desc.kind == "local" then captured[desc.index] = true end
				end
			end
		end
	end
	return captured
end

return Operands
