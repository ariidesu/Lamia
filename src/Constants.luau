--!strict
--!native

local Constants = {}

-- Ordered by descending dynamic frequency; single source of truth for opcode IDs and schemas.
local OP_NAMES = {
	"move",
	"forloop1",
	"add",
	"loadn",
	"call",
	"getupval",
	"gettable",
	"return",
	"muladd",
	"gettablek",
	"subk",
	"gettablen",
	"gettable2",
	"mul",
	"getimport",
	"settable",
	"settablek",
	"sub",
	"jumpifnoteqk",
	"addk_gettable",
	"addnumk",
	"addk",
	"jump",
	"move2",
	"jumpifnotlt",
	"callself",
	"getimport_call1",
	"addk_jump",
	"tailcall",
	"jumpifnot",
	"callnative2",
	"mul_gettablek",
	"getupval_move_load",
	"mulk_addk",
	"mulsub_settable",
	"mulsub",
	"gettable_settable",
	"jumpifnoteq",
	"jumpifnotge",
	"divrk",
	"callinternal",
	"getupval_gettablek",
	"muladdk",
	"subnumk",
	"forgloop2",
	"neg",
	"mul_settable",
	"getupval_move2",
	"newtable",
	"jumpif",
	"jumpifnotle",
	"jumpifnotne",
	"jumpifnotnek",
	"getglobal",
	"callnative1",
	"gettable_jeqk",
	"jumpifnotgtk",
	"add_gettable",
	"mul3",
	"gettablek2",
	"sub_gettablek2",
	"jumpifnotltk",
	"tailself",
	"loadv2",
	"div",
	"addnum",
	"forprep1",
	"settablen",
	"getimport_call2",
	"jumpifnotgt",
	"closure",
	"mod",
	"add_gettablek",
	"mulnumk",
	"jumpnumifnoteqk",
	"subk_callself1",
	"mulnum",
	"sub_gettablek",
	"getupval_move",
	"eq",
	"divk",
	"mulk",
	"move3",
	"gettable_jlt",
	"setlist",
	"self",
	"add_settablek",
	"callnative3",
	"mul_gettablek2",
	"forloop",
	"divnum",
	"gettablek_mul",
	"lt",
	"gettablek_pair",
	"divnumk",
	"subk_move",
	"add_gettablek2",
	"modk",
	"jumpifnotgek",
	"gt",
	"forgprep",
	"add_gettable2",
	"subrk",
	"mul_gettable",
	"add3",
	"jumpnumifnotgt",
	"len",
	"jumpnumifnotgtk",
	"setupval",
	"le",
	"ge",
	"sub_settable",
	"powk",
	"subnum",
	"jumpnumifnotltk",
	"concat",
	"callnative0",
	"pow",
	"eqnum",
	"modnumk",
	"forprep",
	"jumpifnotlek",
	"setglobal",
	"modnum",
	"jumpnumifnotne",
	"forgloop1",
	"jumpnumifnotlek",
	"ne",
	"duptable",
	"closeupvals",
	"newvararg",
	"getglobalreuse",
	"not",
	"jumpnumifnotge",
	"muladdnumk",
	"jumpnumifnotlt",
	"jumpnumifnotle",
	"jumpnumifnotgek",
	"idivk",
	"forgloop",
	"idiv",
	"getimport3",
	"jumpnumifnoteq",
	"jumpnumifnotnek",
	"nenum",
	"ltnum",
	"lenum",
	"gtnum",
	"genum",
	"idivnum",
	"pownum",
	"idivnumk",
	"pownumk",
	"loadnil",
	"loadbool",
	"loadk",
	"loadkx",
	"getglobalx",
	"setglobalx",
	"gettablekx",
	"settablekx",
	"selfx",
	"getimportx",
	"gettablen2",
	"nop",
}

local OP: { [string]: number } = {}
local OP_NAME: { [number]: string } = {}
for i, name in OP_NAMES do
	local id = i - 1
	OP[name] = id
	OP_NAME[id] = name
end

Constants.OP = OP
Constants.OP_NAME = OP_NAME
Constants.OP_COUNT = #OP_NAMES

local AD_FORM: { [string]: boolean } = {
	loadn = true,
	loadk = true,
	getglobal = true,
	setglobal = true,
	jump = true,
	jumpif = true,
	jumpifnot = true,
	closure = true,
	forprep = true,
	forloop = true,
	forprep1 = true,
	forloop1 = true,
	forgprep = true,
	forgloop = true,
	forgloop1 = true,
	forgloop2 = true,
}

-- Operand kinds: "r" = 0-based reg, "k" = constant index, "i" = 0-based index, "n" = raw u32.
local B_KIND: { [string]: string } = {
	move = "r",
	gettable = "r", settable = "r",
	gettablek = "r", gettablekx = "r",
	settablek = "r", settablekx = "r",
	gettablen = "r", settablen = "r",
	self = "r", selfx = "r",
	add = "r", sub = "r", mul = "r", div = "r", idiv = "r", mod = "r", pow = "r",
	addk = "r", subk = "r", mulk = "r", divk = "r", idivk = "r", modk = "r", powk = "r",
	addnum = "r", subnum = "r", mulnum = "r", divnum = "r", idivnum = "r", modnum = "r", pownum = "r",
	addnumk = "r", subnumk = "r", mulnumk = "r", divnumk = "r", idivnumk = "r", modnumk = "r", pownumk = "r",
	muladdnumk = "r",
	neg = "r", ["not"] = "r", len = "r", concat = "r",
	eq = "r", ne = "r", lt = "r", le = "r", gt = "r", ge = "r",
	eqnum = "r", nenum = "r", ltnum = "r", lenum = "r", gtnum = "r", genum = "r",
	jumpifnoteq = "r", jumpifnotne = "r", jumpifnotlt = "r", jumpifnotle = "r", jumpifnotgt = "r", jumpifnotge = "r",
	jumpifnoteqk = "r", jumpifnotnek = "r", jumpifnotltk = "r", jumpifnotlek = "r", jumpifnotgtk = "r", jumpifnotgek = "r",
	jumpnumifnoteq = "r", jumpnumifnotne = "r", jumpnumifnotlt = "r", jumpnumifnotle = "r", jumpnumifnotgt = "r", jumpnumifnotge = "r",
	jumpnumifnoteqk = "r", jumpnumifnotnek = "r", jumpnumifnotltk = "r", jumpnumifnotlek = "r", jumpnumifnotgtk = "r", jumpnumifnotgek = "r",
	setlist = "r", getglobalreuse = "r",
	muladd = "r", mulsub = "r", muladdk = "r", mulk_addk = "r", add3 = "r", mul3 = "r",
	gettable2 = "r", gettablek2 = "r", gettablen2 = "r", addk_gettable = "r", gettable_settable = "r",
	add_gettable = "r", mul_gettable = "r", add_gettable2 = "r",
	add_gettablek = "r", sub_gettablek = "r", mul_gettablek = "r", gettablek_mul = "r",
	sub_gettablek2 = "r", mul_gettablek2 = "r", add_gettablek2 = "r",
	add_settablek = "r", mul_settable = "r", sub_settable = "r", mulsub_settable = "r",
	move2 = "r", move3 = "r", subk_move = "r", subk_callself1 = "r", addk_jump = "r",
	gettable_jlt = "r", gettable_jeqk = "r", gettablek_pair = "r",
	getupval = "i", setupval = "i",
	getupval_gettablek = "i", getupval_move = "i", getupval_move2 = "i", getupval_move_load = "i",
	subrk = "k", divrk = "k",
	getimport = "k", getimportx = "k", getimport3 = "k",
	getimport_call1 = "k", getimport_call2 = "k",
	loadv2 = "k",
}

local C_KIND: { [string]: string } = {
	gettable = "r", settable = "r",
	add = "r", sub = "r", mul = "r", div = "r", idiv = "r", mod = "r", pow = "r",
	addnum = "r", subnum = "r", mulnum = "r", divnum = "r", idivnum = "r", modnum = "r", pownum = "r",
	subrk = "r", divrk = "r",
	concat = "r",
	eq = "r", ne = "r", lt = "r", le = "r", gt = "r", ge = "r",
	eqnum = "r", nenum = "r", ltnum = "r", lenum = "r", gtnum = "r", genum = "r",
	jumpifnoteq = "r", jumpifnotne = "r", jumpifnotlt = "r", jumpifnotle = "r", jumpifnotgt = "r", jumpifnotge = "r",
	jumpnumifnoteq = "r", jumpnumifnotne = "r", jumpnumifnotlt = "r", jumpnumifnotle = "r", jumpnumifnotgt = "r", jumpnumifnotge = "r",
	muladd = "r", mulsub = "r", muladdk = "r", add3 = "r", mul3 = "r",
	gettable2 = "r", addk_gettable = "r", gettable_settable = "r",
	getupval_move = "r", getupval_move2 = "r", getupval_move_load = "r",
	add_gettable = "r", mul_gettable = "r", add_gettable2 = "r",
	add_gettablek = "r", sub_gettablek = "r", mul_gettablek = "r", gettablek_mul = "r",
	sub_gettablek2 = "r", mul_gettablek2 = "r", add_gettablek2 = "r",
	add_settablek = "r", mul_settable = "r", sub_settable = "r", mulsub_settable = "r",
	move2 = "r", move3 = "r", subk_move = "r", loadv2 = "r",
	getimport_call1 = "r", gettable_jlt = "r",
	closure = "i", gettablen = "i", settablen = "i", gettablen2 = "i",
	loadk = "k", getglobal = "k", setglobal = "k",
	gettablek = "k", settablek = "k", self = "k", getimport = "k", getimport3 = "k",
	addk = "k", subk = "k", mulk = "k", divk = "k", idivk = "k", modk = "k", powk = "k",
	addnumk = "k", subnumk = "k", mulnumk = "k", divnumk = "k", idivnumk = "k", modnumk = "k", pownumk = "k",
	muladdnumk = "k",
	jumpifnoteqk = "k", jumpifnotnek = "k", jumpifnotltk = "k", jumpifnotlek = "k", jumpifnotgtk = "k", jumpifnotgek = "k",
	jumpnumifnoteqk = "k", jumpnumifnotnek = "k", jumpnumifnotltk = "k", jumpnumifnotlek = "k", jumpnumifnotgtk = "k", jumpnumifnotgek = "k",
	gettablek2 = "k", getupval_gettablek = "k", getimport_call2 = "k",
	mulk_addk = "k", subk_callself1 = "k", addk_jump = "k",
	gettable_jeqk = "k", gettablek_pair = "k",
}

local AUX_FMT: { [string]: string } = {
	loadkx = "k", getglobalx = "k", setglobalx = "k", getglobalreuse = "k",
	gettablekx = "k", settablekx = "k", selfx = "k",
	getimportx = "k", getimport3 = "k", duptable = "k",
	setlist = "n", forgloop = "n",
	gettablek2 = "k",
	gettablen2 = "i",
	addk_gettable = "k",
	add_gettablek = "k", sub_gettablek = "k", mul_gettablek = "k", gettablek_mul = "k",
	sub_gettablek2 = "k", mul_gettablek2 = "k", add_gettablek2 = "k",
	add_settablek = "k",
	getimport_call1 = "k",
	muladdk = "k", mulk_addk = "k",
	getupval_move_load = "k", subk_move = "k", loadv2 = "k", gettablek_pair = "k",
	muladd = "r", mulsub = "r", add3 = "r", mul3 = "r",
	gettable2 = "r", gettable_settable = "r",
	getupval_move = "r", getupval_move2 = "r",
	add_gettable = "r", mul_gettable = "r", add_gettable2 = "r",
	mul_settable = "r", sub_settable = "r", mulsub_settable = "r",
	move2 = "r", move3 = "r",
}

local AD_FORM_ID: { [number]: boolean } = {}
local B_KIND_ID: { [number]: string } = {}
local C_KIND_ID: { [number]: string } = {}
local AUX_FMT_ID: { [number]: string } = {}
for name, id in OP do
	if AD_FORM[name] then AD_FORM_ID[id] = true end
	if B_KIND[name] then B_KIND_ID[id] = B_KIND[name] end
	if C_KIND[name] then C_KIND_ID[id] = C_KIND[name] end
	if AUX_FMT[name] then AUX_FMT_ID[id] = AUX_FMT[name] end
end

Constants.AD_FORM = AD_FORM
Constants.AD_FORM_ID = AD_FORM_ID
Constants.B_KIND = B_KIND
Constants.B_KIND_ID = B_KIND_ID
Constants.C_KIND = C_KIND
Constants.C_KIND_ID = C_KIND_ID
Constants.AUX_FMT = AUX_FMT
Constants.AUX_FMT_ID = AUX_FMT_ID

export type EncodableInsn = {
	op: string,
	a: number?,
	b: number?,
	c: number?,
	aux: number?,
}

-- Packs hot constant-keyed ops into 1 word when the index fits, falling back to 2-word *x forms.
function Constants.encodeInsn(insn: EncodableInsn): (string, number, number, number, number?)
	local op: string = insn.op
	local a: number = insn.a or 0
	local b: number = insn.b or 0
	local c: number = insn.c or 0
	local aux: number? = insn.aux

	if op == "loadk" or op == "getglobal" or op == "setglobal" then
		local k = aux or 1
		if k <= 32768 then
			return op, a, 0, k - 1, nil
		end
		return op .. "x", a, 0, 0, k - 1
	elseif op == "gettablek" or op == "settablek" or op == "self" then
		local k = aux or 1
		if k <= 256 then
			return op, a, b, k - 1, nil
		end
		return op .. "x", a, b, 0, k - 1
	elseif op == "getimport" then
		local k1 = b
		local k2 = aux or 1
		if k2 <= 256 then
			return "getimport", a, k1 - 1, k2 - 1, nil
		end
		return "getimportx", a, k1 - 1, 0, k2 - 1
	end

	if B_KIND[op] == "k" then
		b -= 1
	end
	if C_KIND[op] == "k" then
		c -= 1
	end
	local fmt = AUX_FMT[op]
	if fmt == nil then
		return op, a, b, c, nil
	elseif fmt == "k" then
		return op, a, b, c, (aux or 1) - 1
	else
		return op, a, b, c, aux or 0
	end
end

Constants.MAGIC = 0x4C4D4941
Constants.VERSION = 14

Constants.K_NIL = 0
Constants.K_BOOLEAN = 1
Constants.K_NUMBER = 2
Constants.K_STRING = 3
Constants.K_TABLE = 5

return Constants
