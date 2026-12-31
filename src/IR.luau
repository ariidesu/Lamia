--!strict
--!native

local Syntax = require("./vendor/LuauParser/Syntax")
local TypeInfo = require("./TypeInfo")

export type ScalarConstant = nil | boolean | number | string

export type TableTemplateEntry = {
	key: string,
	value: ScalarConstant,
}

export type TableTemplate = {
	kind: "tableTemplate",
	entries: { TableTemplateEntry },
}

export type Constant = ScalarConstant | TableTemplate

export type UpvalDesc = {
	kind: "local" | "upval",
	index: number,
}

export type Insn = {
	op: string,
	a: number?,
	b: number?,
	c: number?,
	aux: number?,
	target: number?,
	note: string?,
	line: number?,
	typeHint: TypeInfo.Type?,
	loopTypeHints: { TypeInfo.Type }?,
	pureRecord: boolean?,
	_tref: Insn?,
	__internal: boolean?,
}

export type FastExprNode = {
	tag: number,
	a: number?,
	b: number?,
	c: number?,
	list: { number }?,
	list2: { number }?,
}

export type FastCtrlNode = {
	tag: number,
	a: number?,
	b: number?,
	c: number?,
	d: number?,
	e: number?,
	line: number?,
	list: { number }?,
}

export type FastPlan = {
	exprs: { FastExprNode },
	ctrls: { FastCtrlNode },
	rootCtrl: number,
	firstLine: number,
	flags: number,
}

export type Proto = {
	id: number,
	numparams: number,
	isvararg: boolean,
	maxstack: number,
	numupvals: number,
	code: { Insn },
	upvals: { UpvalDesc },
	debugname: string?,
	selfupval: number?,
	isNative: boolean?,
	isChecked: boolean?,
	paramTypes: { TypeInfo.Type? }?,
	paramTypeStrs: { string? }?,
	localTypeStrs: { [number]: string }?,
	returnType: TypeInfo.Type?,
	returnTypeStr: string?,
	fastPlan: FastPlan?,
	__upvalCache: { [Syntax.AstLocal]: number }?,
}

export type Module = {
	mainId: number,
	protos: { Proto },
	constants: { Constant },
	nativeModule: boolean?,
	strictMode: boolean?,
	hasTypes: boolean?,
	hasEnvEscape: boolean?,
	usesFenv: boolean?,
	usedStdlibRoots: { string }?,
}

return {}
