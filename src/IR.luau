--!strict

export type Insn = {
	op: string,
	a: number?,
	b: number?,
	c: number?,
	aux: number?,
	target: number?,
	note: any?,
	line: number?,
}

export type Proto = {
	id: number,
	numparams: number,
	isvararg: boolean,
	maxstack: number,
	numupvals: number,
	code: { Insn },
	upvals: { { kind: string, index: number } },
	debugname: string?,
	selfupval: number?,
}

export type Module = {
	mainId: number,
	protos: { Proto },
	constants: { any },
}

return {}
