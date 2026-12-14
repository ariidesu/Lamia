--!strict
--!native

local Constants = require("./Constants")
local Buffer = require("./Buffer")
local IR = require("./IR")

type Insn = IR.Insn
type Proto = IR.Proto
type Module = IR.Module

local Assembler = {}

local OP = Constants.OP
local AD_FORM = Constants.AD_FORM
local encodeInsn = Constants.encodeInsn

local function pack(name: string, a: number, b: number, c: number): number
	local op = OP[name]
	if op == nil then
		error(`Assembler: unknown opcode '{name}'`)
	end
	local word = op + a * 256

	if AD_FORM[name] then
		local d = c
		if d < 0 then
			d += 65536
		end
		word += d * 65536
	else
		word += b * 65536 + c * 16777216
	end
	return word
end

local function computeWordCount(code: { Insn }): number
	local w = 0
	for _, insn in code do
		local _, _, _, _, aux = encodeInsn(insn)
		w += if aux ~= nil then 2 else 1
	end
	return w
end

local function assembleProto(proto: Proto, buf: Buffer.Buffer)
	Buffer.writeu32(buf, proto.numparams)
	Buffer.writeu8(buf, if proto.isvararg then 1 else 0)
	Buffer.writeu32(buf, proto.maxstack)

	Buffer.writeu32(buf, proto.numupvals)
	for i = 1, proto.numupvals do
		local uv = proto.upvals[i]
		Buffer.writeu8(buf, if uv.kind == "local" then 0 else 1)
		Buffer.writeu32(buf, uv.index)
	end

	local code = proto.code
	local totalWords = computeWordCount(code)

	-- Jump offsets are relative to pc + 1; lines are run-length encoded and jumps are sparse.
	local jumpOffsets = table.create(#code, 0)

	Buffer.writeu32(buf, totalWords)
	for i, insn in code do
		if insn.target then
			jumpOffsets[i] = insn.target - i - 1
		end
		local name, a, b, c, aux = encodeInsn(insn)
		Buffer.writeu32(buf, pack(name, a, b, c))
		if aux ~= nil then
			Buffer.writeu32(buf, aux)
		end
	end

	Buffer.writeu32(buf, #code)
	local runs: { number } = {}
	local runLine, runLength = nil :: number?, 0
	for _, insn in code do
		local line = insn.line or 0
		if line == runLine then
			runLength += 1
		else
			if runLine ~= nil then
				runs[#runs + 1] = runLine
				runs[#runs + 1] = runLength
			end
			runLine, runLength = line, 1
		end
	end
	if runLine ~= nil then
		runs[#runs + 1] = runLine
		runs[#runs + 1] = runLength
	end
	Buffer.writeu32(buf, #runs // 2)
	for _, value in runs do
		Buffer.writeu32(buf, value)
	end

	local jumps = 0
	for i = 1, #code do
		if jumpOffsets[i] ~= 0 then jumps += 1 end
	end
	Buffer.writeu32(buf, jumps)
	for i = 1, #code do
		local offset = jumpOffsets[i]
		if offset ~= 0 then
			Buffer.writeu32(buf, i)
			Buffer.writei32(buf, offset)
		end
	end
end

function Assembler.assemble(module: Module): buffer
	local buf = Buffer.writer()

	Buffer.writeu32(buf, Constants.MAGIC)
	Buffer.writeu8(buf, Constants.VERSION)

	Buffer.writeu32(buf, #module.constants)
	local function writeScalar(value: IR.ScalarConstant)
		if value == nil then
			Buffer.writeu8(buf, Constants.K_NIL)
		elseif type(value) == "boolean" then
			Buffer.writeu8(buf, Constants.K_BOOLEAN)
			Buffer.writeu8(buf, if value then 1 else 0)
		elseif type(value) == "number" then
			Buffer.writeu8(buf, Constants.K_NUMBER)
			Buffer.writef64(buf, value)
		elseif type(value) == "string" then
			Buffer.writeu8(buf, Constants.K_STRING)
			Buffer.writestring(buf, value)
		else
			error(`Assembler: unsupported scalar constant type '{type(value)}'`)
		end
	end
	for _, k in module.constants do
		if type(k) == "table" and k.kind == "tableTemplate" then
			Buffer.writeu8(buf, Constants.K_TABLE)
			Buffer.writeu32(buf, #k.entries)
			for _, entry in k.entries do
				Buffer.writestring(buf, entry.key)
				writeScalar(entry.value)
			end
		else
			writeScalar(k :: IR.ScalarConstant)
		end
	end

	Buffer.writeu32(buf, #module.protos)
	Buffer.writeu32(buf, module.mainId)
	for _, proto in module.protos do
		assembleProto(proto, buf)
	end

	return Buffer.finish(buf)
end

return Assembler
