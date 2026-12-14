--!strict
--!native

local Buffer = {}

export type Buffer = {
	data: buffer,
	size: number,
	cursor: number,
}

local function nextpow2(n: number): number
	local p = 16
	while p < n do
		p *= 2
	end
	return p
end

function Buffer.writer(): Buffer
	return {
		data = buffer.create(16),
		size = 16,
		cursor = 0,
	}
end

function Buffer.reader(data: buffer): Buffer
	return {
		data = data,
		size = buffer.len(data),
		cursor = 0,
	}
end

function Buffer.reserve(self: Buffer, extra: number)
	local needed = self.cursor + extra
	if needed <= self.size then
		return
	end
	local newsize = nextpow2(needed)
	local grown = buffer.create(newsize)
	buffer.copy(grown, 0, self.data, 0, self.cursor)
	self.data = grown
	self.size = newsize
end

function Buffer.finish(self: Buffer): buffer
	local out = buffer.create(self.cursor)
	buffer.copy(out, 0, self.data, 0, self.cursor)
	return out
end

function Buffer.writeu8(self: Buffer, n: number)
	Buffer.reserve(self, 1)
	buffer.writeu8(self.data, self.cursor, n)
	self.cursor += 1
end

function Buffer.writeu32(self: Buffer, n: number)
	Buffer.reserve(self, 4)
	buffer.writeu32(self.data, self.cursor, n)
	self.cursor += 4
end

function Buffer.writei32(self: Buffer, n: number)
	Buffer.reserve(self, 4)
	buffer.writei32(self.data, self.cursor, n)
	self.cursor += 4
end

function Buffer.writef64(self: Buffer, n: number)
	Buffer.reserve(self, 8)
	buffer.writef64(self.data, self.cursor, n)
	self.cursor += 8
end

function Buffer.writestring(self: Buffer, s: string)
	local len = #s
	Buffer.writeu32(self, len)
	Buffer.reserve(self, len)
	buffer.writestring(self.data, self.cursor, s, len)
	self.cursor += len
end

function Buffer.readu8(self: Buffer): number
	local v = buffer.readu8(self.data, self.cursor)
	self.cursor += 1
	return v
end

function Buffer.readu32(self: Buffer): number
	local v = buffer.readu32(self.data, self.cursor)
	self.cursor += 4
	return v
end

function Buffer.readi32(self: Buffer): number
	local v = buffer.readi32(self.data, self.cursor)
	self.cursor += 4
	return v
end

function Buffer.readf64(self: Buffer): number
	local v = buffer.readf64(self.data, self.cursor)
	self.cursor += 8
	return v
end

function Buffer.readstring(self: Buffer): string
	local len = Buffer.readu32(self)
	local s = buffer.readstring(self.data, self.cursor, len)
	self.cursor += len
	return s
end

function Buffer.eof(self: Buffer): boolean
	return self.cursor >= self.size
end

return Buffer
