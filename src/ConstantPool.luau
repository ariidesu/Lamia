--!strict

local ConstantPool = {}
-- Sentinel distinguishes -0.0 from 0.0 in table keys; NaN is never deduplicated.
local NEGATIVE_ZERO = {}

export type Pool = {
	constants: { any },
	index: { [any]: number }?,
	indexed: number,
}

local function key(value: any): any
	if value == 0 and 1 / value < 0 then return NEGATIVE_ZERO end
	return value
end

function ConstantPool.new(constants: { any }): Pool
	return { constants = constants, index = nil, indexed = 0 }
end

function ConstantPool.intern(pool: Pool, value: any): number
	local constants = pool.constants
	if value ~= value then
		local at = #constants + 1
		constants[at] = value
		return at
	end
	local index = pool.index
	if index == nil then
		index = {}
		pool.index = index
	end
	for at = pool.indexed + 1, #constants do
		local existing = constants[at]
		if existing ~= nil and existing == existing then
			local k = key(existing)
			if index[k] == nil then index[k] = at end
		end
	end
	pool.indexed = #constants
	local k = key(value)
	local at = index[k]
	if at ~= nil then return at end
	at = #constants + 1
	constants[at] = value
	index[k] = at
	pool.indexed = at
	return at
end

return ConstantPool
