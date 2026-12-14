--!strict
--!native

local IR = require("./IR")

type Constant = IR.Constant

local ConstantPool = {}
-- Sentinel distinguishes -0.0 from 0.0 in table keys; NaN is never deduplicated.
local NEGATIVE_ZERO = newproxy(false)
type PoolKey = boolean | number | string | IR.TableTemplate | typeof(NEGATIVE_ZERO)

export type Pool = {
	constants: { Constant },
	index: { [PoolKey]: number }?,
	indexed: number,
}

local function key(value: Constant): PoolKey
	if type(value) == "number" and value == 0 and 1 / value < 0 then return NEGATIVE_ZERO end
	return value :: PoolKey
end

function ConstantPool.new(constants: { Constant }): Pool
	return { constants = constants, index = nil, indexed = 0 }
end

function ConstantPool.intern(pool: Pool, value: Constant): number
	local constants = pool.constants
	if value ~= value then
		local at = #constants + 1
		constants[at] = value
		return at
	end
	local map: { [PoolKey]: number }
	if pool.index == nil then
		map = {}
		pool.index = map
	else
		map = pool.index
	end
	for at = pool.indexed + 1, #constants do
		local existing = constants[at]
		if existing ~= nil and existing == existing then
			local k = key(existing)
			if map[k] == nil then map[k] = at end
		end
	end
	pool.indexed = #constants
	local k = key(value)
	local at = map[k]
	if at ~= nil then return at end
	at = #constants + 1
	constants[at] = value
	map[k] = at
	pool.indexed = at
	return at
end

return ConstantPool
