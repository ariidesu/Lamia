--!strict
--!native

local pcall = pcall
local setmetatable = setmetatable
local tonumber = tonumber
local tostring = tostring
local coroutine_create = coroutine.create
local coroutine_running = coroutine.running
local coroutine_wrap = coroutine.wrap
local table_unpack = table.unpack

local Env = {}

-- Guest Luau environments and functions carry arbitrary dynamically-typed guest values.
export type EnvTable = { [any]: any }
export type GuestFn = (...any) -> ...any
export type LoaderFn = (source: string, chunkname: string?, env: EnvTable) -> GuestFn
export type FenvHooks = {
	getEnv: (fn: GuestFn) -> EnvTable?,
	setEnv: (fn: GuestFn, env: EnvTable) -> (),
	currentEnv: () -> EnvTable?,
	cellAtLevel: (level: number) -> { EnvTable }?,
}
export type VmHooks = {
	depthSnapshot: () -> (number, number),
	resetDepth: (d: number, e: number) -> (),
	decorateError: (msg: any) -> any,
}

function Env.new(
	overrides: { [string]: any }?,
	loader: LoaderFn?,
	positionFn: (() -> string)?,
	markError: (() -> ())?,
	fenv: FenvHooks?,
	vm: VmHooks?
): EnvTable
	local env: EnvTable = {
		print = print,
		type = type,
		typeof = typeof,
		tostring = tostring,
		tonumber = tonumber,
		pairs = pairs,
		ipairs = ipairs,
		next = next,
		select = select,
		setmetatable = setmetatable,
		getmetatable = getmetatable,
		rawget = rawget,
		rawset = rawset,
		rawequal = rawequal,
		rawlen = rawlen,
		unpack = table_unpack,
		newproxy = newproxy,

		string = string,
		table = table,
		math = math,
		coroutine = coroutine,
		bit32 = bit32,
		utf8 = utf8,
		os = os,
		buffer = buffer,
		vector = vector,
	}

	do
		-- Track only VM-created coroutines so coroutine.running() hides the host main thread.
		local ourThreads: { [thread]: boolean } = {}
		setmetatable(ourThreads, { __mode = "k" })
		local co: { [string]: any } = {}
		for k, v in coroutine :: any do
			co[k] = v
		end
		co.create = function(f: GuestFn): thread
			local t = coroutine_create(f)
			ourThreads[t] = true
			return t
		end
		co.wrap = function(f: GuestFn): GuestFn
			if type(f) ~= "function" then
				return coroutine_wrap(f)
			end
			return coroutine_wrap(function(...: any): ...any
				ourThreads[coroutine_running()] = true
				return f(...)
			end)
		end
		co.running = function(): thread?
			local cur = coroutine_running()
			if cur ~= nil and ourThreads[cur] then
				return cur
			end
			return nil
		end
		env.coroutine = co
	end

	if vm ~= nil then
		local vmHooks = vm
		local function finishPcall(d: number, e: number, ok: boolean, ...: any): ...any
			if ok then
				return true, ...
			end
			vmHooks.resetDepth(d, e)
			return false, vmHooks.decorateError((...))
		end
		local function finishXpcall(d: number, e: number, handler: GuestFn, ok: boolean, ...: any): ...any
			if ok then
				return true, ...
			end
			vmHooks.resetDepth(d, e)
			return false, handler(vmHooks.decorateError((...)))
		end
		env.pcall = function(f: GuestFn, ...: any): ...any
			local d, e = vmHooks.depthSnapshot()
			return finishPcall(d, e, pcall(f, ...))
		end
		env.xpcall = function(f: GuestFn, handler: GuestFn, ...: any): ...any
			local d, e = vmHooks.depthSnapshot()
			return finishXpcall(d, e, handler, pcall(f, ...))
		end
	else
		env.pcall = pcall
		env.xpcall = xpcall
	end

	local function pos(): string
		if positionFn ~= nil then
			return positionFn()
		end
		return ""
	end
	env.error = function(message: any, level: number?)
		local lvl = if level == nil then 1 else level
		if markError ~= nil then
			markError()
		end
		if type(message) == "string" and lvl ~= 0 then
			error(pos() .. message, 0)
		else
			error(message, 0)
		end
	end
	env.assert = function(cond: any, message: any?, ...: any): ...any
		if not cond then
			if markError ~= nil then
				markError()
			end
			if message == nil then
				error(pos() .. "assertion failed!", 0)
			else
				error(message, 0)
			end
		end
		return cond, message, ...
	end

	env._G = env
	env._VERSION = _VERSION

	env.collectgarbage = function(opt: string?): number
		if opt == "count" then
			return gcinfo()
		end
		-- Luau exposes no forced-GC call; allocate to nudge a collection cycle.
		if opt == nil or opt == "collect" then
			for _ = 1, 200000 do
				local _churn = {}
			end
		end
		return 0
	end
	env.gcinfo = gcinfo

	env.getfenv = function(target: (number | GuestFn)?): EnvTable
		if fenv ~= nil then
			if type(target) == "function" then
				local e = fenv.getEnv(target)
				if e ~= nil then
					return e
				end
				return env
			end
			local level = tonumber(target) or 1
			if level == 0 then
				level = 1
			end
			local cell = fenv.cellAtLevel(level)
			if cell ~= nil then
				return cell[1]
			end
			return fenv.currentEnv() or env
		end
		return env
	end
	env.setfenv = function(target: number | GuestFn, newenv: EnvTable): (number | GuestFn)?
		if fenv ~= nil then
			if type(target) == "function" then
				fenv.setEnv(target, newenv)
				return target
			end
			local level = tonumber(target) or 1
			if level == 0 then
				level = 1
			end
			local cell = fenv.cellAtLevel(level)
			if cell ~= nil then
				cell[1] = newenv
			end
			return nil
		end
		return target
	end

	if loader ~= nil then
		local loadFn = loader
		local function doLoad(source: string, chunkname: string?): ...any
			if type(source) ~= "string" then
				return nil, "loadstring: source must be a string"
			end
			local ok, result = pcall(loadFn, source, chunkname, env)
			if ok then
				return result
			else
				return nil, tostring(result)
			end
		end
		env.loadstring = doLoad
		env.load = doLoad
	end

	if overrides ~= nil then
		for k, v in overrides do
			env[k] = v
		end
	end

	return env
end

return Env
