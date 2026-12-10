--!strict

local Env = {}

function Env.new(overrides: { [string]: any }?, loader: any?, positionFn: any?, markError: any?, fenv: any?, vm: any?): { [string]: any }
	local env: { [string]: any } = {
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
		unpack = (table :: any).unpack,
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
		local ourThreads: { [thread]: boolean } = setmetatable({}, { __mode = "k" }) :: any
		local co = {}
		for k, v in coroutine do
			co[k] = v
		end
		co.create = function(f)
			local t = coroutine.create(f)
			ourThreads[t] = true
			return t
		end
		local function finishResume(ok: boolean, ...: any): ...any
			if not ok then
				error((...), 0)
			end
			return ...
		end
		co.wrap = function(f)
			local t = coroutine.create(f)
			ourThreads[t] = true
			return function(...)
				return finishResume(coroutine.resume(t, ...))
			end
		end
		co.running = function()
			local cur = coroutine.running()
			if cur ~= nil and ourThreads[cur] then
				return cur
			end
			return nil
		end
		env.coroutine = co
	end

	if vm then
		local function finishPcall(d: number, e: number, ok: boolean, ...: any): ...any
			if ok then
				return true, ...
			end
			vm.resetDepth(d, e)
			return false, vm.decorateError((...))
		end
		local function finishXpcall(d: number, e: number, handler: any, ok: boolean, ...: any): ...any
			if ok then
				return true, ...
			end
			vm.resetDepth(d, e)
			return false, handler(vm.decorateError((...)))
		end
		env.pcall = function(f, ...)
			local d, e = vm.depthSnapshot()
			return finishPcall(d, e, pcall(f, ...))
		end
		env.xpcall = function(f, handler, ...)
			local d, e = vm.depthSnapshot()
			return finishXpcall(d, e, handler, pcall(f, ...))
		end
	else
		env.pcall = pcall
		env.xpcall = xpcall
	end

	local function pos(): string
		if positionFn then
			return positionFn()
		end
		return ""
	end
	env.error = function(message: any, level: any?)
		local lvl = level == nil and 1 or level
		if markError then
			markError()
		end
		if type(message) == "string" and lvl ~= 0 then
			error(pos() .. message, 0)
		else
			error(message, 0)
		end
	end
	env.assert = function(cond: any, message: any?, ...)
		if not cond then
			if markError then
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

	env.collectgarbage = function(opt: any?)
		if opt == "count" then
			return (gcinfo :: any)()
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

	env.getfenv = function(target: any?)
		if fenv then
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
			if cell then
				return cell[1]
			end
			return fenv.currentEnv() or env
		end
		return env
	end
	env.setfenv = function(target: any, newenv: any)
		if fenv then
			if type(target) == "function" then
				fenv.setEnv(target, newenv)
				return target
			end
			local level = tonumber(target) or 1
			if level == 0 then
				level = 1
			end
			local cell = fenv.cellAtLevel(level)
			if cell then
				cell[1] = newenv
			end
			return nil
		end
		return target
	end

	if loader then
		local function doLoad(source: any, chunkname: any?)
			if type(source) ~= "string" then
				return nil, "loadstring: source must be a string"
			end
			local ok, result = pcall(loader, source, chunkname, env)
			if ok then
				return result
			else
				return nil, tostring(result)
			end
		end
		env.loadstring = doLoad
		env.load = doLoad
	end

	if overrides then
		for k, v in overrides do
			env[k] = v
		end
	end

	return env
end

return Env
