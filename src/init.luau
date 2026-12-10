--!strict

local Parser: any
do
	local req: any = require
	local ok, mod = pcall(req, "@self/Parser")
	Parser = if ok then mod else require("@parser")
end
local Constants = require("@self/Constants")
local Buffer = require("@self/Buffer")
local IR = require("@self/IR")
local Codegen = require("@self/Codegen")
local Optimizer = require("@self/Optimizer")
local Assembler = require("@self/Assembler")
local Vm = require("@self/Vm")
local Env = require("@self/Env")
local Plugins = require("@self/Plugins")
local Emit = require("@self/Emit")

local Lamia = {}

export type Options = {
	optimize: Optimizer.Options?,
	chunkname: string?,
	plugins: { Plugins.Plugin }?,
}

export type Plugin = Plugins.Plugin
export type PluginContext = Plugins.Context

export type MountOptions = {
	attach: boolean?,
	register: boolean?,
	[string]: any,
}

type MountedEntry = {
	name: string?,
	source: any,
	handle: any,
	pipeline: Plugins.Plugin?,
	attachedKeys: { string },
}

local mountedEntries: { MountedEntry } = {}
local mountedPipeline: { Plugins.Plugin } = {}
local mountedByName: { [string]: any } = {}
Lamia.mounted = mountedByName

local function hasPipelineHooks(value: any): boolean
	if type(value) ~= "table" then
		return false
	end
	return value.transformAst ~= nil
		or value.transformIR ~= nil
		or value.transformOptimizedIR ~= nil
		or value.encodeBytecode ~= nil
		or value.decodeBytecode ~= nil
end

local function effectivePlugins(options: Options?): { Plugins.Plugin }?
	local localPlugins = options and options.plugins
	if #mountedPipeline == 0 then
		return localPlugins
	end
	if localPlugins == nil or #localPlugins == 0 then
		return mountedPipeline
	end
	local combined = table.create(#mountedPipeline + #localPlugins)
	for _, plugin in mountedPipeline do
		combined[#combined + 1] = plugin
	end
	for _, plugin in localPlugins do
		combined[#combined + 1] = plugin
	end
	return combined
end

local function optimizeOptions(options: Options?): Optimizer.Options
	return (options and options.optimize) or {
		globalChains = true,
		upvalChains = true,
		constFold = true,
		sccp = true,
		deadStore = true,
		loopUnroll = true,
		deadCode = true,
		jumpThread = true,
		inlining = true,
		internalCalls = true,
		nativeCalls = true,
		copyProp = true,
		comparisonJumps = true,
		numericSpecialize = true,
		peephole = true,
		fuseISA = true,
	}
end

local function expectTable(value: any, stage: string): any
	if type(value) ~= "table" then
		error(`Lamia plugin stage '{stage}' must produce a table, got {typeof(value)}`, 0)
	end
	return value
end

local function expectBuffer(value: any, stage: string): buffer
	if typeof(value) ~= "buffer" then
		error(`Lamia plugin stage '{stage}' must produce a buffer, got {typeof(value)}`, 0)
	end
	return value
end

local function parseSource(source: string, context: Plugins.Context): any
	local ok, result = Parser.parse(source, {})
	if not ok then
		local first = result.errors and result.errors[1]
		local msg = first and (first.message or tostring(first)) or "syntax error"
		local line = 0
		if first and first.location then
			local b = first.location.begin
			line = (if type(b) == "table" then b.line else b.x) + 1
		end
		error(`{context.chunkname}:{line}: {msg}`, 0)
	end
	return result.root
end

local function compileRoot(root: any, options: Options?, context: Plugins.Context): any
	local plugins = effectivePlugins(options)
	root = expectTable(Plugins.forward(plugins, "transformAst", root, context), "transformAst")
	local module = Codegen.compile(root)
	module = expectTable(Plugins.forward(plugins, "transformIR", module, context), "transformIR")
	module = Optimizer.optimize(module, optimizeOptions(options))
	module = expectTable(
		Plugins.forward(plugins, "transformOptimizedIR", module, context),
		"transformOptimizedIR"
	)
	return module
end

local function assembleModule(module: any, options: Options?, context: Plugins.Context): buffer
	local bytecode = Assembler.assemble(module)
	return expectBuffer(
		Plugins.forward(effectivePlugins(options), "encodeBytecode", bytecode, context),
		"encodeBytecode"
	)
end

function Lamia.compileAstModule(root: any, options: Options?): any
	local context = Plugins.context(options, nil)
	return compileRoot(root, options, context)
end

function Lamia.compileModule(source: string, options: Options?): any
	local context = Plugins.context(options, source)
	return compileRoot(parseSource(source, context), options, context)
end

function Lamia.compileAst(root: any, options: Options?): buffer
	local context = Plugins.context(options, nil)
	return assembleModule(compileRoot(root, options, context), options, context)
end

function Lamia.compile(source: string, options: Options?): buffer
	local context = Plugins.context(options, source)
	local root = parseSource(source, context)
	return assembleModule(compileRoot(root, options, context), options, context)
end

local function defaultEnv(overrides: { [string]: any }?)
	return Env.new(overrides, function(source: string, _chunkname: any?, env: any?)
		local bc = Lamia.compile(source)
		return Vm.load(bc, env)
	end, function()
		return Vm.positionString()
	end, function()
		Vm.markUserError()
	end, {
		getEnv = function(fn: any)
			return Vm.getClosureEnv(fn)
		end,
		setEnv = function(fn: any, e: any)
			return Vm.setClosureEnv(fn, e)
		end,
		currentEnv = function()
			return Vm.currentEnv()
		end,
		cellAtLevel = function(level: number)
			return Vm.envCellAtLevel(level)
		end,
	}, {
		depthSnapshot = function()
			return Vm.depthSnapshot()
		end,
		resetDepth = function(d: number, e: number)
			Vm.resetDepth(d, e)
		end,
		decorateError = function(msg: any)
			return Vm.decorateError(msg)
		end,
	})
end
Lamia.defaultEnv = defaultEnv

function Lamia.loadBytecode(bc: buffer, env: any?, options: Options?)
	local context = Plugins.context(options, nil)
	local decoded = expectBuffer(
		Plugins.reverse(effectivePlugins(options), "decodeBytecode", bc, context),
		"decodeBytecode"
	)
	return Vm.load(decoded, env or defaultEnv(), options and options.chunkname)
end

function Lamia.load(source: string, env: any?, options: Options?)
	local bc = Lamia.compile(source, options)
	return Lamia.loadBytecode(bc, env, options)
end

function Lamia.run(source: string, env: any?, options: Options?)
	local main = Lamia.load(source, env, options)
	return main()
end

function Lamia.loadAst(root: any, env: any?, options: Options?)
	local bc = Lamia.compileAst(root, options)
	return Lamia.loadBytecode(bc, env, options)
end

function Lamia.runAst(root: any, env: any?, options: Options?)
	local main = Lamia.loadAst(root, env, options)
	return main()
end

Lamia.Constants = Constants
Lamia.Buffer = Buffer
Lamia.IR = IR
Lamia.Env = Env
Lamia.Vm = Vm
Lamia.Codegen = Codegen
Lamia.Assembler = Assembler
Lamia.Optimizer = Optimizer
Lamia.Plugins = Plugins
Lamia.Emit = Emit

function Lamia.unmount(target: any): boolean
	if target == nil then
		return false
	end
	for i = #mountedEntries, 1, -1 do
		local entry = mountedEntries[i]
		if entry.name == target or entry.source == target or entry.handle == target or entry.pipeline == target then
			for _, key in entry.attachedKeys do
				(Lamia :: any)[key] = nil
			end
			if entry.name ~= nil and mountedByName[entry.name] == entry.handle then
				mountedByName[entry.name] = nil
			end
			if entry.pipeline ~= nil then
				for j = #mountedPipeline, 1, -1 do
					if mountedPipeline[j] == entry.pipeline then
						table.remove(mountedPipeline, j)
						break
					end
				end
			end
			table.remove(mountedEntries, i)
			return true
		end
	end
	return false
end

function Lamia.mount(plugin: any, options: MountOptions?): any
	local pluginType = type(plugin)
	if pluginType ~= "table" and pluginType ~= "function" then
		error(`Lamia.mount: plugin must be a table or function, got {typeof(plugin)}`, 0)
	end

	local host = {
		Lamia = Lamia,
		Constants = Constants,
		Buffer = Buffer,
		IR = IR,
		Codegen = Codegen,
		Optimizer = Optimizer,
		Assembler = Assembler,
		Vm = Vm,
		Env = Env,
		Emit = Emit,
		Parser = Parser,
		Plugins = Plugins,
	}

	local handle: any
	if pluginType == "function" then
		handle = plugin(host, options)
	elseif type(plugin.mount) == "function" then
		handle = plugin.mount(host, options)
	else
		handle = plugin
	end

	local name: string? = nil
	if type(handle) == "table" and type(handle.name) == "string" then
		name = handle.name
	elseif pluginType == "table" and type(plugin.name) == "string" then
		name = plugin.name
	end
	if name ~= nil then
		Lamia.unmount(name)
	end

	local attachedKeys: { string } = {}
	if type(handle) == "table" and type(handle.attach) == "table" and (options == nil or options.attach ~= false) then
		for key, value in handle.attach do
			if type(key) ~= "string" then
				error("Lamia.mount: attach keys must be strings", 0)
			end
			if (Lamia :: any)[key] ~= nil then
				error(`Lamia.mount: cannot attach '{key}' — already exists on Lamia`, 0)
			end
			(Lamia :: any)[key] = value
			attachedKeys[#attachedKeys + 1] = key
		end
	end

	local pipeline: Plugins.Plugin? = nil
	if type(handle) == "table" and (options == nil or options.register ~= false) then
		if type(handle.plugin) == "table" and hasPipelineHooks(handle.plugin) then
			pipeline = handle.plugin
		elseif hasPipelineHooks(handle) then
			pipeline = handle
		end
	end
	if pipeline ~= nil then
		mountedPipeline[#mountedPipeline + 1] = pipeline
	end

	mountedEntries[#mountedEntries + 1] = {
		name = name,
		source = plugin,
		handle = handle,
		pipeline = pipeline,
		attachedKeys = attachedKeys,
	}
	if name ~= nil then
		mountedByName[name] = handle
	end
	return handle
end

Lamia.mountPlugin = Lamia.mount
Lamia.unmountPlugin = Lamia.unmount

-- Default fuseISA off so Emit's expression, record, and callee folding sees base opcodes.
function Lamia.emit(source: string, options: Options?): string
	local opt: Optimizer.Options = {}
	for k, v in optimizeOptions(options) do
		(opt :: any)[k] = v
	end
	if not (options and options.optimize and options.optimize.fuseISA ~= nil) then
		opt.fuseISA = false
	end
	local emitOpts: Options = if options then table.clone(options) else {}
	emitOpts.optimize = opt
	return Emit.bytecode(Lamia.compile(source, emitOpts))
end

return Lamia
