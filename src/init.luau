--!strict
--!native

local Parser = require("@self/vendor/LuauParser")
local Syntax = require("@self/vendor/LuauParser/Syntax")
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
local TypeInfo = require("@self/TypeInfo")
local Cfg = require("@self/Cfg")
local Ssa = require("@self/Ssa")
local SsaOpt = require("@self/SsaOpt")
local PreEval = require("@self/PreEval")

local table_clone = table.clone
local table_remove = table.remove

local Lamia = {}

export type Options = {
	optimize: Optimizer.Options?,
	chunkname: string?,
	plugins: { Plugins.Plugin }?,
	native: boolean?,
	preEval: boolean?,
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
	local combined: { Plugins.Plugin } = {}
	for _, plugin in mountedPipeline do
		combined[#combined + 1] = plugin
	end
	for _, plugin in localPlugins do
		combined[#combined + 1] = plugin
	end
	return combined
end

local function optimizeOptions(options: Options?): Optimizer.Options
	local base: Optimizer.Options = if options and options.optimize
		then table_clone(options.optimize)
		else {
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
			ssaOpt = true,
			peephole = true,
			fuseISA = true,
		}
	if options and options.preEval ~= nil and base.preEval == nil then
		base.preEval = options.preEval
	end
	return base
end

local function expectTable<T>(value: T, stage: string): T
	if type(value) ~= "table" then
		error(`Lamia plugin stage '{stage}' must produce a table, got {typeof(value)}`, 0)
	end
	return value
end

local function expectBuffer(value: buffer, stage: string): buffer
	if typeof(value) ~= "buffer" then
		error(`Lamia plugin stage '{stage}' must produce a buffer, got {typeof(value)}`, 0)
	end
	return value
end

local function parseSource(source: string, context: Plugins.Context): (Syntax.AstStatBlock, { Syntax.HotComment }?)
	local ok, result = Parser.parse(source, {})
	if not ok or result.root == nil then
		local first = result.errors[1]
		local msg = if first ~= nil then first.message else "syntax error"
		local line = if first ~= nil then first.location.begin.x + 1 else 0
		error(`{context.chunkname}:{line}: {msg}`, 0)
	end
	return result.root, result.hotcomments
end

local function compileRoot(root: Syntax.AstStatBlock, options: Options?, context: Plugins.Context, hotcomments: { Syntax.HotComment }?): IR.Module
	local plugins = effectivePlugins(options)
	local astRoot = expectTable(Plugins.forward(plugins, "transformAst", root, context), "transformAst")
	local module = Codegen.compile(astRoot, hotcomments)
	module = expectTable(Plugins.forward(plugins, "transformIR", module, context), "transformIR")
	module = Optimizer.optimize(module, optimizeOptions(options))
	module = expectTable(
		Plugins.forward(plugins, "transformOptimizedIR", module, context),
		"transformOptimizedIR"
	)
	return module
end

local function assembleModule(module: IR.Module, options: Options?, context: Plugins.Context): buffer
	local bytecode = Assembler.assemble(module)
	return expectBuffer(
		Plugins.forward(effectivePlugins(options), "encodeBytecode", bytecode, context),
		"encodeBytecode"
	)
end

function Lamia.compileAstModule(root: Syntax.AstStatBlock, options: Options?): IR.Module
	local context = Plugins.context(options, nil)
	return compileRoot(root, options, context, nil)
end

function Lamia.compileModule(source: string, options: Options?): IR.Module
	local context = Plugins.context(options, source)
	local root, hotcomments = parseSource(source, context)
	return compileRoot(root, options, context, hotcomments)
end

function Lamia.compileAst(root: Syntax.AstStatBlock, options: Options?): buffer
	local context = Plugins.context(options, nil)
	return assembleModule(compileRoot(root, options, context, nil), options, context)
end

function Lamia.compile(source: string, options: Options?): buffer
	local context = Plugins.context(options, source)
	local root, hotcomments = parseSource(source, context)
	return assembleModule(compileRoot(root, options, context, hotcomments), options, context)
end

local function defaultEnv(overrides: { [string]: any }?): Env.EnvTable
	return Env.new(overrides, function(source: string, chunkname: string?, env: Env.EnvTable): Vm.ClosureFn
		local bc = Lamia.compile(source, if chunkname ~= nil then { chunkname = chunkname } else nil)
		return Vm.load(bc, env, chunkname)
	end, function()
		return Vm.positionString()
	end, function()
		Vm.markUserError()
	end, {
		getEnv = function(fn: Env.GuestFn)
			return Vm.getClosureEnv(fn)
		end,
		setEnv = function(fn: Env.GuestFn, e: Env.EnvTable)
			Vm.setClosureEnv(fn, e)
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

function Lamia.loadBytecode(bc: buffer, env: Env.EnvTable?, options: Options?): Vm.ClosureFn
	local context = Plugins.context(options, nil)
	local decoded = expectBuffer(
		Plugins.reverse(effectivePlugins(options), "decodeBytecode", bc, context),
		"decodeBytecode"
	)
	return Vm.load(decoded, env or defaultEnv(), options and options.chunkname)
end

function Lamia.load(source: string, env: Env.EnvTable?, options: Options?): Vm.ClosureFn
	local bc = Lamia.compile(source, options)
	return Lamia.loadBytecode(bc, env, options)
end

function Lamia.run(source: string, env: Env.EnvTable?, options: Options?): ...any
	local main = Lamia.load(source, env, options)
	return main()
end

function Lamia.loadAst(root: Syntax.AstStatBlock, env: Env.EnvTable?, options: Options?): Vm.ClosureFn
	local bc = Lamia.compileAst(root, options)
	return Lamia.loadBytecode(bc, env, options)
end

function Lamia.runAst(root: Syntax.AstStatBlock, env: Env.EnvTable?, options: Options?): ...any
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
Lamia.TypeInfo = TypeInfo
Lamia.Cfg = Cfg
Lamia.Ssa = Ssa
Lamia.SsaOpt = SsaOpt
Lamia.PreEval = PreEval

function Lamia.unmount(target: any): boolean
	if target == nil then
		return false
	end
	local lamiaTable = Lamia :: any
	for i = #mountedEntries, 1, -1 do
		local entry = mountedEntries[i]
		if entry.name == target or entry.source == target or entry.handle == target or entry.pipeline == target then
			for _, key in entry.attachedKeys do
				lamiaTable[key] = nil
			end
			if entry.name ~= nil and mountedByName[entry.name] == entry.handle then
				mountedByName[entry.name] = nil
			end
			if entry.pipeline ~= nil then
				for j = #mountedPipeline, 1, -1 do
					if mountedPipeline[j] == entry.pipeline then
						table_remove(mountedPipeline, j)
						break
					end
				end
			end
			table_remove(mountedEntries, i)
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
		local mountFn: (any, MountOptions?) -> any = plugin.mount
		handle = mountFn(host, options)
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

	local lamiaTable = Lamia :: any
	local attachedKeys: { string } = {}
	if type(handle) == "table" and type(handle.attach) == "table" and (options == nil or options.attach ~= false) then
		for key, value in handle.attach do
			if type(key) ~= "string" then
				error("Lamia.mount: attach keys must be strings", 0)
			end
			if lamiaTable[key] ~= nil then
				error(`Lamia.mount: cannot attach '{key}' — already exists on Lamia`, 0)
			end
			lamiaTable[key] = value
			attachedKeys[#attachedKeys + 1] = key
		end
	end

	local pipeline: Plugins.Plugin? = nil
	if type(handle) == "table" and (options == nil or options.register ~= false) then
		if type(handle.plugin) == "table" and hasPipelineHooks(handle.plugin) then
			pipeline = handle.plugin :: Plugins.Plugin
		elseif hasPipelineHooks(handle) then
			pipeline = handle :: Plugins.Plugin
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

-- Default fuseISA and loopUnroll off for Emit so output stays compact and idiomatic.
function Lamia.emit(source: string, options: Options?): string
	local opt: Optimizer.Options = table_clone(optimizeOptions(options))
	if not (options and options.optimize and options.optimize.fuseISA ~= nil) then
		opt.fuseISA = false
	end
	if not (options and options.optimize and options.optimize.loopUnroll ~= nil) then
		opt.loopUnroll = false
	end
	local emitOpts: Options = if options then table_clone(options) else {}
	emitOpts.optimize = opt
	local context = Plugins.context(emitOpts, source)
	local root, hotcomments = parseSource(source, context)
	local irModule = compileRoot(root, emitOpts, context, hotcomments)
	local bc = assembleModule(irModule, emitOpts, context)
	local protoMeta: { [number]: Emit.ProtoMeta } = {}
	local hasMeta = irModule.nativeModule == true or (options ~= nil and options.native == true)
	for _, proto in irModule.protos do
		local pstrs = proto.paramTypeStrs
		local rstr = proto.returnTypeStr
		local lstrs: { [number]: string }? = nil
		if proto.localTypeStrs ~= nil then
			for slot, s in proto.localTypeStrs do
				if s ~= "" then
					if lstrs == nil then lstrs = {} end
					;(lstrs :: { [number]: string })[slot] = s
				end
			end
		end
		if proto.isNative or pstrs ~= nil or rstr ~= nil or lstrs ~= nil then
			protoMeta[proto.id] = {
				isNative = proto.isNative,
				paramTypeStrs = pstrs,
				returnTypeStr = rstr,
				localTypeStrs = lstrs,
			}
			hasMeta = true
		end
	end
	local emitMeta: Emit.EmitMeta? = if hasMeta then {
		nativeModule = if options ~= nil and options.native ~= nil then options.native else irModule.nativeModule,
		protos = protoMeta,
	} else nil
	return Emit.bytecode(bc, emitMeta)
end

return Lamia
