--!strict
--!native

local IR = require("./IR")
local Syntax = require("./vendor/LuauParser/Syntax")

local pcall = pcall

local Plugins = {}

export type OptionsLike = {
	chunkname: string?,
}

export type Context = {
	stage: string,
	chunkname: string,
	source: string?,
	options: OptionsLike?,
	metadata: { [any]: any },
}

export type HookName = "transformAst" | "transformIR" | "transformOptimizedIR" | "encodeBytecode" | "decodeBytecode"

export type Plugin = {
	name: string?,
	transformAst: ((root: Syntax.AstStatBlock, context: Context) -> Syntax.AstStatBlock?)?,
	transformIR: ((module: IR.Module, context: Context) -> IR.Module?)?,
	transformOptimizedIR: ((module: IR.Module, context: Context) -> IR.Module?)?,
	encodeBytecode: ((bytecode: buffer, context: Context) -> buffer?)?,
	decodeBytecode: ((bytecode: buffer, context: Context) -> buffer?)?,
}

local function pluginName(plugin: Plugin, index: number): string
	return plugin.name or `#{index}`
end

local function getHook(plugin: Plugin, hookName: HookName): any
	if hookName == "transformAst" then
		return plugin.transformAst
	elseif hookName == "transformIR" then
		return plugin.transformIR
	elseif hookName == "transformOptimizedIR" then
		return plugin.transformOptimizedIR
	elseif hookName == "encodeBytecode" then
		return plugin.encodeBytecode
	else
		return plugin.decodeBytecode
	end
end

local function invoke<T>(plugin: Plugin, index: number, hookName: HookName, value: T, context: Context): T
	local hook = getHook(plugin, hookName)
	if hook == nil then
		return value
	end
	if type(hook) ~= "function" then
		error(`Lamia plugin '{pluginName(plugin, index)}' hook '{hookName}' must be a function`, 0)
	end

	context.stage = hookName
	local ok, replacement = pcall(hook, value, context)
	if not ok then
		error(`Lamia plugin '{pluginName(plugin, index)}' failed in {hookName}: {tostring(replacement)}`, 0)
	end
	return if replacement == nil then value else replacement
end

function Plugins.forward<T>(plugins: { Plugin }?, hookName: HookName, value: T, context: Context): T
	if plugins == nil then
		return value
	end
	for index, plugin in plugins do
		if type(plugin) ~= "table" then
			error(`Lamia plugin #{index} must be a table`, 0)
		end
		value = invoke(plugin, index, hookName, value, context)
	end
	return value
end

function Plugins.reverse<T>(plugins: { Plugin }?, hookName: HookName, value: T, context: Context): T
	if plugins == nil then
		return value
	end
	for index = #plugins, 1, -1 do
		local plugin = plugins[index]
		if type(plugin) ~= "table" then
			error(`Lamia plugin #{index} must be a table`, 0)
		end
		value = invoke(plugin, index, hookName, value, context)
	end
	return value
end

function Plugins.context(options: OptionsLike?, source: string?): Context
	return {
		stage = "",
		chunkname = (options and options.chunkname) or '[string "..."]',
		source = source,
		options = options,
		metadata = {},
	}
end

return Plugins
