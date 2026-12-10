--!strict

local Plugins = {}

export type Context = {
	stage: string,
	chunkname: string,
	source: string?,
	options: any,
	metadata: { [any]: any },
}

export type Plugin = {
	name: string?,
	transformAst: ((root: any, context: Context) -> any?)?,
	transformIR: ((module: any, context: Context) -> any?)?,
	transformOptimizedIR: ((module: any, context: Context) -> any?)?,
	encodeBytecode: ((bytecode: buffer, context: Context) -> buffer?)?,
	decodeBytecode: ((bytecode: buffer, context: Context) -> buffer?)?,
}

local function pluginName(plugin: Plugin, index: number): string
	return plugin.name or `#{index}`
end

local function invoke(plugin: Plugin, index: number, hookName: string, value: any, context: Context): any
	local hook = (plugin :: any)[hookName]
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

function Plugins.forward(plugins: { Plugin }?, hookName: string, value: any, context: Context): any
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

function Plugins.reverse(plugins: { Plugin }?, hookName: string, value: any, context: Context): any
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

function Plugins.context(options: any, source: string?): Context
	return {
		stage = "",
		chunkname = (options and options.chunkname) or '[string "..."]',
		source = source,
		options = options,
		metadata = {},
	}
end

return Plugins
