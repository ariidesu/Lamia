--!strict
--!native

local Syntax = require("./vendor/LuauParser/Syntax")

local string_lower = string.lower
local string_match = string.match
local table_freeze = table.freeze
local table_sort = table.sort

type AstExpr = Syntax.AstExpr
type AstStat = Syntax.AstStat
type AstStatBlock = Syntax.AstStatBlock
type AstStatTypeAlias = Syntax.AstStatTypeAlias
type AstExprFunction = Syntax.AstExprFunction
type AstExprCall = Syntax.AstExprCall
type AstLocal = Syntax.AstLocal
type AstAttr = Syntax.AstAttr
type AstGenericType = Syntax.AstGenericType
type AstType = Syntax.AstType
type AstTypePack = Syntax.AstTypePack
type HotComment = Syntax.HotComment

local TypeInfo = {}

export type Type = {
	read kind: string,
	read inner: Type?,
	read base: string?,
	read value: (boolean | string)?,
	read props: { [string]: Type }?,
	read indexerKey: Type?,
	read indexerValue: Type?,
	read ret: Type?,
}

export type FuncMeta = {
	isNative: boolean,
	isChecked: boolean,
	paramTypes: { Type? },
	returnType: Type?,
}

export type Result = {
	nativeModule: boolean,
	strictMode: boolean,
	hasAnnotations: boolean,
	funcMeta: { [AstExprFunction]: FuncMeta },
	localTypes: { [AstLocal]: Type },
	exprTypes: { [AstExpr]: Type },
}

local T_ANY: Type = table_freeze({ kind = "any" })
local T_NIL: Type = table_freeze({ kind = "nil" })
local T_BOOLEAN: Type = table_freeze({ kind = "boolean" })
local T_NUMBER: Type = table_freeze({ kind = "number" })
local T_STRING: Type = table_freeze({ kind = "string" })
local T_VECTOR: Type = table_freeze({ kind = "vector" })
local T_BUFFER: Type = table_freeze({ kind = "buffer" })
local T_TABLE: Type = table_freeze({ kind = "table" })
local T_FUNCTION: Type = table_freeze({ kind = "function" })
local T_THREAD: Type = table_freeze({ kind = "thread" })

TypeInfo.ANY = T_ANY
TypeInfo.NIL = T_NIL
TypeInfo.BOOLEAN = T_BOOLEAN
TypeInfo.NUMBER = T_NUMBER
TypeInfo.STRING = T_STRING
TypeInfo.VECTOR = T_VECTOR
TypeInfo.BUFFER = T_BUFFER
TypeInfo.TABLE = T_TABLE
TypeInfo.FUNCTION = T_FUNCTION
TypeInfo.THREAD = T_THREAD

local PRIMITIVES: { [string]: Type } = {
	["nil"] = T_NIL,
	boolean = T_BOOLEAN,
	number = T_NUMBER,
	integer = T_NUMBER,
	string = T_STRING,
	vector = T_VECTOR,
	buffer = T_BUFFER,
	thread = T_THREAD,
	any = T_ANY,
	unknown = T_ANY,
}

local MATH_NUMBER: { [string]: boolean } = {}
for _, k in {
	"abs", "acos", "asin", "atan", "atan2", "ceil", "clamp", "cos", "cosh", "deg",
	"exp", "floor", "fmod", "frexp", "ldexp", "lerp", "log", "log10", "max", "min",
	"modf", "noise", "pow", "rad", "random", "round", "sign", "sin", "sinh", "sqrt",
	"tan", "tanh",
} do MATH_NUMBER[k] = true end

local MATH_BOOL: { [string]: boolean } = { isnan = true, isinf = true, isfinite = true }

local BIT32_NUMBER: { [string]: boolean } = {}
for _, k in {
	"arshift", "band", "bnot", "bor", "bxor", "byteswap", "countlz", "countrz",
	"extract", "lrotate", "lshift", "replace", "rrotate", "rshift",
} do BIT32_NUMBER[k] = true end

local BUFFER_NUMBER: { [string]: boolean } = {
	readi8 = true, readu8 = true, readi16 = true, readu16 = true,
	readi32 = true, readu32 = true, readf32 = true, readf64 = true, len = true,
}

local VECTOR_NUMBER: { [string]: boolean } = { magnitude = true, dot = true, angle = true }
local VECTOR_VECTOR: { [string]: boolean } = {
	create = true, normalize = true, cross = true, floor = true, ceil = true,
	abs = true, sign = true, clamp = true, min = true, max = true, lerp = true,
}

local STRING_NUMBER: { [string]: boolean } = { byte = true, len = true }
local STRING_STRING: { [string]: boolean } = {
	char = true, sub = true, lower = true, upper = true, rep = true, reverse = true, format = true,
}

local GLOBAL_RET: { [string]: Type } = {
	type = T_STRING,
	typeof = T_STRING,
	tostring = T_STRING,
	rawlen = T_NUMBER,
	rawequal = T_BOOLEAN,
}

local function makeOptional(inner: Type): Type
	if inner == T_ANY or inner == T_NIL or inner.kind == "optional" then
		return inner
	end
	return { kind = "optional", inner = inner }
end

local function isNumeric(t: Type?): boolean
	return t ~= nil and t.kind == "number"
end
TypeInfo.isNumeric = isNumeric

local function isPlainRecord(t: Type?): boolean
	return t ~= nil and t.kind == "table" and t.props ~= nil
end
TypeInfo.isPlainRecord = isPlainRecord

local function isAlwaysTruthy(t: Type?): boolean
	if t == nil then return false end
	local k = t.kind
	if k == "number" or k == "string" or k == "vector" or k == "buffer"
		or k == "table" or k == "function" or k == "thread" then
		return true
	end
	if k == "singleton" then
		return t.value ~= false
	end
	return false
end
TypeInfo.isAlwaysTruthy = isAlwaysTruthy

local function isNonNil(t: Type?): boolean
	if t == nil then return false end
	local k = t.kind
	return k ~= "any" and k ~= "nil" and k ~= "optional"
end
TypeInfo.isNonNil = isNonNil

function TypeInfo.runtimeType(t: Type?): string?
	if t == nil then return nil end
	local k = t.kind
	if k == "number" or k == "string" or k == "boolean" or k == "table"
		or k == "function" or k == "thread" or k == "buffer" or k == "vector" or k == "nil" then
		return k
	end
	if k == "singleton" then
		return t.base
	end
	return nil
end

local function isIdent(s: string): boolean
	return string_match(s, "^[%a_][%w_]*$") ~= nil
end

-- Formats a resolved Type as a self-contained Luau annotation safe for Emit (no external aliases).
function TypeInfo.toLuauType(t: Type?, depth: number?): string?
	if t == nil then return nil end
	local d = depth or 0
	if d > 3 then return nil end
	local k = t.kind
	if k == "number" or k == "string" or k == "boolean" or k == "vector"
		or k == "buffer" or k == "thread" or k == "nil" then
		return k
	elseif k == "singleton" then
		return t.base
	elseif k == "optional" then
		local inner = TypeInfo.toLuauType(t.inner, d + 1)
		return if inner ~= nil then inner .. "?" else nil
	elseif k == "table" then
		if t.props ~= nil then
			local parts: { string } = {}
			local count = 0
			for name, pt in t.props do
				count += 1
				if count > 8 or not isIdent(name) then return nil end
				local ps = TypeInfo.toLuauType(pt, d + 1)
				if ps == nil then return nil end
				parts[#parts + 1] = `{name}: {ps}`
			end
			if count == 0 then return nil end
			table_sort(parts)
			return `\{ {table.concat(parts, ", ")} \}`
		elseif t.indexerValue ~= nil then
			local vs = TypeInfo.toLuauType(t.indexerValue, d + 1)
			if vs == nil then return nil end
			if t.indexerKey == nil or t.indexerKey.kind == "number" then
				return `\{ {vs} \}`
			end
			local ks = TypeInfo.toLuauType(t.indexerKey, d + 1)
			if ks == nil then return nil end
			return `\{ [{ks}]: {vs} \}`
		end
		return nil
	end
	return nil
end

local function hasAttr(attrs: { AstAttr }?, name: string): boolean
	if attrs == nil then return false end
	for _, attr in attrs do
		local t = attr.type
		local n = attr.name
		if (t ~= nil and string_lower(t) == name) or (n ~= nil and string_lower(n) == name) then
			return true
		end
	end
	return false
end

function TypeInfo.analyze(root: AstStatBlock, hotcomments: { HotComment }?): Result
	local nativeModule = false
	local strictMode = false
	if hotcomments ~= nil then
		for _, hc in hotcomments do
			local trimmed = string_match(hc.content, "^%s*(.-)%s*$")
			if trimmed == "native" then
				nativeModule = true
			elseif trimmed == "strict" then
				strictMode = true
			end
		end
	end

	local funcMeta: { [AstExprFunction]: FuncMeta } = {}
	local localTypes: { [AstLocal]: Type } = {}
	local exprTypes: { [AstExpr]: Type } = {}
	local fnReturnTypes: { [AstLocal]: Type } = {}
	local hasAnnotations = nativeModule or strictMode

	local aliases: { [string]: AstStatTypeAlias } = {}
	local aliasStack: { { name: string, prev: AstStatTypeAlias? } } = {}
	local seenAliases: { [string]: boolean } = {}

	local function resolveType(astType: AstType?, generics: { AstGenericType }?): Type
		if astType == nil then return T_ANY end
		if astType.kind == "TypeReference" then
			if astType.prefix ~= nil then return T_ANY end
			local name = astType.name
			local aliasNode = aliases[name]
			if aliasNode ~= nil then
				if seenAliases[name] then return T_ANY end
				seenAliases[name] = true
				local res = resolveType(aliasNode.type, aliasNode.generics)
				seenAliases[name] = nil
				return res
			end
			if generics ~= nil then
				for _, g in generics do
					if g.name == name then return T_ANY end
				end
			end
			return PRIMITIVES[name] or T_ANY
		elseif astType.kind == "TypeTable" then
			local props: { [string]: Type }? = nil
			if #astType.props > 0 then
				local pmap: { [string]: Type } = {}
				for _, prop in astType.props do
					pmap[prop.name.value] = resolveType(prop.type, generics)
				end
				props = pmap
			end
			local idxKey: Type? = nil
			local idxVal: Type? = nil
			local indexer = astType.indexer
			if indexer ~= nil then
				idxKey = resolveType(indexer.indexType, generics)
				idxVal = resolveType(indexer.resultType, generics)
			end
			if props == nil and idxVal == nil then return T_TABLE end
			return { kind = "table", props = props, indexerKey = idxKey, indexerValue = idxVal }
		elseif astType.kind == "TypeFunction" then
			local ret: Type? = nil
			local retTypes = astType.returnTypes
			if retTypes.kind == "TypePackExplicit" and #retTypes.types >= 1 then
				ret = resolveType(retTypes.types[1], generics)
			end
			return if ret ~= nil then { kind = "function", ret = ret } else T_FUNCTION
		elseif astType.kind == "TypeUnion" then
			local optional = false
			local merged: Type? = nil
			for _, member in astType.types do
				local mt = resolveType(member, generics)
				if mt.kind == "nil" then
					optional = true
				elseif merged == nil then
					merged = mt
				elseif merged.kind == mt.kind then
					if merged.kind == "singleton" and merged.value ~= mt.value then
						local baseName = merged.base
						merged = if baseName ~= nil then (PRIMITIVES[baseName] or T_ANY) else T_ANY
					end
				elseif (merged.kind == "singleton" and merged.base == mt.kind)
					or (mt.kind == "singleton" and mt.base == merged.kind) then
					local baseName = if merged.kind == "singleton" then merged.base else mt.base
					merged = if baseName ~= nil then (PRIMITIVES[baseName] or T_ANY) else T_ANY
				else
					return T_ANY
				end
			end
			if merged == nil then return T_NIL end
			return if optional then makeOptional(merged) else merged
		elseif astType.kind == "TypeOptional" then
			return T_NIL
		elseif astType.kind == "TypeGroup" then
			return resolveType(astType.type, generics)
		elseif astType.kind == "TypeSingletonBool" then
			return { kind = "singleton", base = "boolean", value = astType.value == true }
		elseif astType.kind == "TypeSingletonString" then
			return { kind = "singleton", base = "string", value = astType.value }
		end
		return T_ANY
	end

	local function resolveReturnPack(retPack: AstTypePack?, generics: { AstGenericType }?): Type?
		if retPack == nil then return nil end
		if retPack.kind == "TypePackExplicit" and #retPack.types >= 1 then
			return resolveType(retPack.types[1], generics)
		end
		return nil
	end

	local function pushAliases(block: AstStatBlock): number
		local top = #aliasStack
		for _, stat in block.body do
			if stat.kind == "StatTypeAlias" then
				hasAnnotations = true
				aliasStack[#aliasStack + 1] = { name = stat.name, prev = aliases[stat.name] }
				aliases[stat.name] = stat
			end
		end
		return top
	end

	local function popAliases(top: number)
		while #aliasStack > top do
			local entry = aliasStack[#aliasStack]
			aliasStack[#aliasStack] = nil
			aliases[entry.name] = entry.prev
		end
	end

	local visitExpr: (AstExpr) -> Type
	local visitStat: (AstStat) -> ()
	local visitBlock: (AstStatBlock) -> ()

	local function visitFunc(node: AstExprFunction): FuncMeta
		local isNative = hasAttr(node.attributes, "native")
		local isChecked = hasAttr(node.attributes, "checked")
		if isNative or isChecked then hasAnnotations = true end
		local paramTypes: { Type? } = {}
		local idx = 1
		local selfLocal = node.self
		if selfLocal ~= nil then
			paramTypes[idx] = T_TABLE
			localTypes[selfLocal] = T_TABLE
			idx += 1
		end
		for _, arg in node.args do
			if arg.annotation ~= nil then
				hasAnnotations = true
				local t = resolveType(arg.annotation, node.generics)
				paramTypes[idx] = t
				localTypes[arg] = t
			else
				paramTypes[idx] = nil
			end
			idx += 1
		end
		local retType: Type? = nil
		if node.returnAnnotation ~= nil then
			hasAnnotations = true
			retType = resolveReturnPack(node.returnAnnotation, node.generics)
		end
		local meta: FuncMeta = {
			isNative = isNative,
			isChecked = isChecked,
			paramTypes = paramTypes,
			returnType = retType,
		}
		funcMeta[node] = meta
		visitBlock(node.body)
		return meta
	end

	local function builtinCallReturn(node: AstExprCall): Type?
		local fn = node.func
		if fn.kind == "ExprGlobal" then
			if (fn.name == "type" or fn.name == "typeof") and #node.args == 1 then
				local rt = TypeInfo.runtimeType(exprTypes[node.args[1]])
				if rt ~= nil then
					return { kind = "singleton", base = "string", value = rt }
				end
			end
			return GLOBAL_RET[fn.name]
		elseif fn.kind == "ExprIndexName" then
			local baseExpr = fn.expr
			local member = fn.index
			if baseExpr.kind == "ExprGlobal" then
				local lib = baseExpr.name
				if lib == "math" then
					if MATH_NUMBER[member] then return T_NUMBER end
					if MATH_BOOL[member] then return T_BOOLEAN end
				elseif lib == "bit32" then
					if BIT32_NUMBER[member] then return T_NUMBER end
					if member == "btest" then return T_BOOLEAN end
				elseif lib == "buffer" then
					if BUFFER_NUMBER[member] then return T_NUMBER end
					if member == "create" or member == "fromstring" then return T_BUFFER end
					if member == "tostring" or member == "readstring" then return T_STRING end
				elseif lib == "vector" then
					if VECTOR_NUMBER[member] then return T_NUMBER end
					if VECTOR_VECTOR[member] then return T_VECTOR end
				elseif lib == "string" then
					if STRING_NUMBER[member] then return T_NUMBER end
					if STRING_STRING[member] then return T_STRING end
				elseif lib == "table" then
					if member == "create" or member == "clone" or member == "pack" then return T_TABLE end
					if member == "concat" then return T_STRING end
				end
			end
		end
		return nil
	end

	visitExpr = function(node: AstExpr): Type
		local t: Type = T_ANY
		if node.kind == "ExprConstantNumber" or node.kind == "ExprConstantInteger" then
			t = T_NUMBER
		elseif node.kind == "ExprConstantString" then
			t = T_STRING
		elseif node.kind == "ExprConstantBool" then
			t = T_BOOLEAN
		elseif node.kind == "ExprConstantNil" then
			t = T_NIL
		elseif node.kind == "ExprInterpString" then
			for _, e in node.expressions do visitExpr(e) end
			t = T_STRING
		elseif node.kind == "ExprLocal" then
			local al = node["local"]
			local lt = localTypes[al]
			if lt ~= nil then
				t = lt
			elseif al.annotation ~= nil then
				hasAnnotations = true
				local resolved = resolveType(al.annotation, nil)
				localTypes[al] = resolved
				t = resolved
			end
		elseif node.kind == "ExprGroup" or node.kind == "ExprInstantiate" then
			t = visitExpr(node.expr)
		elseif node.kind == "ExprTypeAssertion" then
			visitExpr(node.expr)
			hasAnnotations = true
			t = resolveType(node.annotation, nil)
		elseif node.kind == "ExprUnary" then
			local inner = visitExpr(node.expr)
			local op = node.op
			if op == 0 then
				t = T_BOOLEAN
			elseif op == 2 then
				t = T_NUMBER
			elseif op == 1 then
				if inner.kind == "number" or inner.kind == "vector" then
					t = inner
				end
			end
		elseif node.kind == "ExprBinary" then
			local lt = visitExpr(node.left)
			local rt = visitExpr(node.right)
			local op = node.op
			if op >= 8 and op <= 13 then
				t = T_BOOLEAN
			elseif op <= 6 then
				if lt.kind == "vector" or rt.kind == "vector" then
					t = T_VECTOR
				elseif lt.kind == "number" and rt.kind == "number" then
					t = T_NUMBER
				end
			end
		elseif node.kind == "ExprIfElse" then
			visitExpr(node.condition)
			local tt = visitExpr(node.trueExpr)
			local ft = visitExpr(node.falseExpr)
			if tt.kind ~= "any" and tt.kind == ft.kind then
				t = tt
			end
		elseif node.kind == "ExprIndexName" then
			local baseExpr = node.expr
			local ot = visitExpr(baseExpr)
			local idx = node.index
			if ot.kind == "table" and ot.props ~= nil then
				local pt = ot.props[idx]
				if pt ~= nil then t = pt end
			elseif ot.kind == "vector" then
				if idx == "x" or idx == "y" or idx == "z" or idx == "X" or idx == "Y" or idx == "Z" then
					t = T_NUMBER
				end
			elseif baseExpr.kind == "ExprGlobal" and baseExpr.name == "vector"
				and (idx == "zero" or idx == "one") then
				t = T_VECTOR
			end
		elseif node.kind == "ExprIndexExpr" then
			local ot = visitExpr(node.expr)
			visitExpr(node.index)
			if ot.kind == "table" and ot.indexerValue ~= nil then
				t = ot.indexerValue
			end
		elseif node.kind == "ExprCall" then
			local fn = node.func
			visitExpr(fn)
			for _, arg in node.args do visitExpr(arg) end
			local bt = builtinCallReturn(node)
			if bt ~= nil then
				t = bt
			elseif fn.kind == "ExprLocal" then
				local al = fn["local"]
				local rt = fnReturnTypes[al]
				if rt ~= nil then
					t = rt
				else
					local lt = localTypes[al]
					if lt ~= nil and lt.kind == "function" and lt.ret ~= nil then
						t = lt.ret
					end
				end
			end
		elseif node.kind == "ExprFunction" then
			local meta = visitFunc(node)
			t = if meta.returnType ~= nil then { kind = "function", ret = meta.returnType } else T_FUNCTION
		elseif node.kind == "ExprTable" then
			for _, item in node.items do
				if item.key ~= nil then visitExpr(item.key) end
				visitExpr(item.value)
			end
			t = T_TABLE
		end
		if t ~= T_ANY then
			exprTypes[node] = t
		end
		return t
	end

	visitBlock = function(block: AstStatBlock)
		local top = pushAliases(block)
		for _, stat in block.body do visitStat(stat) end
		popAliases(top)
	end

	visitStat = function(stat: AstStat)
		if stat.kind == "StatBlock" then
			visitBlock(stat)
		elseif stat.kind == "StatLocal" then
			local valTypes: { Type } = {}
			for i, e in stat.values do valTypes[i] = visitExpr(e) end
			for i, var in stat.vars do
				if var.annotation ~= nil then
					hasAnnotations = true
					local t = resolveType(var.annotation, nil)
					localTypes[var] = t
					if t.kind == "function" and t.ret ~= nil then
						fnReturnTypes[var] = t.ret
					end
				else
					local vt = valTypes[i]
					if vt ~= nil and vt ~= T_ANY then
						localTypes[var] = vt
						if vt.kind == "function" and vt.ret ~= nil then
							fnReturnTypes[var] = vt.ret
						end
					end
				end
			end
		elseif stat.kind == "StatLocalFunction" then
			local fnNode = stat.func
			local fnLocal = stat.name
			if fnLocal ~= nil and fnNode.returnAnnotation ~= nil then
				hasAnnotations = true
				local rt = resolveReturnPack(fnNode.returnAnnotation, fnNode.generics)
				if rt ~= nil then
					fnReturnTypes[fnLocal] = rt
					localTypes[fnLocal] = { kind = "function", ret = rt }
				end
			end
			visitFunc(fnNode)
		elseif stat.kind == "StatFunction" then
			visitExpr(stat.name)
			visitFunc(stat.func)
		elseif stat.kind == "StatAssign" then
			for _, v in stat.vars do visitExpr(v) end
			for _, e in stat.values do visitExpr(e) end
		elseif stat.kind == "StatCompoundAssign" then
			visitExpr(stat.var)
			visitExpr(stat.value)
		elseif stat.kind == "StatExpr" then
			visitExpr(stat.expr)
		elseif stat.kind == "StatReturn" then
			for _, e in stat.list do visitExpr(e) end
		elseif stat.kind == "StatIf" then
			visitExpr(stat.condition)
			visitBlock(stat.thenbody)
			local elsebody = stat.elsebody
			if elsebody ~= nil then
				if elsebody.kind == "StatBlock" then
					visitBlock(elsebody)
				else
					visitStat(elsebody)
				end
			end
		elseif stat.kind == "StatWhile" then
			visitExpr(stat.condition)
			visitBlock(stat.body)
		elseif stat.kind == "StatRepeat" then
			local bodyNode = stat.body
			local top = pushAliases(bodyNode)
			for _, s in bodyNode.body do visitStat(s) end
			visitExpr(stat.condition)
			popAliases(top)
		elseif stat.kind == "StatFor" then
			visitExpr(stat.from)
			visitExpr(stat.to)
			if stat.step ~= nil then visitExpr(stat.step) end
			localTypes[stat.var] = T_NUMBER
			visitBlock(stat.body)
		elseif stat.kind == "StatForIn" then
			local valTypes: { Type } = {}
			local values = stat.values
			local vars = stat.vars
			for i, e in values do valTypes[i] = visitExpr(e) end
			if #vars == 2 and #values == 1 then
				local v0 = values[1]
				if v0.kind == "ExprCall" and #v0.args == 1 and v0.func.kind == "ExprGlobal" then
					local argT = exprTypes[v0.args[1]]
					if argT ~= nil and argT.kind == "table" and argT.indexerValue ~= nil then
						if v0.func.name == "ipairs" then
							localTypes[vars[1]] = T_NUMBER
							localTypes[vars[2]] = argT.indexerValue
						elseif v0.func.name == "pairs" then
							if argT.indexerKey ~= nil then localTypes[vars[1]] = argT.indexerKey end
							localTypes[vars[2]] = argT.indexerValue
						end
					end
				else
					local vt0 = valTypes[1]
					if vt0 ~= nil and vt0.kind == "table" and vt0.indexerValue ~= nil then
						if vt0.indexerKey ~= nil then localTypes[vars[1]] = vt0.indexerKey end
						localTypes[vars[2]] = vt0.indexerValue
					end
				end
			end
			for _, var in vars do
				if var.annotation ~= nil then
					hasAnnotations = true
					localTypes[var] = resolveType(var.annotation, nil)
				end
			end
			visitBlock(stat.body)
		end
	end

	visitBlock(root)

	return {
		nativeModule = nativeModule,
		strictMode = strictMode,
		hasAnnotations = hasAnnotations,
		funcMeta = funcMeta,
		localTypes = localTypes,
		exprTypes = exprTypes,
	}
end

return TypeInfo
