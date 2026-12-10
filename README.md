# Lamia

A Luau parser, optimizing compiler, and interpreter written in Luau.

## Quick Start

Requires [Lute](https://github.com/luau-lang/lute) 1.0.0 (pinned in `rokit.toml`).

```luau
local Lamia = require("@lamia")

-- Interpret
print(Lamia.run("return 6 * 7")) -- 42

-- Emit IR translation to Luau
local emitted = Lamia.emit("local s = 0 for i = 1, 10 do s += i end return s")

-- Mount an external plugin
local plugin = require("<plugin path>")
Lamia.mount(plugin)
```

## Roblox Build

Build a standalone Roblox `ModuleScript` model (`dist/Lamia.rbxm`, including `LuauParser`) from [default.project.json](default.project.json):

```powershell
rokit install
rojo build -o dist/Lamia.rbxm
```
