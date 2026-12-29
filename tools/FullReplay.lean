/-
Copyright (c) 2023 Kim Morrison. All rights reserved.
Released under Apache 2.0 license. See Notices/Apache-2.0.txt.
Authors of LeanChecker: Kim Morrison, Sebastian Ullrich

Adapted from LeanChecker.replayFromImports via tools/Replay.lean.
https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/lean/LeanChecker.lean
Changes: check the full inventory and import order, exclude project objects
from the initial environment, compare shared proofs, and replay one module
at a time in a single kernel environment.

Put the fresh output first in LEAN_PATH, followed by the locked external
libraries. From the project root, after tools/prepare.py and compilation:
lean -j1 --run tools/FullReplay.lean .lake/full/external.txt .lake/full/modules.txt
-/
import Lean.CoreM
import Lean.Replay
import Lean.Util.Sorry

open Lean

private def parseName (s : String) : IO Name := do
  let n := s.toName
  unless !n.isAnonymous && !n.hasNum && n.toString (escape := false) == s &&
      (s.splitOn ".").all (fun part =>
        !part.isEmpty && part.toList.all (fun c => c.isAlphanum || c == '_')) do
    throw <| IO.userError s!"invalid module name '{s}'"
  return n

private def readNames (file : String) : IO (Array Name) := do
  let mut seen : NameSet := {}
  let mut names := #[]
  for line in ← IO.FS.lines file do
    let n ← parseName line
    if seen.contains n then throw <| IO.userError s!"duplicate module {n} in {file}"
    seen := seen.insert n
    names := names.push n
  if names.isEmpty then throw <| IO.userError s!"empty list {file}"
  return names

-- The seven implementation modules in XXZProofs also occur on the guide list.
private def checkInventory (mods : Array Name) : IO NameSet := do
  let mut project : NameSet := {}
  for row in (← IO.FS.lines "Index/ProofSources.tsv").toList.drop 1 do
    let [name, _, _, _, _] := row.splitOn "\t" | throw <| IO.userError "invalid source index"
    let n ← parseName name
    if project.contains n then throw <| IO.userError s!"duplicate source {n}"
    project := project.insert n
  for n in ← readNames ".lake/guide/modules.txt" do project := project.insert n
  let listed := NameSet.ofList mods.toList
  for n in project do
    unless listed.contains n do throw <| IO.userError s!"missing project module {n}"
  for n in mods do
    unless project.contains n do throw <| IO.userError s!"unindexed project module {n}"
  unless mods.size == 4833 && mods.back? == some `XXZString do
    throw <| IO.userError "expected 4833 modules ending with XXZString"
  return project

private def loadData (dir : System.FilePath) (m : Name) : IO ModuleData := do
  let file := modToFilePath dir m "olean"
  unless ← file.pathExists do throw <| IO.userError s!"missing fresh object {file}"
  let server := OLeanLevel.server.adjustFileName file
  let priv := OLeanLevel.private.adjustFileName file
  let split ← server.pathExists
  unless split == (← priv.pathExists) do throw <| IO.userError s!"incomplete parts {m}"
  let parts ← readModuleDataParts (if split then #[file, server, priv] else #[file])
  let some (main, _) := parts[0]? | throw <| IO.userError s!"empty object {m}"
  unless main.isModule == split do throw <| IO.userError s!"wrong set of object parts {m}"
  let some (data, _) := parts.back? | throw <| IO.userError s!"missing private data {m}"
  unless data.imports == main.imports && data.constNames.size == data.constants.size do
    throw <| IO.userError s!"inconsistent data {m}"
  return data

-- Lean.Replay accepts a duplicate theorem on signature alone. Compare the
-- entire theorem record, including the proof (Lean Expr alpha equivalence).
private def sameTheorem (a b : ConstantInfo) : Bool :=
  match a, b with
  | .thmInfo x, .thmInfo y => x == y && x.value == y.value
  | _, _ => false

def main (args : List String) : IO Unit := do
  let [base, todo] := args | throw <| IO.userError "need external imports and project sequence"
  let mods ← readNames todo
  let project ← checkInventory mods
  let libs ← readNames base
  for m in libs do
    if project.contains m then throw <| IO.userError s!"project module in external list: {m}"
  initSearchPath (← findSysroot)
  let dir :: rest ← searchPathRef.get | throw <| IO.userError "missing output directory"
  unless !rest.isEmpty && (← dir.isDir) do throw <| IO.userError "put fresh output first in LEAN_PATH"
  -- Read project objects directly from dir. No fallback to other caches.
  searchPathRef.set rest
  let env ← importModules (libs.map fun m => { module := m }) {} 0
  let mut known : NameSet := {}
  for m in env.header.moduleNames do
    if project.contains m then throw <| IO.userError s!"project module already imported: {m}"
    known := known.insert m
  for m in libs do
    unless known.contains m do throw <| IO.userError s!"missing external import {m}"
  IO.println s!"base {env.header.moduleNames.size}, to replay {mods.size}"
  let mut core := env.toKernelEnv
  let mut owners : Std.HashMap Name Name := {}
  let mut referenced : NameSet := {}
  let mut seen56 : NameSet := {}
  let mut t56 := 0
  for m in mods do
    let data ← loadData dir m
    for imp in data.imports do
      unless known.contains imp.module do
        throw <| IO.userError s!"missing or out-of-order import of {m}: {imp.module}"
      if project.contains imp.module then referenced := referenced.insert imp.module
    let mut batch : Std.HashMap Name ConstantInfo := {}
    let mut th := 0
    for n in data.constNames, ci in data.constants do
      if batch.contains n || n != ci.name || ci.isAxiom || ci.type.hasSorry ||
          (ci.value? (allowOpaque := true)).any Expr.hasSorry then
        throw <| IO.userError s!"bad constant {m} {n}"
      if ci.isUnsafe || ci.isPartial then
        -- Lean.Replay excludes the compiler implementations of recursive
        -- definitions. Use the same whitelist as S8 and log each exclusion.
        unless (n.toString.endsWith "._unsafe_rec" || n.toString.endsWith ".ctorIdx._impl")
            && !ci.isTheorem do
          throw <| IO.userError s!"unexpected generated implementation {m} {n}"
        IO.println s!"GENERATED\t{m}\t{n}"
      if let some first := owners[n]? then
        let some val := core.find? n | throw <| IO.userError s!"missing shared constant {n}"
        unless sameTheorem ci val do throw <| IO.userError s!"incompatible shared declaration {first} {m} {n}"
        IO.println s!"SHARED\t{first}\t{m}\t{n}"
      else
        if let some val := core.find? n then
          unless sameTheorem ci val do throw <| IO.userError s!"different library value {m} {n}"
          IO.println s!"LIBRARY\t{m}\t{n}"
        owners := owners.insert n m
      if m.getRoot == `Original56 && !seen56.contains n then
        seen56 := seen56.insert n
        if ci.isTheorem then t56 := t56 + 1
      IO.println s!"DECL\t{m}\t{if ci.isTheorem then 1 else 0}\t{n}"
      if ci.isTheorem then th := th + 1
      batch := batch.insert n ci
    core ← core.replay batch
    for ci in data.constants do
      if !ci.isUnsafe && !ci.isPartial && (core.find? ci.name).isNone then
        throw <| IO.userError s!"omission {m} {ci.name}"
    known := known.insert m
    IO.println s!"PASS\t{m}\t{batch.size}\t{th}"
    (← IO.getStdout).flush
  -- Topological order plus a unique root ensures that every listed module
  -- belongs to the import closure of XXZString.
  for m in mods do
    unless m == `XXZString || referenced.contains m do
      throw <| IO.userError s!"unreachable project module {m}"
  IO.println s!"UNIQUE56 {seen56.size} {t56}"
  IO.println s!"COMPLETE {mods.size}"
