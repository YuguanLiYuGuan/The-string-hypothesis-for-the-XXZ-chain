/-
An audit program, not a source of mathematical declarations.
Module loading follows LeanChecker.replayFromImports (Kim Morrison, Sebastian
Ullrich, copyright 2023 Kim Morrison, Apache-2.0, Lean 4.36.0, 611c117b,
https://github.com/leanprover/lean4/blob/v4.36.0/src/lean/LeanChecker.lean).
Modified to check direct imports and replay a topological batch in a single
kernel environment. The inherited list is empty for a fresh rebuild.
Every duplicate theorem must match the full record, including its proof.
-/
import Lean.CoreM
import Lean.Replay

open Lean

def readNames (file : String) : IO (Array Name) := do
  return (← IO.FS.lines file).map String.toName

private def loadData (m : Name) (known : NameSet) : IO ModuleData := do
  let file ← findOLean m
  let mut files := #[file]
  for level in [OLeanLevel.server, OLeanLevel.private] do
    let part := level.adjustFileName file
    if ← part.pathExists then files := files.push part
  let parts ← readModuleDataParts files
  if h : parts.size = 0 then throw <| IO.userError "empty data" else
  for imp in parts[0].1.imports do
    unless known.contains imp.module do
      throw <| IO.userError s!"missing import of {m}: {imp.module}"
  return parts[parts.size - 1].1

-- Lean.Replay may silently accept a repeated theorem signature. Compare its
-- proof as well, using Lean's alpha equivalence on expressions.
private def sameTheorem (a b : ConstantInfo) : Bool :=
  a.isTheorem && b.isTheorem && a == b &&
    a.value? (allowOpaque := true) == b.value? (allowOpaque := true)

def main (args : List String) : IO Unit := do
  let [base,todo,prior] := args | throw <| IO.userError "need base, sequence, inherited"
  initSearchPath (← findSysroot)
  let mods ← readNames todo
  let inherited ← readNames prior
  let frozen : NameSet := NameSet.ofList inherited.toList
  let libs ← readNames base
  let env ← importModules (libs.map fun m => { module := m }) {} 0
  let mut known : NameSet := {}
  for m in env.header.moduleNames do known := known.insert m
  for m in mods do
    if known.contains m then throw <| IO.userError s!"already imported: {m}"
  IO.println s!"base {env.header.moduleNames.size}, to replay {mods.size}"
  let mut core := env.toKernelEnv
  let mut owners : Std.HashMap Name Name := {}
  let mut n56 := 0
  let mut t56 := 0
  let mut seen56 : NameSet := {}
  for m in inherited ++ mods do
    let old := frozen.contains m
    let data ← if old then do
      let some idx := env.getModuleIdx? m | throw <| IO.userError s!"not inherited: {m}"
      pure env.header.moduleData[idx.toNat]!
    else loadData m known
    unless data.constNames.size == data.constants.size do throw <| IO.userError s!"array sizes {m}"
    let mut batch : Std.HashMap Name ConstantInfo := {}
    let mut th := 0
    for n in data.constNames, ci in data.constants do
      if n != ci.name || ci.isAxiom then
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
        if old then
          if ci.isTheorem then
            let some val := core.find? n | throw <| IO.userError s!"missing inherited theorem {n}"
            unless sameTheorem ci val do throw <| IO.userError s!"incompatible inherited theorem {m} {n}"
        else if let some val := core.find? n then
          unless sameTheorem ci val do throw <| IO.userError s!"different library value {m} {n}"
          IO.println s!"LIBRARY\t{m}\t{n}"
        owners := owners.insert n m
      if m.toString.startsWith "Original56." && !seen56.contains n then
        seen56 := seen56.insert n
        n56 := n56 + 1
        if ci.isTheorem then t56 := t56 + 1
      IO.println s!"DECL\t{m}\t{if ci.isTheorem then 1 else 0}\t{n}"
      if ci.isTheorem then th := th + 1
      batch := batch.insert n ci
    unless batch.size = data.constants.size do throw <| IO.userError s!"name collision {m}"
    unless old do core ← core.replay batch
    for n in data.constNames, ci in data.constants do
      if !ci.isUnsafe && !ci.isPartial && (core.find? n).isNone then throw <| IO.userError s!"omission {n}"
    known := known.insert m
    let status := if old then "INHERITED" else "PASS"
    IO.println s!"{status}\t{m}\t{batch.size}\t{th}"
    (← IO.getStdout).flush
  -- The inherited modules are already part of the initial environment.
  -- Lean can emit the same private equation theorem twice. Reject all unequal records.
  if !inherited.isEmpty then
    for m in env.header.moduleNames, data in env.header.moduleData do
      unless frozen.contains m do
        for n in data.constNames, other in data.constants do
          if let some origin := owners[n]? then
            if frozen.contains origin then
              let some val := core.find? n | throw <| IO.userError s!"missing theorem {n}"
              unless sameTheorem other val do throw <| IO.userError s!"different imported proof {m} {n}"

  IO.println s!"UNIQUE56 {n56} {t56}"
  IO.println s!"COMPLETE {mods.size}"
