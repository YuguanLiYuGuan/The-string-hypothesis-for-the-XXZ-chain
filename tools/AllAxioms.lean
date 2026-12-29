/-
Standalone audit for a fresh build, run with
lean -j1 --run tools/AllAxioms.lean .lake/full/modules.txt .lake/full/external.txt

The dependency edges follow Lean 4.36.0's Lean.collectAxioms, including
opaque bodies, constructors of inductives, and private declarations.
https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Util/CollectAxioms.lean
We read the kernel expressions directly, without trusting serialized axiom
lists. This complements the separate kernel replay in tools/Replay.lean.
-/
import Lean.CoreM
import Lean.Util.FoldConsts

open Lean

private def loadNames (file : String) : IO (Array Name) := do
  let names := (← IO.FS.lines file).map String.toName
  if names.isEmpty || names.contains .anonymous ||
      (Std.HashSet.ofList names.toList).size != names.size then
    throw <| IO.userError s!"empty or duplicate module list entry in {file}"
  return names

private def moduleData (env : Environment) (m : Name) : IO ModuleData := do
  let some i := env.getModuleIdx? m | throw <| IO.userError s!"missing module {m}"
  return env.header.moduleData[i]!

private def importClosure (env : Environment) (roots : List Name) : IO (Std.HashSet Name) := do
  let mut seen : Std.HashSet Name := {}
  let mut todo := roots
  while let m :: rest := todo do
    todo := rest
    unless seen.contains m do
      seen := seen.insert m
      for i in (← moduleData env m).imports do todo := i.module :: todo
  return seen

-- Bits 0..2 encode the permitted axioms. Bit 3 tracks any unsafe or partial
-- dependency, including a reference to a compiler-generated implementation.
private def axioms (mask : Nat) : List Name := Id.run do
  let mut result := []
  if mask &&& 4 != 0 then result := ``propext :: result
  if mask &&& 2 != 0 then result := ``Quot.sound :: result
  if mask &&& 1 != 0 then result := ``Classical.choice :: result
  return result

private def ownMask (ci : ConstantInfo) (root : Name) : IO Nat := do
  if ci.isAxiom then
    if ci.name == ``Classical.choice then return 1
    if ci.name == ``Quot.sound then return 2
    if ci.name == ``propext then return 4
    throw <| IO.userError s!"forbidden axiom {ci.name} reachable from {root}"
  return if ci.isUnsafe || ci.isPartial then 8 else 0

private inductive Work where
  | visit (n : Name)
  | finish (index parentLow parentMask : Nat)

private abbrev Cache := Std.HashMap Name Nat

-- Iterative Tarjan traversal. Completed entries are masks below 16, active
-- entries are stack positions plus 16. A whole strongly connected component
-- receives one union of all masks, so a constructor cannot be cached before
-- the remaining constructors of the same inductive have been inspected.
private def audit (env : Kernel.Environment) (root : Name) (initial : Cache) : IO Cache := do
  let mut cache := initial
  let mut active : Array Name := #[]
  let mut work := [Work.visit root]
  let mut low := 0
  let mut mask := 0
  while let w :: rest := work do
    work := rest
    match w with
    | .visit n =>
      if let some x := cache[n]? then
        if x < 16 then mask := mask ||| x else low := min low x
      else
        let some ci := env.find? n | throw <| IO.userError s!"unknown dependency {n} of {root}"
        let idx := active.size + 16
        cache := cache.insert n idx
        active := active.push n
        work := .finish idx low mask :: work
        low := idx
        mask ← ownMask ci root
        for d in ci.type.getUsedConstants do work := .visit d :: work
        if let some body := ci.value? (allowOpaque := true) then
          for d in body.getUsedConstants do work := .visit d :: work
        if let .inductInfo info := ci then
          for d in info.ctors do work := .visit d :: work
    | .finish idx parentLow parentMask =>
      if low == idx then
        while active.size + 16 > idx do
          cache := cache.insert active.back! mask
          active := active.pop
      low := min low parentLow
      mask := mask ||| parentMask
  unless active.isEmpty && cache[root]? == some mask && mask < 16 do
    throw <| IO.userError s!"incomplete traversal at {root}"
  return cache

-- Lean also gives a user-written partial def an ._unsafe_rec helper, but
-- its logical parent is opaque. Require a safe definition in the same module.
private def generated (env : Environment) (ci : ConstantInfo) : Bool := Id.run do
  let n := ci.name.getPrefix
  let some parent := env.toKernelEnv.find? n | return false
  unless parent.isDefinition && !parent.isUnsafe && !parent.isPartial &&
      env.getModuleIdxFor? n == env.getModuleIdxFor? ci.name && ci.isDefinition do return false
  match ci.name with
  | .str _ "_unsafe_rec" => return ci.isPartial
  | .str (.str _ "ctorIdx") "_impl" => return ci.isUnsafe
  | _ => return false

def main (args : List String) : IO Unit := do
  let [projectFile, externalFile] := args | throw <| IO.userError "need project and external module lists"
  let modules ← loadNames projectFile
  let libs ← loadNames externalFile
  initSearchPath (← findSysroot)
  let env ← importModules ((libs.push `XXZString).map fun m => { module := m }) {} 0
  let base ← importClosure env libs.toList
  let full ← importClosure env [`XXZString]
  let project := Std.HashSet.ofList modules.toList
  for m in modules do
    unless full.contains m && !base.contains m do throw <| IO.userError s!"wrong project module {m}"
  for m in full do
    unless base.contains m || project.contains m do throw <| IO.userError s!"omitted module {m}"
  let kernel := env.toKernelEnv
  let mut cache : Cache := {}
  let mut owners : Std.HashMap Name Name := {}
  let mut theorems := 0
  let mut records := 0
  let mut proofs := 0
  let mut helpers := 0
  let mut allMask := 0
  let out ← IO.getStdout
  for m in modules do
    let data ← moduleData env m
    unless data.constants.size == data.constNames.size do throw <| IO.userError s!"bad arrays {m}"
    let mut inModule : Std.HashSet Name := {}
    let mut th := 0
    for n in data.constNames, ci in data.constants do
      if ci.name != n || ci.isAxiom || inModule.contains n then
        throw <| IO.userError s!"bad declaration {m} {n}"
      inModule := inModule.insert n
      let some idx := env.getModuleIdxFor? n | throw <| IO.userError s!"missing origin {n}"
      let origin := env.header.moduleNames[idx]!
      let some val := kernel.find? n | throw <| IO.userError s!"missing record {n}"
      unless ci == val && ci.value? (allowOpaque := true) == val.value? (allowOpaque := true) do
        throw <| IO.userError s!"different declaration or proof {m} {n} from {origin}"
      if origin != m && !ci.isTheorem then throw <| IO.userError s!"wrong origin {m} {n} from {origin}"
      if let some first := owners[n]? then
        unless ci.isTheorem do throw <| IO.userError s!"repeated declaration {m} {n}"
        out.putStrLn s!"SHARED\t{first}\t{m}\t{n}"
      else
        owners := owners.insert n m
        if base.contains origin then out.putStrLn s!"LIBRARY\t{m}\t{n}"
        if ci.isTheorem then theorems := theorems + 1
      if ci.isUnsafe || ci.isPartial then
        unless generated env ci do throw <| IO.userError s!"unsafe or partial declaration {m} {n}"
        out.putStrLn s!"GENERATED\t{m}\t{n}"
        helpers := helpers + 1
      cache ← audit kernel n cache
      let some mask := cache[n]? | throw <| IO.userError s!"missing audit {m} {n}"
      if mask >= 8 && !generated env ci then throw <| IO.userError s!"unsafe or partial dependency {m} {n}"
      allMask := allMask ||| mask
      out.putStrLn s!"AXIOMS\t{m}\t{if ci.isTheorem then 1 else 0}\t{n}\t{axioms mask}"
      if ci.isTheorem then th := th + 1
    records := records + data.constants.size
    proofs := proofs + th
    out.putStrLn s!"PASS\t{m}\t{data.constants.size}\t{th}"
    out.flush
  out.putStrLn s!"AUDIT\t{modules.size}\t{owners.size}\t{theorems}\t{records}\t{proofs}\t{helpers}\t{axioms allMask}"
  out.putStrLn s!"COMPLETE {modules.size}"
