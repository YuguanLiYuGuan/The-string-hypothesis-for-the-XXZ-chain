/- Compare records from two builds without importing either into an environment.
The input has three columns: module, earlier object path, fresh object path.
Only single-part modules differ in the recorded builds. -/
import Lean.CoreM

open Lean

private def readSingle (path : System.FilePath) : IO ModuleData := do
  if (← (OLeanLevel.server.adjustFileName path).pathExists) ||
      (← (OLeanLevel.private.adjustFileName path).pathExists) then
    throw <| IO.userError "only single-part modules supported"
  let parts ← readModuleDataParts #[path]
  let some (data, _) := parts[0]? | throw <| IO.userError "missing module data"
  unless parts.size == 1 && !data.isModule && data.constants.size == data.constNames.size do
    throw <| IO.userError "unexpected module format"
  return data

def main (args : List String) : IO Unit := do
  let [file] := args | throw <| IO.userError "expected a TSV path"
  let mut count := 0
  let mut constants := 0
  let mut theorems := 0
  for line in ← IO.FS.lines file do
    let [m, oldPath, freshPath] := line.splitOn "\t" | throw <| IO.userError "malformed row"
    let old ← readSingle oldPath
    let fresh ← readSingle freshPath
    unless old.imports == fresh.imports && old.constNames == fresh.constNames do
      throw <| IO.userError s!"different imports or names in {m}"
    let mut proofs := 0
    for c in old.constants, d in fresh.constants do
      unless c == d && c.type == d.type &&
          c.value? (allowOpaque := true) == d.value? (allowOpaque := true) do
        throw <| IO.userError s!"different declaration or proof in {m} {c.name}"
      if c.isTheorem then proofs := proofs + 1
    count := count + 1
    constants := constants + old.constants.size
    theorems := theorems + proofs
    IO.println s!"MATCH\t{m}\t{old.constants.size}\t{proofs}"
  IO.println s!"COMPLETE {count} modules, {constants} records, {theorems} theorems"
