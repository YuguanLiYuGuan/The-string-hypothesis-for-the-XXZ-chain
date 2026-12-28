import XXZString
import Lean

/-! Check each reader-facing declaration against the indicated implementation.
This program is separate from the mathematical library. -/

open Lean

set_option maxHeartbeats 40000000

run_cmd do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut total := 0
  let mut theorems := 0
  for line in (← IO.FS.lines "Index/EntryPoints.tsv").toList.drop 1 do
    let [item, mod, publicName, sourceModule, sourceName, _, kind] := line.splitOn "\t"
      | throwError "malformed entry {line}"
    let a := publicName.toName
    let b := sourceName.toName
    if seen.contains a then throwError "duplicate {a}"
    seen := seen.insert a
    let some c := env.find? a | throwError "missing {a}"
    let some d := env.find? b | throwError "missing {b}"
    for (n, expected) in [(a, mod), (b, sourceModule)] do
      let some idx := env.getModuleIdxFor? n | throwError "no module {n}"
      unless env.header.moduleNames[idx.toNat]! == expected.toName do
        throwError "wrong module for {n}"
    if c.isAxiom || c.isUnsafe || c.isPartial || c.type.hasSorry then throwError "unsafe {a}"
    let some body := c.value? (allowOpaque := true) | throwError "no body {a}"
    unless !body.hasSorry && body.consumeMData.isConstOf b do
      throwError "expected the original constant {b} as the body of {a}, got {body}"
    unless c.type == d.type do
      throwError "type mismatch {a} versus {b}"
    unless (kind == "theorem") == c.isTheorem do throwError "incorrect kind {a}"
    let axs ← collectAxioms a
    unless axs.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "extra axiom {a} {axs}"
    IO.println s!"PASS\t{item}\t{a}\t{b}\t{axs}"
    total := total + 1
    if c.isTheorem then theorems := theorems + 1
  for m in env.header.moduleNames, data in env.header.moduleData do
    if m.toString == "XXZString" || m.toString.startsWith "XXZString." ||
        m.toString.startsWith "XXZProofs." then
      for ci in data.constants do
        let renamed := m == `XXZProofs.AngleColumn || m == `XXZProofs.AngleRows
        let added := #[`XXZProofs.BoundsPhaseDistance, `XXZProofs.BoundsSectorRestriction,
          `XXZProofs.BoundsUniformRationalLimits, `XXZProofs.BoundsMinorDerivative,
          `XXZProofs.BoundsRunLogarithms].contains m
        if renamed || added then
          let axs ← collectAxioms ci.name
          unless !ci.isAxiom && !ci.isPartial && !ci.isUnsafe && !ci.type.hasSorry &&
              !(ci.value? (allowOpaque := true)).any Expr.hasSorry &&
              axs.all (fun x => x == ``propext || x == ``Classical.choice || x == ``Quot.sound) do
            throwError "unsafe declaration or extra axiom in proof module {ci.name} {axs}"
          let group := if renamed then "RENAMED" else "PROOF"
          IO.println s!"{group}\t{m}\t{ci.name}\t{axs}"
        else unless seen.contains ci.name do throwError "unindexed declaration {ci.name}"
  IO.println s!"COMPLETE {total} entries, {theorems} theorems"
  let mut indexed : NameSet := {}
  let mut count := 0
  for row in ← IO.FS.lines ".lake/guide/declarations.tsv" do
    let [name, mod] := row.splitOn "\t" | throwError "malformed reference {row}"
    let n := name.toName
    if indexed.contains n then throwError "duplicate reference {n}"
    indexed := indexed.insert n
    let some c := env.find? n | throwError "unavailable reference {n}"
    let some idx := env.getModuleIdxFor? n | throwError "missing module for {n}"
    unless env.header.moduleNames[idx.toNat]! == mod.toName do
      throwError "incorrect module for {n}"
    if c.isAxiom || c.isUnsafe || c.isPartial || c.type.hasSorry ||
        (c.value? (allowOpaque := true)).any Expr.hasSorry then throwError "bad reference {n}"
    let axs ← collectAxioms n
    unless axs.all (fun x => x == ``propext || x == ``Classical.choice || x == ``Quot.sound) do
      throwError "extra axiom {n} {axs}"
    IO.println s!"REFERENCE\t{n}\t{mod}\t{axs}"
    count := count + 1
  IO.println s!"INDEXED {count}"
