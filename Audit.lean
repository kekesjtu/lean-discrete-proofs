import Lean
import Lean.Replay

/-!
After `lake build`, run `lake env lean --run Audit.lean`.
Replay the proof modules' declarations using Lean's kernel, in an environment
initialized from the imports of that file alone. Check the transitive
axiom dependencies of every theorem in each file together.
-/

open Lean

def auditModule (moduleName : Name) (expected : List Name) : IO Unit := do
  let path ← findOLean moduleName
  let (md, _) ← readModuleData path
  let env ← importModules md.imports {} (trustLevel := 0)
  let mut values : Std.HashMap Name ConstantInfo := {}
  let mut theorems := #[]
  let mut generated := 0
  for c in md.constants do
    -- Match Lean.Environment.replay. An executable code-generation artifact
    -- (for example an unsafe specialization of Finset.sum) is not a kernel
    -- proof declaration. Never exempt a theorem, even here.
    if c.isUnsafe || c.isPartial then
      if c matches .thmInfo _ then throw <| IO.userError s!"Unsafe theorem: {c.name}"
      generated := generated + 1
      continue
    match c with
    | .axiomInfo _ => throw <| IO.userError s!"Unexpected logical axiom: {c.name}"
    | .thmInfo _ => theorems := theorems.push c.name
    | _ => pure ()
    values := values.insert c.name c
  for t in expected do
    unless theorems.contains t do
      throw <| IO.userError s!"Missing theorem {t} in {moduleName}"
  let verified ← Lean.Environment.replay values env
  let mut st : Lean.CollectAxioms.State := {}
  for t in theorems do
    unless verified.contains t do
      throw <| IO.userError s!"Theorem was not replayed: {t}"
    let (_, st') := ((Lean.CollectAxioms.collect t).run verified).run st
    st := st'
  for ax in st.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throw <| IO.userError s!"Unexpected axiom in {moduleName}: {ax}"
  IO.println s!"PASS {moduleName} : {theorems.size} theorem declarations, {generated} nonlogical compiler declarations skipped"
  IO.println s!"  axioms = {st.axioms}"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  auditModule `HigherBases [`SGraph.graph_statement, `SGraph.minimum]
  auditModule `Hypercombs [`CombProof.comb_sector, `CombProof.comb_strict,
    `CombProof.polynomial_formula, `CombProof.partial_hypercomb]
  auditModule `Statements [`SGraph.card_words, `SGraph.total_eq_sum, `SGraph.median_by_sum,
    `CombProof.partial_degree, `CombProof.partial_statement]
  IO.println "PASS: all proof modules were replayed."
