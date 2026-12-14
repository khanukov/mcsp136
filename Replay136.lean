import Lean
import Lean.Replay
open Lean
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let deps := #[`Std, `Mathlib.Data.Fin.Basic, `Mathlib.Logic.Equiv.Fin.Basic, `Mathlib.Data.Fintype.BigOperators,
    `Mathlib.Algebra.BigOperators.Ring.Finset, `Mathlib.Algebra.Order.BigOperators.Group.Finset,
    `Mathlib.Data.ZMod.Basic, `Mathlib.Tactic.Linarith, `Mathlib.Tactic.Ring,
    `Mathlib.Tactic.Positivity, `Mathlib.Tactic.NormNum]
  let env ← importModules (deps.map fun m => {module := m}) {}
  let modules := #[`Core136, `Proof136.Isolation, `Proof136.Gap, `Proof136.Sample,
    `Proof136.Protocol, `Proof136.Synthesis, `Proof136.Stream, `Proof136.Circuit,
    `Proof136.Game, `Proof136.Bounds, `Proof136.Binary, `Proof136.Packet, `Proof136.Local,
    `Proof136.Machine, `Proof136.PolynomialTime, `Proof136.CNF, `Proof136.Tableau,
    `Proof136.Query, `Proof136.Language, `Proof136.Encoding, `Proof136.FiniteControl,
    `Proof136.PacketMachine, `Proof136.TwoSAT, `Proof136.Learning, `Proof136]
  let mut cs : Std.HashMap Name ConstantInfo := {}
  for m in modules do
    let (d,_) ← readModuleData (← findOLean m)
    for c in d.constants do
      if !env.contains c.name then cs := cs.insert c.name c
  let checked ← env.replay cs
  for n in [`Sparse.binaryMCSP, `Sparse.localResources, `Sparse.fixedOracleMCSP,
    `Sparse.equivalenceLearning, `Sparse.Tableau.packetToQBF, `Sparse.Tableau.satSpec,
    `Sparse.Tableau.outerReduction, `Sparse.Tableau.compileSpec, `Sparse.Tableau.questionRoundTrip, `Sparse.uniformOracleMCSP] do
    unless !env.contains n && checked.contains n do throw (IO.userError "missing target")
  -- Audit every replayed theorem, including private and generated helpers.
  let mut seen : CollectAxioms.State := {}
  let mut count := 0
  for (name, ci) in cs do
    if ci matches .thmInfo _ then
      unless checked.contains name do throw (IO.userError s!"missing {name}")
      let (_, state) := ((CollectAxioms.collect name).run checked).run seen
      seen := state
      count := count + 1
  for a in seen.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do
      throw (IO.userError s!"unexpected dependency {a}")
  IO.println s!"Axiom allowlist OK for {count} replayed theorem declarations"
  IO.println s!"Kernel replay OK, {modules.size} modules"
