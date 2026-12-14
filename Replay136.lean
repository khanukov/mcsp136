import Lean
import Lean.Replay
open Lean
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let deps := #[`Std, `Mathlib.Data.Fintype.BigOperators,
    `Mathlib.Algebra.BigOperators.Ring.Finset, `Mathlib.Algebra.Order.BigOperators.Group.Finset,
    `Mathlib.Data.ZMod.Basic, `Mathlib.Tactic.Linarith, `Mathlib.Tactic.Ring,
    `Mathlib.Tactic.Positivity, `Mathlib.Tactic.NormNum]
  let env ← importModules (deps.map fun m => {module := m}) {}
  let modules := #[`Core136, `Proof136.Isolation, `Proof136.Gap, `Proof136.Sample,
    `Proof136.Protocol, `Proof136.Synthesis, `Proof136.Stream, `Proof136.Circuit,
    `Proof136.Game, `Proof136.Bounds, `Proof136.Binary, `Proof136.Packet, `Proof136.Local, `Proof136]
  let mut cs : Std.HashMap Name ConstantInfo := {}
  for m in modules do
    let (d,_) ← readModuleData (← findOLean m)
    for c in d.constants do
      if !env.contains c.name then cs := cs.insert c.name c
  let checked ← env.replay cs
  for n in [`Sparse.binaryMCSP, `Sparse.localResources] do
    unless !env.contains n && checked.contains n do throw (IO.userError "missing target")
  IO.println s!"Kernel replay OK, {modules.size} modules"
