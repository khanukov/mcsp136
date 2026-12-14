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
    `Proof136.PacketMachine, `Proof136.TwoSAT, `Proof136.Learning,
    `Proof136.Stack, `Proof136.Reader, `Proof136.Terms, `Proof136.NetProgram, `Proof136.PanelProgram,
    `Proof136.HashProgram, `Proof136.MatrixProgram, `Proof136.ShortOracle, `Proof136.FormulaProgram,
    `Proof136.StackBounds,
    `Proof136.Polynomial, `Proof136.Rates, `Proof136.Grid, `Proof136.SparseInputs,
    `Proof136.Toeplitz, `Proof136.Cover, `Proof136.Slim,
    `Proof136.Horizon, `Proof136.Boundary, `Proof136.Client, `Proof136.HorizonGame,
    `Proof136.SlimProgram, `Proof136.HorizonProgram, `Proof136.Register, `Proof136.Channel, `Proof136.OnePass,
    `Proof136.Format135, `Proof136.Bridge135, `Proof136.Ordered, `Proof136.Network,
    `Proof136.Multiplexer, `Proof136.Shatter, `Proof136.TeacherLower, `Proof136.Projection, `Proof136.ShortQuery,
    `Proof136.Compact, `Proof136.CompactStream, `Proof136.StreamLower, `Proof136]
  let mut cs : Std.HashMap Name ConstantInfo := {}
  -- Replay in dependency order. Each file has its own private-name scope.
  -- Preserve every checked declaration and reset only elaborator bookkeeping
  -- between files, since private helpers can share a user-visible name.
  let mut checked := env
  for m in modules do
    let mut localDecls : Std.HashMap Name ConstantInfo := {}
    let (d,_) ← readModuleData (← findOLean m)
    for c in d.constants do
      if (checked.toKernelEnv.find? c.name).isNone then
        localDecls := localDecls.insert c.name c
        cs := cs.insert c.name c
    checked := Environment.ofKernelEnv (← checked.replay localDecls).toKernelEnv
  for n in [`Sparse.Ordered.general,
    `Sparse.Ordered.orderedSearch,
    `Sparse.Ordered.teacherLower,
    `Sparse.Ordered.properize, `Sparse.Ordered.noTeacherGap,
    `Sparse.Ordered.circuitLower,
    `Sparse.Network.fullPrefix,
    `Sparse.Network.compile,
    `Sparse.Horizon.slimSound,
    `Sparse.Horizon.slimYes,
    `Sparse.Horizon.checkSpec,
    `Sparse.Toe.collision,
    `Sparse.Short.learning,
    `Sparse.Short.streaming,
    `Sparse.Short.matrix,
    `Sparse.Short.bitSpec,
    `Sparse.Short.nearQuadratic,
    `Sparse.Short.quadraticLength,
    `Sparse.Short.streamLower,
    `Sparse.Short.malformed,
    `Sparse.Short.shortScan,
    `Sparse.Short.trafficEq,
    `Sparse.optimalLF,
    `Sparse.compactMCSP,
    `Sparse.binaryMCSP, `Sparse.localResources, `Sparse.fixedOracleMCSP,
    `Sparse.equivalenceLearning, `Sparse.Tableau.packetToQBF, `Sparse.Tableau.satSpec,
    `Sparse.Tableau.outerReduction, `Sparse.Tableau.compileSpec, `Sparse.Tableau.questionRoundTrip, `Sparse.uniformOracleMCSP,
    `Sparse.Stack.uniformToStack, `Sparse.Stack.quantifiedMachine, `Sparse.Stack.programSpec, `Sparse.Stack.execCode, `Sparse.Stack.stackBound,
    `Sparse.Stack.lengthPoly, `Sparse.shortOracleMCSP, `Sparse.stackLocal, `Sparse.streamExact,
    `Sparse.lengthError, `Sparse.Rates.planTime, `Sparse.twoClockBound,
    `Sparse.jointMCSP135, `Sparse.Format135.compileBack, `Sparse.Format135.encodedValue,
    `Sparse.quadraticMCSP, `Sparse.Horizon.twoBlocks, `Sparse.Horizon.initialBound,
    `Sparse.jointPrefix,
    `Sparse.Horizon.circuitSeparated,
    `Sparse.Horizon.wireSpec,
    `Sparse.Horizon.malformed,
    `Sparse.Horizon.localBound,
    `Sparse.Horizon.channel,
    `Sparse.Horizon.mustFind,
    `Sparse.Horizon.queryBound,
    `Sparse.Horizon.rawStream,
    `Sparse.Horizon.prefixStream,
    `Sparse.Horizon.gridHit,
    `Sparse.Horizon.persistentBits] do
    unless !env.contains n && (checked.toKernelEnv.find? n).isSome do throw (IO.userError "missing target")
  -- Audit every replayed theorem, including private and generated helpers.
  let mut seen : CollectAxioms.State := {}
  let mut count := 0
  for (name, ci) in cs do
    if ci matches .thmInfo _ then
      unless (checked.toKernelEnv.find? name).isSome do throw (IO.userError s!"missing {name}")
      let (_, state) := ((CollectAxioms.collect name).run checked).run seen
      seen := state
      count := count + 1
  for a in seen.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do
      throw (IO.userError s!"unexpected dependency {a}")
  IO.println s!"Axiom allowlist OK for {count} replayed theorem declarations"
  IO.println s!"Kernel replay OK, {modules.size} modules"
