# Upstream machine semantics

Copyright 2024–2026 Dmitry Khanukov. Distributed under the [Apache License 2.0](LICENSE).

Both files originate in [khanukov/p-np2 at 88f8c84](https://github.com/khanukov/p-np2/tree/88f8c84eb0026a2f991640a7cc45c337ee2251c0/pnp3/Complexity/Uniform/V1).

| Upstream path under pnp3/Complexity/Uniform/V1 | Local file | Changes |
|---|---|---|
| Machine.lean | [Machine.lean](../../Proof136/Machine.lean) | Byte-for-byte copy |
| PolynomialTime.lean | [PolynomialTime.lean](../../Proof136/PolynomialTime.lean) | Local import path and modification notice only |

## Why these two files

UniformTM fixes the control independently of input length. It defines the tape, initial configuration, clamped moves, terminal absorption and exact verdict semantics. PolynomialTime supplies the clocks and UniformP. Both compile under the local Lean 4.19.0 toolchain. No other upstream module or external proof artifact is needed.

The upstream [StepBundle](https://github.com/khanukov/p-np2/blob/88f8c84eb0026a2f991640a7cc45c337ee2251c0/pnp3/Complexity/Uniform/V1/StepBundle.lean) proves correctness and gate counts for a step on an encoded configuration. The [older circuit compiler](https://github.com/khanukov/p-np2/blob/88f8c84eb0026a2f991640a7cc45c337ee2251c0/pnp3/Complexity/Simulation/Circuit_Compiler.lean) proves a nonuniform family result for another machine interface. Neither supplies a machine for the MCSP-136 matrix, nor an end-to-end running-time proof for writing its quantified queries. The [GapMCSP verifier scaffold](https://github.com/khanukov/p-np2/blob/88f8c84eb0026a2f991640a7cc45c337ee2251c0/pnp3/Complexity/TMVerifier/GapMCSPVerifier.lean) concerns a different problem and size threshold.

The local tableau translation generates clauses directly from the UniformTM transition function. Its correctness, size, serialization and use in MCSP-136 are checked in this repository. See the [audit](../../AUDIT.md) for theorem names and assumptions.
