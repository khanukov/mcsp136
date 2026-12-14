# Proof map • MCSP-135 and MCSP-136 • 0.5.0

The principal statements are [Sparse.quadraticMCSP, Sparse.jointPrefix and Sparse.jointMCSP135](Proof136.lean). The first statement fixes one language on all strings, then gives one exponent for all n, s and streams. The word machine has two assignment blocks. Its final configuration is computed by a fold. The main theorems have no unresolved mathematical premises and require no promise about the table. Use [Inspect.lean](Inspect.lean) to print the actual types and axiom reports.

## What the proof checks

| Step in the preprint | Source | Key declarations |
|---|---|---|
| Legal descriptions and semantics | [Circuit](Proof136/Circuit.lean) | legal, computes, coverage, wireCount |
| Lemma 2, first disagreement | [SparseInputs](Proof136/SparseInputs.lean) | untouched, deleteOne, firstBit, circuitSeparated |
| Lemma 3, ordered addresses | [Grid](Proof136/Grid.lean) | depthBound, spreadMono, hits, gridHit, adjacentCell |
| Lemma 4, one certificate for all fibers | [Isolation](Proof136/Isolation.lean), [Gap](Proof136/Gap.lean) | simultaneous, capacity, powerMargin, small_accept, small_sound |
| Log, checkpoint, support, potential | [Horizon](Proof136/Horizon.lean) | Past, Live, decrease, restrictSmall, observed, recorded |
| Lemma 5 and the two searches | [Boundary](Proof136/Boundary.lean) | missed, crossed, mustFind, adjacent, nextNo, pointLocated |
| Deterministic decision protocol | [Protocol](Proof136/Protocol.lean), [Client](Proof136/Client.lean) | extractSpec, installSpec, probeSpec, updateSpec, scanSpec, exactResult |
| Theorem 1, counting decisions | [Client](Proof136/Client.lean) | totalBound, queryBound, quadratic, shortDepth |
| Two finite blocks | [Game](Proof136/Game.lean), [Binary](Proof136/Binary.lean), [HorizonGame](Proof136/HorizonGame.lean) | gameSmall, firstOnto, secondOnto, testSpec, checkSpec |
| Compiler and costs | [HorizonProgram](Proof136/HorizonProgram.lean) | lightSpec, expressionSpec, expressionCost, wireSpec, runs, bitsPoly, countPoly |
| Bank codec | [Register](Proof136/Register.lean) | recover, storeExact, persistentBits, payloadPoly |
| One-bit channel | [Channel](Proof136/Channel.lean) | tickPort, sendPort, channel |
| Raw stream and local bounds | [OnePass](Proof136/OnePass.lean) | malformed, initialBound, localBound, prefixStream, rawStream, jointPoly |
| Theorem 6, all strings | [Reader](Proof136/Reader.lean), [StackBounds](Proof136/StackBounds.lean), [OnePass](Proof136/OnePass.lean) | transition, readerBound, runUnique, twoBlocks |
| Corollary 7, MCSP-135 output | [Format135](Proof136/Format135.lean), [Bridge135](Proof136/Bridge135.lean) | lengthRatio, queryLimit, encodedValue, compileBack, forward, backward, run135 |

## Details worth checking

1. The log is a list of individual observations. Its version space can be larger than the set consistent with the entire prefix. Only the selected code must pass the universal prefix comparison. Requiring every counted competitor to pass that comparison would change the matrix.
2. A correct prediction can force an update. The proof uses the negative endpoint of the pick search. On an early error it uses restriction of the actual family of hashes. The restriction property is stronger than two numerical promises about the gap.
3. Every accepted point reduces the upper bound U to floor(8U/15). Repeated addresses are allowed. The invariant is 2ᵏU² ≤ 2²ᴸ after k successful records. A live state has k ≤ 2L. The last failing attempt is charged separately. The client never computes an exact population.
4. The grid may repeat values. Binary search preserves a true and a false endpoint. The first-disagreement lemma is used only when a full solution exists, which suffices for sound rejection. The final code matches every address, including all skipped by the grid.
5. The register stores presence bits, addresses and labels only for its log. Unused panel fields in the shared internal event structure are provably zero. The witness decoder retains spare padding to reuse the previous binary layout. No panel is extracted from the oracle.
6. The external stream is a fold over bits. The outer none indicates a length error and the inner none certifies that no circuit exists. All calls have polynomial length on the actual adaptive path. The word verifier reads each bit once, including on malformed strings. The port trace counts 2W + 3q actions on W transmitted bits and q queries, with input paused.
7. The bank bound excludes a saturating cursor and the observational reply counter. The port clock measures communication. Program construction, ordinary evaluation time, transient workspace and simulation on a conventional tape are outside that clock. Section 6 gives a mathematical bit implementation argument. Enumerating assignments in the definition of fixedLanguage can be extremely expensive.

## Reproduction and regression checks

Run the commands in [README.md](README.md). The [verification script](verify.sh) builds with the checked-in toolchain and dependency lockfile. The [axiom audit](audit.py) checks every explicitly named theorem in the proof modules and the module list. [Replay136](Replay136.lean) replays all project modules in dependency order inside an environment containing the stated standard and mathlib imports. It also checks the dependencies of generated theorem declarations. This uses the Lean kernel. The trusted base includes that kernel and the imported libraries. Allowed logical dependencies are propext, Classical.choice and Quot.sound.

[run.log](run.log) contains the output after build messages for 457 named results and 1,721 theorem declarations in 49 modules. The [Lean tests](Smoke.lean) include the sparse grid, the eligibility predicate, the new and old query limits and a circuit passed through both encodings. [horizon_tests.py](horizon_tests.py) covers 1,795 address recoveries and 1,144 stream cases. These include all truth tables for up to three variables and budgets zero and one, plus synthetic classes that force the boundary branches. The Python tests implement the two extremal gap predicates, which need not coincide with the modular language inside the gap. They complement the proofs of the actual compiled language. Three earlier Python suites remain as regression tests.

## Provenance

* [MCSP-135, cfea631](https://github.com/khanukov/mcsp135/tree/cfea631fa8d1915dbd66a4690eb8c3dd9789b9af) contributed the parser and field codec in Format135. The source excerpts are from MCSP/Proof.lean, MCSP/Codec.lean and MCSP/Serialize.lean, with ranges in the file header. Channel adapts the write, answer and clear construction of MCSP/Integrated.lean. This distribution includes the author's code under MIT.
* [MCSP-136, 8218e93](https://github.com/khanukov/mcsp136/tree/8218e9322c06a885b7e61f9ea330768c049b00e5) contains the previous [paper](https://github.com/khanukov/mcsp136/blob/8218e9322c06a885b7e61f9ea330768c049b00e5/paper.pdf) and [proof map](https://github.com/khanukov/mcsp136/blob/8218e9322c06a885b7e61f9ea330768c049b00e5/AUDIT.md). The panel proof, tableau route and optional clock and machine implications remain available. Neither uniformOracleMCSP nor twoClockBound is a premise of the new theorems.
* [p-np2](third_party/p-np2/README.md) supplied two modules under Apache-2.0. The current oracle uses the direct program compiler. It does not require a supplied tape machine.
* [MCSP-138](https://github.com/khanukov/mcsp138/tree/976f1e97407d9860159b93a4d2be745fcdbe5b9e) provides context on proper prediction. Its proofs and any assumptions of its optional reductions are independent of this project.
