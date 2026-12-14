# Proof map for version 0.6.0

The main statements are at the end of [Proof136.lean](Proof136.lean). Read [Inspect.lean](Inspect.lean) for the full list of entry points and run `lake env lean Inspect.lean` to see their types. The project fixes the code lengths, protocols and binary languages explicitly. It does not assume the existence of a good counting oracle.

## Proof dependencies

All declaration names below are under `Sparse` unless otherwise indicated.

| Claim | Files and declarations |
|---|---|
| General LF learner, Theorem 1 | [Ordered](Proof136/Ordered.lean) defines first, Tree, run and Proper. Its orderedSearch uses first-disagreement separation, and general discharges it for n ≤ L. |
| General streaming argument | [Client](Proof136/Client.lean) proves installSpec, probeSpec, scanSpec, exactResult and shortDepth. [Ordered](Proof136/Ordered.lean) proves allAddresses. |
| Lemma 2, simultaneous isolation | [Toeplitz](Proof136/Toeplitz.lean) proves triangular and collision. [Cover](Proof136/Cover.lean) proves half, simultaneous and capacity. [Slim](Proof136/Slim.lean) proves room, margin, slimYes and slimSound. |
| Lemma 3, progress | [Horizon](Proof136/Horizon.lean) defines Live, Past and the decreasing potential. [Boundary](Proof136/Boundary.lean) proves missed, crossed, mustFind, nextNo and pointLocated. |
| General two-block predicate | [HorizonGame](Proof136/HorizonGame.lean) proves slimGame, testSpec and checkSpec. These statements identify the verifier even inside the numerical gap. |
| Corollary 4, arbitrary address lengths | [Circuit](Proof136/Circuit.lean), [SparseInputs](Proof136/SparseInputs.lean) and [Grid](Proof136/Grid.lean) prove circuitSeparated, gridHit and adjacentCell. [Client](Proof136/Client.lean) proves queryBound and quadratic. |
| Theorem 5, no teacher-cost gap | [Projection](Proof136/Projection.lean) proves projection, decodeSpec, properize and noTeacherGap. The tree simulation fixes target-independent auxiliary replies. |
| Theorem 6, LF lower bound | [Network](Proof136/Network.lean) compiles actual gates. [Multiplexer](Proof136/Multiplexer.lean) implements columns. [Shatter](Proof136/Shatter.lean) proves fullPrefix. [TeacherLower](Proof136/TeacherLower.lean) proves freeze, leafPrefix, teacherLower and circuitLower. The combined statement is optimalLF. |
| Corollary 7, streaming lower bound | [StreamLower](Proof136/StreamLower.lean) proves causal, live, force and streamLower for the compact algorithm. |
| Compact query sizes and block lengths | [ShortQuery](Proof136/ShortQuery.lean) proves roundTrip, normReply, sizeEq, widths and nearQuadratic. [Compact](Proof136/Compact.lean) proves compiled, bitSpec, shortScan, matrix and quadraticLength. |
| Exact circuit run | [CompactStream](Proof136/CompactStream.lean) proves malformed, trafficEq, streaming and learning. The combined statement compactMCSP includes presentation in the MCSP-135 format. |
| Explicit matrix and size | [SlimProgram](Proof136/SlimProgram.lean), [HorizonProgram](Proof136/HorizonProgram.lean) and [Stack](Proof136/Stack.lean) give expressionSpec, expressionCost, programPoly and execCode. |
| Alternate parser | [Format135](Proof136/Format135.lean) and [Bridge135](Proof136/Bridge135.lean) prove lengthRatio, encodedValue, compileBack, forward, backward and run135. |
| Expanded program protocol | [Register](Proof136/Register.lean), [Channel](Proof136/Channel.lean) and [OnePass](Proof136/OnePass.lean) give persistentBits, channel, initialBound, localBound, rawStream and twoBlocks. [Reader](Proof136/Reader.lean) and [StackBounds](Proof136/StackBounds.lean) supply the word semantics. See quadraticMCSP and jointMCSP135. |

## Scope of the claims

1. **Target access.** A teacher reply is an address or equality. The log is kept separately from the checkpoint. Only the selected code must satisfy the entire checkpoint. The log can count repeated codes, and its version space can be larger than the set consistent with the full prefix. The log length bound follows from 2ᵐU² ≤ 2²ᴸ and U ≥ 1 in a live state. One more attempt can fail.
2. **Projection.** A query about the closest legal table in prefix length simulates an arbitrary proposal. Equal finite mismatch positions prove unrealizability because the alphabet is binary. The transformed finite tree may precompute fixed oracle branches. The polynomial-time implementation for efficiently evaluable proposals on page 5 is a separate mathematical observation.
3. **Lower bounds.** The LF adversary allows arbitrary proposals, free fixed advice and free output guesses. It needs only correctness on realizable inputs. The first true mismatch may occur before the first free bit. The class realizes all assignments to an initial interval, with a separate valid extension for each assignment. The streaming adversary charges the actual L-bit extraction rule. It gives no bound against an arbitrary streaming client.
4. **Compact language.** Short.language decodes unary n and s, the log and fixed data fields. It checks shape and evaluates a compiled stack predicate. Normalization discards unused historical fields and replaces fixed positions by a mask. Only the reply is preserved. The raw input fold distinguishes malformed length (outer none) and certified nonexistence (inner none). The exact traffic count qA measures outgoing bits. The existential and universal lengths are the actual blocks of this language.
5. **Expanded language.** Stack.fixedLanguage instead receives a program, with both blocks padded to the message length. Short.shortScan equates prefix states and counts. The register size transfers by that equality. The channel identity 2W + 3q is proved for the expanded transmission with W program-message bits. No such clock is needed for the compact traffic theorem.
6. **Machine model.** Program size, the finite matrix computation and the bounded word reader for the expanded format are formal. The conversion to conventional tape operations, polynomial cost of constructing the program and client bit-time analysis are on paper. No efficient evaluation of the quantified truth function is assumed inside the class definition. Optional conditional implications in the historical modules supply no premises to the main theorems.

## Reproduction

[verify.sh](verify.sh) builds with the pinned dependencies. [audit.py](audit.py) checks names, proof shortcuts, module coverage and individual axiom dependencies. [Replay136](Replay136.lean) imports the stated Lean and mathlib dependencies and replays project declarations in dependency order using Lean's kernel. The trusted base includes those imports and the kernel. The allowlist is propext, Classical.choice and Quot.sound. The [log](run.log) records 555 named reports and 2,032 replayed theorem declarations in 63 modules.

[Smoke.lean](Smoke.lean) checks the circuit encodings, malformed messages and numerical examples. [horizon_tests.py](horizon_tests.py) and [ordered_tests.py](ordered_tests.py) exercise both extremes of the gap, which can differ from the actual predicate inside the gap. They cover 1,795 address searches, 1,144 stream runs, 1,144 teacher runs, 18,432 projection cases, minimax depths 1 through 5 and 285 exact Toeplitz histograms. The earlier Python suites remain as regressions. The proof of the compiled predicate is independent of these finite tests.

## Provenance

* [MCSP-135, cfea631](https://github.com/khanukov/mcsp135/tree/cfea631fa8d1915dbd66a4690eb8c3dd9789b9af) contributed the parser and field codec in Format135. Its header lists the source ranges from MCSP/Proof.lean, MCSP/Codec.lean and MCSP/Serialize.lean. Channel adapts the write, answer and clear construction of MCSP/Integrated.lean.
* [MCSP-136, 91e26a8](https://github.com/khanukov/mcsp136/tree/91e26a87a3d558c9cfb3a8d94287dfb2a3296493) supplies the boundary, sparse grid and expanded channel. The earlier panel, modular hash and tableau modules are retained for comparison.
* [MCSP-138, 976f1e9](https://github.com/khanukov/mcsp138/tree/976f1e97407d9860159b93a4d2be745fcdbe5b9e) contributes ideas and adapted MIT code from Median/Hash.lean and Median/Shatter.lean. Rectangular Toeplitz hashing uses zero offset. The circuit construction compiles into this project's concrete gate format and covers the range in Theorem 6. No assumption about the earlier optional reductions enters the proof.
* Two modules from [p-np2](third_party/p-np2/README.md) retain Apache-2.0. The author's other code in this distribution is MIT-licensed.
