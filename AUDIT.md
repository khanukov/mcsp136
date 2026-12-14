# Audit and theorem map • 0.4.1

## Result

Version 0.4.1 updates authorship, disclosure, licensing and citation. The Lean sources and the reference verification log are identical to [version 0.4.0](https://github.com/khanukov/mcsp136/tree/8cfbcdf478751851b9834b9e14499dd1cfdce04d).

[Sparse.shortOracleMCSP](Proof136.lean) has the quantifier order **∃ e, ∀ n s table**. It proves exact circuit search, a reply limit, a per-question length bound on all reached nodes, a bound on their summed lengths and a simultaneous polynomial bound including the persistent payload. It has no oracle-correctness or efficient-verifier hypothesis. The oracle's truth is fixed by [Reader](Proof136/Reader.lean). Evaluating the two quantifiers directly is expensive. The answer is a legal circuit within the supplied bound or a proof-level negative result. Minimality and canonical output are outside the task.

Two separate word streams occur in this result.

* **Truth table.** A left fold on raw bits uses an external saturating cursor. A bad length yields an outer failure. On 2ⁿ bits the fold agrees with the indexed driver, including its final reply count. The inner failure means no valid code computes the given table.
* **Query.** An initial one bit, three unary lengths, then unary instructions describe a matrix over two input blocks. The two blocks are independently padded to the query length. A fixed deterministic reader consumes one bit per transition, including the terminators. After i steps the counters sum to at most i. Stack depth and each vector length are at most i. Every integer is below 2^(i+1). These statements cover arbitrary binary strings.

Theorem 1 uses fixed-width packets via viaWire. Theorem 1A specializes the same logical requests to program text via writeRequest. An older, independent construction in Proposition 5 uses a negated CNF and exponential finite control. The direct program compiler avoids that cost. The descriptions counted in the survivor set are bit strings, including any distinct legal encodings with equal functions.

## Proof dependencies

| Manuscript | Lean file under Proof136/ | Main declarations and role |
|---|---|---|
| §1 | Circuit | parsePack, coverage, wireCount. Structured net, encoding and evaluation |
| §2 | Isolation | collisionBound, half, simultaneous, capacity. Modular subset sums and simultaneous isolation |
| §2 | Gap | powerMargin, clear_iff, small_accept, small_sound. Gap, constants and the packed universal challenge |
| §3 | Sample | tailBound, price, costly, sample, samplePanel. Exact finite weights and existence of a short panel |
| §3 | Protocol | play, chain, fillSpec, extractSpec, cutSpec. Interactive bit decisions, bisection and extraction |
| §§3–4 | Synthesis | estimatePlan, witnessPanel, rebuildSpec. Concrete test linked to every successful rebuild |
| §4 | Stream | installed, advanceInv, scanInv, finalSpec, streamSearch. Empty and live branches, replay, exactness, request count |
| §5 | Game | challenge, gameSmall, matrix, gameSpec, seedWidth. Explicit total matrix on typed inputs |
| §5 | Bounds | searchOnly, widths, reply_eq. Every question on the actual execution has bounded components |
| §5 | Binary | firstOnto, secondOnto, binarySpec. Bit-block decoders are surjective |
| §5 | Packet | historyGet, roundTrip, packetSpec, wireEq, transport. Fixed-width packets and equivalence of answers |
| §§4–5 | Local | restore, installCost, updateCost, outputCost. Payload codec and local reply budgets |
| Theorem 1 | ../Proof136.lean | driverEq, memoryBound, mcsp136, transportPrefix, binaryMCSP, localResources |
| §4 | Learning | learnFrom, equivalenceLearning. Arbitrary truthful counterexamples and exact learner reply count |
| §5.1 | Machine, PolynomialTime | Uniform V1 absorption, clocks, literal rejection. [Source and terms](third_party/p-np2/README.md) |
| §5.1 | CNF, Tableau | writeSpec, legalSpec, compileSpec, compileBound, atomCount. Unique run, accept and nonaccept polarity, clause counts |
| §5.1 | Query, Language | satSpec, qbfSpec, questionBound, uniformReduction. Flat indices, pins, universal trace quantification |
| §5.1 | Encoding | questionRoundTrip, oracleSpec, serializeBound. One total language and an explicit word-length bound |
| §5.1 | FiniteControl, PacketMachine | snapshots, finiteDecides, fallbackSize, packetToQBF. Explicit exponential machine and packet reduction |
| Proposition 5 | ../Proof136.lean | fixedOracleMCSP. All tables, one bit-string oracle and the same reply count |
| Optional alternative | ../Proof136.lean | uniformOracleMCSP. Requires implementsAll for one machine and exponent |
| §5.2 | Stack, Terms | execCode, codeSize, codeMax, foldCost. Structural induction on stack code and bounds for combinators |
| §5.2 | Reader, StackBounds | scanProgram, programTruth, readerBound, runExists, runUnique, quantifiedMachine. Padding, parsing, bounded values and exact transitions |
| §5.2 | NetProgram | checkSpec, netSpec, atSpec, checkCost, atCost. Evaluation and legality of the actual array representation |
| §5.2 | PanelProgram | meetsSpec, voteSpec, dissentSpec, pastSpec, matchSpec. Live tests, voting, disagreement, reconstruction and fixed bits |
| §5.2 | HashProgram | totalSpec, collideSpec, gameEval. Modular arithmetic on raw coefficients, one rival per hash |
| §5.2 | MatrixProgram | programSpec, programCost. Four request types linked to the original Boolean matrix |
| §5.2 | ShortOracle, Polynomial | issueSpec, requestBound, compiledRun, lengthPoly. Serialization, adaptive replies and polynomial closure |
| Theorem 1A | ../Proof136.lean | writtenBound, stackLocal, shortOracleMCSP, fedPrefix, streamExact, lengthError |
| §5.3 | FormulaProgram | fromSpec, fromBound, uniformToStack. Compile a negated CNF into the same format, with an encoded size bound |
| §6 | TwoSAT | innerReduction, innerBound, outerBound, outerReduction. The last requires a machine for the guessed inner test |
| §6 | Rates, ../Proof136.lean | compose, rootSpec, planTime, ordinary, twoClockBound. Discrete clock arithmetic on the actual adaptive path |

Core136.lean retains the initial generic lemmas for reproducibility. The new proof uses arithmetic and path lemmas from that file. Its earlier conditional theorems are not treated as unconditional guarantees. The old shift proof is superseded by modular isolation. The exact circuit format now uses three equal-width fields per slot, so L changed while its asymptotic order stayed the same.

## Failure cases and checks

* If the false lower bisection endpoint is replaced by the true upper endpoint, m=1 already permits a bad estimate. The test overrides queries above the universe size, including the initial upper endpoint.
* If the universal challenge gives one common competitor instead of one per hash, the two coordinate projections of the Boolean square pass the weakened test without isolating any point. isolation_tests.py checks this witness, 256 tiny games, 490 modular collision counts, nine exact tails and finite threshold margins.
* The majority of 1000, 0100 and 0010 agrees with 0000 without a valid answer in that class. This example uses a general class, not the full circuit class.
* tests.py explores 526336 bisection leaves and 110144 four-bit class/table combinations, using population majority. 31056 succeed, 64028 empty early and 15060 need final rejection. historical.py checks the previous proof's constants. These are finite regression tests and do not evaluate the full oracle at production sizes.
* audit.py collects public theorem and lemma declarations in the project's current source layout. It rejects unknown axiom dependencies, missing reports and proof shortcuts. Inspect.lean displays the top-level types independently.
* Replay136.lean imports Std and the selected mathlib modules, reads the 37 project modules separately and submits their safe, nonpartial declarations to the Lean kernel through Environment.replay. It checks key targets after replay and audits the union of axiom dependencies of all replayed theorem declarations, including private and generated helpers. The module order follows imports. Between modules, Environment.ofKernelEnv preserves the accumulated checked kernel environment and resets the elaborator's private-name index. Lookups use the kernel environment so declarations from earlier modules remain visible. Pinned dependencies remain trusted. This uses the same Lean kernel, with no claim of an independent kernel implementation.
* Smoke.lean checks empty clauses, bad input, quantifier order, timeout, absorption, exact counts, the raw word reader, arithmetic instructions, bad tags, underflow, trailing bits and a compiled two-input AND circuit. No formal proof imports it.

The clean reference build with Lean 4.19.0 checked **331 named theorem reports**. Kernel replay audited **1,305 theorem declarations** including generated helpers. The totals overlap. The only accepted axioms are propext, Classical.choice and Quot.sound. [run.log](run.log) records the output after Lake's build messages.

## Remaining verification boundary

**The finite construction is unconditional.** In Sparse.Tableau, legalSpec identifies the unique tableau with the real run on its input. Nonacceptance includes timeout. Universal quantification uses the negated nonacceptance CNF. Existential quantification of a legal accepting run gives ordinary SAT. For m input bits, q states, B steps and a pinned prefix of length k, let W = m+B+1 and R = q+4W. There are V = m+(B+1)R variables and D = k+2R+B·3qW·2R+1 clauses of width at most five. The encoded length is at most V+4+(D+1)+D(6+5(V+1)). Enumeration of the truth definition is a reference semantics.

**The direct compiler closes the query-length gap.** The search uses a fixed stack language, for which a complete word transition function is given. No instruction evaluates an arbitrary program, verifier or oracle. Even intermediate values of malformed programs are bounded. uniformToStack shows how arbitrary Uniform V1 polynomial-time matrices with two blocks map to this language, including the size of the unary text. A unary instruction can read a bit, a Boolean or arithmetic operation can act on a bounded word, and a gate operation can append one result after two wire reads. A transition is a word-machine operation. The paper explains its polynomial simulation by bit operations.

**What remains on paper.** There is no costed tape implementation of the compiler, the streaming client or the uniform many-one reduction. The persistent payload bound excludes live temporaries. The older [packet route](Proof136/PacketMachine.lean) still has a conditional theorem asking for one control with implementsAll. This premise is absent from shortOracleMCSP. The formula language of Proposition 5 and the program language of Theorem 1A are different decision problems.

**SAT.** Rates.Clock a b T bounds (log₂(T(u)) rounded down plus one) to the b-th power by a constant times the a-th power of the same length measure on u. The convention at zero is one. With b positive and a² < 2b², twoClockBound charges U(T(length)) at every reached node. For every fixed e and all sufficiently large n it bounds the sum plus N(n+s+2)ᵉ by N·2ʳ for some r³ ≤ n² at s = 2^⌈√n⌉. This is an implication for numerical functions. The instantiation from a SAT solver, simulation on a single work tape and costs of reductions are mathematical arguments. No lower bound is proved.

## Comparison and priority

| Construction | Task and assumptions | Oracle and count | Length / space | Work |
|---|---|---|---|---|
| [Bshouty et al.](https://doi.org/10.1006/jcss.1996.0032) | Realizable equivalence learning of circuits | deterministic third level or randomized NP assistance, polynomial resources in the corresponding regimes | polynomial | deterministic polynomial or expected polynomial |
| [MMW](https://people.csail.mit.edu/rrw/MCSP-MKTP-stoc19.pdf), Alg. 1, Thm. 1.2 | One-pass search, s at least n | third-level implementation, order N/(s log s) scheduled block merges for large N, each may use multiple decisions | near-linear in s up to logs | N times near-linear in s, update near quadratic in s |
| MMW Thm. 4.1 | Search including oracle circuits | function oracle, one block answer per merge | order s log s | linear in N in that oracle model |
| Relaxed merge, direct deduction | ordinary threshold search | second level, O(L) decisions per block | polynomial | N times polynomial |
| MCSP-136 | all inputs, ordinary circuits | fixed second level, O(n L²) decisions | polynomial in n+s | N times polynomial, polynomial update |

[CHMY, ECCC revision](https://eccc.weizmann.ac.il/report/2020/103/revision/1/download/) Lemma 16 restates the MMW decision-oracle costs. Lemma 9 motivates separate local simulation. Do not compare a function-valued oracle with a one-bit query as equal units. The phrase sparse calls describes frequency only. The oracle language itself need not be sparse.

Sipser-style isolation and approximate counting are established ideas. The separate [CSLib Frontier formalization](https://www.cslib.io/cslib-frontier/CslibFrontier/Probability/ApproximateCounting.html) covers a randomized estimator. [Shaltiel and Umans](https://doi.org/10.1007/s00037-007-0218-9) obtain deterministic NP-assisted exact learning under a hardness assumption. Neither the use of hashing nor the general concept of approximate counting is a priority claim here.

### Companion manuscripts

* [MCSP-135 v0.3.0](https://github.com/khanukov/mcsp135/tree/cfea631fa8d1915dbd66a4690eb8c3dd9789b9af) has the same deterministic asymptotic decision bound. It minimizes binary matrix hash range on Cartesian powers. The present approach first brackets the live population without monotonicity, then uses modular subset sums to certify all disagreement bounds. The constants 2L and 3L concern different code formats. Version 0.4.0 introduced verified compilation to a fixed word verifier.
* [MCSP-138 v0.3.0](https://github.com/khanukov/mcsp138/tree/7b6f5514df04e518fbc7a5056f1b5394cb3c1c60) keeps a proper predictor. It uses third-level decisions deterministically or second-level decisions with randomization. MCSP-136 only requires a proper final answer.

The public comparison is specific to those revisions. A common journal submission with MCSP-135 is preferable to separate claims for the same asymptotic theorem. The standalone source package makes this proof independently reproducible. Publication priority and peer review remain separate questions.
