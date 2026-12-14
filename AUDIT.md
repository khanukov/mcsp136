# Audit and theorem map • 0.2.0

## Result

The finite theorem is unconditional. The Lean entry points in [Proof136.lean](Proof136.lean) are **Sparse.binaryMCSP** (all n, s and tables) and **Sparse.localResources** (any description class, table and in-range prefix). The only foundational dependencies reported for these are propext, Classical.choice and Quot.sound. A successful build checks theorem statements, not authorship, novelty, peer review or correspondence to additional claims.

The formal model reads exactly 2ⁿ bits. Gate descriptions are bounded arrays in topological order with constants, AND, OR and NOT. The result is threshold search. Neither optimal gate count nor a canonical code is promised. Truth of a finite existential-universal predicate is used as a unit-cost decision. The executable client operates on a payload containing panels, addresses and labels. The finite sets of all valid codes and the proof-only predicate oracle are used to justify the protocol. The final result uses encoded requests via viaWire.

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

Core136.lean retains the initial generic lemmas for reproducibility. The new proof uses arithmetic and path lemmas from that file. Its earlier conditional theorems are not treated as unconditional guarantees. The old shift proof is superseded by modular isolation. The exact circuit format now uses three equal-width fields per slot, so L changed while its asymptotic order stayed the same.

## Failure cases and checks

* If the false lower bisection endpoint is replaced by the true upper endpoint, m=1 already permits a bad estimate. The test overrides queries above the universe size, including the initial upper endpoint.
* If the universal challenge gives one common competitor instead of one per hash, the two coordinate projections of the Boolean square pass the weakened test without isolating any point. isolation_tests.py checks this witness, 256 tiny games, 490 modular collision counts, nine exact tails and finite threshold margins.
* The majority of 1000, 0100 and 0010 agrees with 0000 without a valid answer in that class. This example uses a general class, not the full circuit class.
* tests.py explores 526336 bisection leaves and 110144 four-bit class/table combinations, using population majority. 31056 succeed, 64028 empty early and 15060 need final rejection. historical.py checks the previous proof's constants. These are finite regression tests and do not evaluate the full oracle at production sizes.
* audit.py collects all named theorem declarations in the project's current source layout. It rejects unknown axiom dependencies, missing reports and proof shortcuts. Inspect.lean displays the top-level types independently.
* Replay136.lean imports Std and the selected mathlib modules, reads the 14 project modules separately and submits their safe, nonpartial declarations to the Lean kernel through Environment.replay. It checks that both main theorems appear only after replay. Dependencies remain trusted. This uses the same Lean kernel, with no claim of an independent kernel implementation.

## Remaining verification boundary

The formal statement counts calls, gives the bit format of the input and both quantified strings, and proves an encoding bound for the persistent payload. It does not bound scratch allocated by Lean, prove a costed uniform compiler from the matrix to Boolean circuits, or implement an input-length checker on a Turing machine. Theorem 2 has a direct polynomial-loop and circuit-unrolling argument. The one-tape simulation, Cook–Levin time accounting, exponent substitution and the learning corollary are also outside the Lean proof. Any assertion that the entire manuscript is machine verified would be inaccurate.

## Comparison and priority

| Construction | Task and assumptions | Oracle and count | Length / space | Work |
|---|---|---|---|---|
| [Bshouty et al.](https://doi.org/10.1006/jcss.1996.0032) | Realizable equivalence learning of circuits | deterministic third level or randomized NP assistance, polynomial resources in the corresponding regimes | polynomial | deterministic polynomial or expected polynomial |
| [MMW](https://people.csail.mit.edu/rrw/MCSP-MKTP-stoc19.pdf), Alg. 1, Thm. 1.2 | One-pass search, s at least n | third-level implementation, order N/(s log s) scheduled block merges for large N, each may use multiple decisions | near-linear in s up to logs | N times near-linear in s, update near quadratic in s |
| MMW Thm. 4.1 | Search including oracle circuits | function oracle, one block answer per merge | order s log s | linear in N in that oracle model |
| Relaxed merge, direct deduction | ordinary threshold search | second level, O(L) decisions per block | polynomial | N times polynomial |
| This draft | all inputs, ordinary circuits | fixed second level, O(n L²) decisions | polynomial in n+s | N times polynomial, polynomial update |

[CHMY, ECCC revision](https://eccc.weizmann.ac.il/report/2020/103/revision/1/download/) Lemma 16 restates the MMW decision-oracle costs. Lemma 9 motivates separate local simulation. Do not compare a function-valued oracle with a one-bit query as equal units. The phrase sparse calls describes frequency only. The oracle language itself need not be sparse.

Sipser-style isolation and approximate counting are established ideas. The separate [CSLib Frontier formalization](https://www.cslib.io/cslib-frontier/CslibFrontier/Probability/ApproximateCounting.html) covers a randomized estimator. The candidate contribution here is the combined deterministic streaming, synthesis and exact-rejection bound, including a formal finite binary construction. No priority is asserted. Before submission, compare with more recent deterministic equivalence-learning algorithms and related manuscripts from the same project. Do not submit overlapping work as independent contributions.
