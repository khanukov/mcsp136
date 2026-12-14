# Proof and prior-art audit • 14 December 2026

## Assessment

The strongest defensible claim is the combined resource bound and its use in amortizing expensive simulations. A secondary statement is deterministic equivalence learning with a second-level oracle. No exact match was found in a targeted search covering MCSP streaming, oracle magnification, halving, circuit learning and approximate counting. This does not establish priority. A particularly important rival is an implicit consequence of a known deterministic approximate-majority synthesis lemma. Seek a specialist review of follow-ups to Bshouty et al. before claiming a first result. The manuscript is suitable for circulation as a technical draft. A standalone conference case is weaker if the same phase argument is also submitted separately.

| Construction | Task and assumptions | Oracle and count | Length / space | Work |
|---|---|---|---|---|
| [Bshouty et al.](https://doi.org/10.1006/jcss.1996.0032) | Realizable equivalence learning of circuits | deterministic third level or randomized NP assistance, polynomial resources in the corresponding regimes | polynomial | deterministic polynomial or expected polynomial |
| [MMW](https://people.csail.mit.edu/rrw/MCSP-MKTP-stoc19.pdf), Alg. 1, Thm. 1.2 | One-pass search, s at least n | third-level implementation, order N/(s log s) scheduled block merges for large N, each may use multiple decisions | near-linear in s up to logs | N times near-linear in s, update near quadratic in s |
| MMW Thm. 4.1 | Search including oracle circuits | function oracle, one block answer per merge | order s log s | linear in N in that oracle model |
| Relaxed merge, direct deduction | ordinary threshold search | second level, O(L) decisions per block | polynomial | N times polynomial |
| This draft | all inputs, ordinary circuits | fixed second level, O(n L²) decisions | polynomial in n+s | N times polynomial, polynomial update |

[CHMY, ECCC revision](https://eccc.weizmann.ac.il/report/2020/103/revision/1/download/) Lemma 16 restates the MMW decision-oracle costs. Lemma 9 motivates separate local simulation. Do not compare a function-valued oracle with a one-bit query as equal units. The phrase sparse calls describes frequency only. The oracle language itself need not be sparse.

## Changes and failure cases

* The original 2U/3 threshold works. The replacement 3U/5 uses the inclusive small case exactly. It yields 25a < 16m and two-step halving without increasing K. This constant improvement alone is unlikely to justify publication.
* The endpoint 2^L+1 is rejected explicitly. With m=16 and L=4 the gap inequalities alone allow acceptance at 17. Choosing the rejected endpoint as the estimate fails already at m=1, U=1.
* For nonmonotone answers take m=32, accept up to 32 and at 34, reject 33 and all thresholds above 34. Bisection still works.
* Distinct challenge indices across repetitions would invalidate the stated union bound. Each shift may use its own index, fixed across repetitions within that shift.
* The three-code negative example in section 4 refutes acceptance on nonempty live sets for general classes. It does not assert those three codes are the complete MCSP class.
* No lower bound is proved. The unrestricted space simulation is separate from the compact oracle algorithm. Optional diagonalization and teaching-set suggestions are outside the central theorem.

## Correspondence with Core136.lean

| Paper | Lean names in MCSP namespace | Scope |
|---|---|---|
| Section 2 | powerGap | exact constant only. Hash distribution, moment bounds, amplification, shifts and uniform test remain paper proofs |
| Section 3 | bracket, estimate | recursive bisection, explicit upper rejection and gap hypotheses |
| Section 3 | margins, listExists, certified | integer separation, passing-list existence conditional on sampling and family test, balance conditional on certificates |
| Section 3 | mergeBlocks, recover | logical block transformation and executable bit recovery assuming exact extension answers. No complexity encoding |
| Section 4 | fresh, nextBit, clockEq, pastRun, replay, exactSearch | natural address clock, functional predictions, error log and equivalence for each code on Fin (2^n) |
| Section 4 | survives, keepsPrefix, emptyReject | consistency preservation, including finite prefixes and empty early rejection |
| Section 4 | budget, extendPath, traceBound, logBound, callsBound | shrink path, bound on live run under Balanced and arithmetic count formula. No machine cost semantics |
| Sections 1, 4–5 | none for machine implementations | parsing, implicit version space, synthesis complexity, compilation, SAT composition and tape simulation are mathematical arguments |

There is no end-to-end Lean theorem for the PH algorithm. In particular the test hypotheses must be discharged before such a claim. The executable transducer takes a picker on all lists, even empty ones. The algorithm stops at first emptiness. Prefix correctness justifies that stop.

## Regression evidence

historical.py reproduces the supplied small hash, shift, power and original margin checks. tests.py explores 526336 reachable bisection leaves across sizes 1 through 4096, checks revised margins, then uses exact full-population majority for all classes of one through five distinct four-bit concepts and every four-bit input. Of 110144 cases, 31056 succeed, 64028 empty early and 15060 need final rejection. These exponential computations test logic, not asymptotic efficiency. The Lean report lists only standard foundational axioms.
