# One-pass circuit search with few second-level oracle calls

[Paper](paper.pdf) · [Proof map](AUDIT.md) · [Main theorems](Proof136.lean) · [Verification log](run.log) · [Release notes](RELEASE.md)

**MCSP-136 · Version 0.4.0.** Read the truth table of a Boolean function once. Return a circuit with at most s gates that computes the whole table, or report that none exists. A majority panel predicts the next bit. Each mistake that leaves any candidates shrinks their population by a factor below 16/25. A final check against the compressed table also handles negative instances.

## Main results

[**Sparse.shortOracleMCSP**](Proof136.lean) proves exact search for every n, s and table with one fixed binary oracle. Write L = (3s+2)(⌊log₂(n+s+2)⌋+1) and K = 256(n+1)+1. At most 2L successful mistakes occur. The number of one-bit replies is bounded by

    Q = (2L + 1)(1 + L + KL) + 1 + L.

Each question uses at most A bits, where A is [Stack.maxBits](Proof136/ShortOracle.lean). Total request length along the adaptive execution is at most QA. The persistent payload fits in S = 1 + 2L(n+2+KL) + KL bits, excluding the cursor and observational cost counter. **One exponent e works for all inputs** in Q + A + QA + S ≤ (n+s+2)ᵉ. The search theorem needs no polynomial verifier hypothesis.

| Verified in Lean | What is checked |
|---|---|
| [streamExact, lengthError, stackLocal](Proof136.lean) | Left-to-right input, wrong-length detection, payload recovery and local reply budgets. Initialization or one update uses at most 1+L+KL replies. Finalization uses at most 1+L. |
| [programSpec](Proof136/MatrixProgram.lean) and [compiledRun](Proof136/ShortOracle.lean) | All four question types compile to postorder programs with the correct truth value on every assignment. The actual path and accounting are preserved. |
| [quantifiedMachine](Proof136/StackBounds.lean) | On a u-bit query, guess u bits and challenge with u bits. The matrix reads exactly u bits in u word-machine transitions, with explicit bounds on all counters, stack depth and word widths, including malformed syntax. |
| [uniformToStack](Proof136/FormulaProgram.lean) | A uniform polynomial-time matrix in the imported machine model reduces to the same oracle. Lean checks logical equivalence and an explicit bound on encoded length. |
| [equivalenceLearning](Proof136/Learning.lean) | An improper learner gets at most 2L+1 equivalence replies on realizable targets. Counterexamples can arrive in any order. |
| [twoClockBound](Proof136.lean) | Given two cost functions with the stated discrete logarithmic bounds, their composition along the real queries satisfies the Section 6 bound. |

**Scope.** Theorems 1 and 1A of the [preprint](paper.pdf) are unconditional in the stated models. Theorem 2 uses paper arguments for the cost of generating programs, the streaming client's temporary space and time, and tape simulation of the verifier and reductions. Section 6 does not supply a SAT algorithm or a time lower bound. No separation of complexity classes follows unconditionally. The finite definition of oracle truth enumerates quantified assignments and is intended as a specification.

The [machine and clock](third_party/p-np2/README.md) come from khanukov/p-np2 under Apache-2.0. They support the tableau and reduction proofs. The exponential control of Proposition 5 and the optional hypothesis in uniformOracleMCSP are unnecessary for Theorem 1A.

**Related work in this project.** [MCSP-135](https://github.com/khanukov/mcsp135/tree/cfea631fa8d1915dbd66a4690eb8c3dd9789b9af) achieves the same asymptotic decision bound by minimizing the range of a binary hash. This companion develops the modular test, the precise update bound and the verified query compiler. [MCSP-138](https://github.com/khanukov/mcsp138/tree/7b6f5514df04e518fbc7a5056f1b5394cb3c1c60) studies the additional requirement of a proper predictor.

## Reproduce

Install elan, Bash and Python 3.10 or newer. The toolchain is Lean 4.19.0. Lake pins mathlib and its dependencies. From the repository root run

    lake exe cache get Mathlib/Data/Fin/Basic.lean Mathlib/Logic/Equiv/Fin/Basic.lean Mathlib/Data/Fintype/BigOperators.lean Mathlib/Algebra/BigOperators/Ring/Finset.lean Mathlib/Algebra/Order/BigOperators/Group/Finset.lean Mathlib/Data/ZMod/Basic.lean Mathlib/Tactic/Linarith.lean Mathlib/Tactic/Ring.lean Mathlib/Tactic/Positivity.lean Mathlib/Tactic/NormNum.lean
    bash verify.sh

The first command fetches compiled dependencies. The second builds the proof, audits all named theorems against the axiom allowlist, replays the project modules in the Lean kernel and runs Lean smoke tests and three Python regression suites. The reference run in run.log covers 331 named theorems and 1,305 theorem declarations including generated helpers across 37 modules. Compare output after Lake messages with run.log. CI runs on pushes and pull requests.

To inspect the central statements, run

    lake env lean Inspect.lean

To regenerate the manuscript, use Pandoc 3.1.11.1 and TeX Live with Latin Modern.

    pandoc -s paper.md -o paper.tex
    pdflatex -halt-on-error paper.tex
    pdflatex -halt-on-error paper.tex

The research was coordinated by Dmitry Khanukov. AI assistance covered proof development, Lean implementation, testing and writing. The draft awaits author approval for deposit. See [release metadata](RELEASE.md).
