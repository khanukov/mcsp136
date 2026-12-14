# One-pass circuit search with few second-level oracle calls

[Paper](paper.pdf) · [Proof map](AUDIT.md) · [Main theorems](Proof136.lean) · [Verification log](run.log) · [Release notes](RELEASE.md)

**MCSP-136, preprint draft 0.3.0.** Given a table of 2ⁿ Boolean values in order, return any circuit with at most s gates computing the entire table, or NONE. The algorithm keeps a voting panel and a record of mistakes. An explicit two-block test certifies the panel at every address simultaneously.

## What Lean proves

For all n, s and tables, **Sparse.binaryMCSP** proves exact threshold search with a concrete binary decision interface. With L bits per code and K = 256(n+1)+1, the number of one-bit replies is at most

    (2L + 1)(1 + L + KL) + 1 + L.

**Sparse.localResources** proves a persistent payload bound of 1 + 2L(n+2+KL) + KL bits excluding the external cursor and proof counter, with at most 1+L+KL replies at initialization or any individual update and at most 1+L at finalization. The log holds at most 2L successful mistake records. Both results include unrealizable inputs. See Theorem 1 and sections 2–5 of the manuscript.

**Sparse.fixedOracleMCSP** replaces the packet predicate by one total language on bit strings, without changing the result or reply bound. Each query asks whether there is a guess for which no challenge and no computation trace can satisfy a bad-run CNF. Lean proves both directions, the width-five clause construction, the exact counts and a bit-length bound. [Proposition 5](paper.pdf) explains why this unconditional instantiation is expensive. The machine in [FiniteControl](Proof136/FiniteControl.lean) has 2 + (m+1)2ᵐ states for m input bits.

**Sparse.equivalenceLearning** proves the realizable learning corollary with at most 2L+1 equivalence questions, allowing arbitrary truthful counterexamples. The learner gets only their addresses.

**Scope.** Theorem 2 still has a paper proof. [The uniform theorem](Proof136.lean) explicitly requires one polynomial-clock machine for the packet verifier over all n,s. The Lean proofs do not establish that premise, the cost of generating queries, the tape implementation or the asymptotic SAT implication. [The proof map](AUDIT.md) distinguishes the conditional and unconditional results. No lower bound or complexity separation is claimed.

The [machine and clock](third_party/p-np2/README.md) come from khanukov/p-np2 under Apache-2.0. The direct CNF translation uses these semantics without requiring the upstream project to build.

## Reproduce

Install elan, Bash and Python 3.10 or newer. The toolchain is Lean 4.19.0. Lake pins mathlib and its dependencies. From the repository root run

    lake exe cache get Mathlib/Data/Fin/Basic.lean Mathlib/Logic/Equiv/Fin/Basic.lean Mathlib/Data/Fintype/BigOperators.lean Mathlib/Algebra/BigOperators/Ring/Finset.lean Mathlib/Algebra/Order/BigOperators/Group/Finset.lean Mathlib/Data/ZMod/Basic.lean Mathlib/Tactic/Linarith.lean Mathlib/Tactic/Ring.lean Mathlib/Tactic/Positivity.lean Mathlib/Tactic/NormNum.lean
    bash verify.sh

The first command fetches compiled dependencies. The second builds the proof, audits all named theorems against the axiom allowlist, replays the project modules in the Lean kernel and runs Lean smoke tests and three Python regression suites. Compare output after Lake messages with run.log. CI runs on pushes and pull requests.

To inspect the central statements, run

    lake env lean Inspect.lean

To regenerate the manuscript, use Pandoc 3.1.11.1 and TeX Live with Latin Modern.

    pandoc -s paper.md -o paper.tex
    pdflatex -halt-on-error paper.tex
    pdflatex -halt-on-error paper.tex

The research was coordinated by Dmitry Khanukov. AI assistance covered proof development, Lean implementation, testing and writing. This draft awaits human review and authorship approval.
