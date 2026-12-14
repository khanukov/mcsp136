# One-pass circuit search with few second-level oracle calls

[Paper](paper.pdf) · [Proof map](AUDIT.md) · [Main theorems](Proof136.lean) · [Verification log](run.log) · [Release notes](RELEASE.md)

**MCSP-136, preprint draft 0.2.0.** Given a table of 2ⁿ Boolean values in order, return any circuit with at most s gates computing the entire table, or NONE. The algorithm keeps a voting panel and a record of mistakes. An explicit two-block test certifies the panel at every address simultaneously.

## What Lean proves

For all n, s and tables, **Sparse.binaryMCSP** proves exact threshold search with a concrete binary decision interface. With L bits per code and K = 256(n+1)+1, the number of one-bit replies is at most

    (2L + 1)(1 + L + KL) + 1 + L.

**Sparse.localResources** proves a persistent payload bound of 1 + 2L(n+2+KL) + KL bits excluding the external cursor and proof counter, with at most 1+L+KL replies at initialization or any individual update and at most 1+L at finalization. The log holds at most 2L successful mistake records. Both results include unrealizable inputs. See Theorem 1 and sections 2–5 of the manuscript.

**Scope.** No precondition on a predictor, test, sample, oracle accuracy or complexity separation occurs in either result. The oracle denotes truth of the explicit binary predicate. Evaluating that definition by enumeration would be prohibitively expensive. Theorem 2 concerns the efficient implementation with a fixed complete language. Its compiler and Turing machine costs, the learning corollary and the conditional SAT implication have paper proofs only. No unconditional lower bound is claimed.

## Reproduce

Install elan, Bash and Python 3.10 or newer. The toolchain is Lean 4.19.0. Lake pins mathlib and its dependencies. From the repository root run

    lake exe cache get Mathlib/Data/Fintype/BigOperators.lean Mathlib/Algebra/BigOperators/Ring/Finset.lean Mathlib/Algebra/Order/BigOperators/Group/Finset.lean Mathlib/Data/ZMod/Basic.lean Mathlib/Tactic/Linarith.lean Mathlib/Tactic/Ring.lean Mathlib/Tactic/Positivity.lean Mathlib/Tactic/NormNum.lean
    bash verify.sh

The first command fetches compiled dependencies. The second builds the proof, audits all named theorems against the axiom allowlist, replays the project modules in the Lean kernel and executes three Python regression suites. Compare output after Lake messages with run.log. CI runs on pushes and pull requests.

To inspect the central statements, run

    lake env lean Inspect.lean

To regenerate the manuscript, use Pandoc 3.1.11.1 and TeX Live with Latin Modern.

    pandoc -s paper.md -o paper.tex
    pdflatex -halt-on-error paper.tex
    pdflatex -halt-on-error paper.tex

The research was coordinated by Dmitry Khanukov. AI assistance covered proof development, Lean implementation, testing and writing. This draft awaits human review and authorship approval.
