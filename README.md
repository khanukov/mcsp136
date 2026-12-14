# Deterministic one-pass circuit search with a quadratic number of second-level queries

**Dmitry Khanukov** · MCSP-135 and MCSP-136 · Preprint 0.5.0 · 14 December 2026

[Paper](paper.pdf) · [Proof map](AUDIT.md) · [Main theorems](Proof136.lean) · [Verification log](run.log) · [Citation and deposit](RELEASE.md) · [CI](https://github.com/khanukov/mcsp136/actions)

Given an n-variable truth table in address order, find a circuit with at most s gates computing the entire table, or correctly report that none exists. **One deterministic pass uses at most 10L² + 14L + 5 one-bit answers from one fixed second-level language.** The result holds for every n, s and table, including zero gates, unrealizable inputs and addresses longer than a circuit code.

## The joint result

[Sparse.quadraticMCSP](Proof136.lean) proves correctness, query bounds, compilation into one binary language, an exact channel trace and a common polynomial bound on communication and stored state. [Sparse.jointMCSP135](Proof136.lean) proves agreement on existence in the two formats. It also gives a direct output adapter to the MCSP-135 parser with no additional calls.

| Circuit code | Length | Worst-case reply bound |
|---|---|---|
| MCSP-136, uniform little-endian fields | L = (3s+2)(⌊log₂(n+s+2)⌋+1) | ≤ 10L²+14L+5 ≤ 14L² |
| MCSP-135, big-endian fields with two-bit tags | L₅ = 2w₅+s(2+2w₅), w₅ = ⌊log₂(n+s+1)⌋+1 | ≤ 56L₅² for the same run |

The exact limit is **Q = (L+D+2) + (2L+1)(L+2D+3)**. With n ≤ L the two binary searches use depth parameter D = n. Otherwise the [sparse grid](Proof136/Grid.lean) has D ≤ 2L. Initialization uses at most L+D+2 replies and each input update at most L+2D+3. The output requires no calls. A persistent [register](Proof136/Register.lean) of 2L(n+2)+2L+n+3 bits suffices between input bits, apart from the cursor and the observational count.

For n = s = 32, L = 686. The previous panel bound gives 7,958,871,160 replies. The new formula gives 1,034,589. These upper bounds are checked in [Smoke.lean](Smoke.lean). They measure the number of answers only. The encoded questions can be large.

## Why the factor n disappears

A single legal circuit remembers the observed prefix. A certificate limits how many remaining codes disagree with it at each eligible address before a boundary. When it errs or reaches that boundary, ask for an observed bit whose supporters can be certified small. At an early error one can reuse the certificate at the mistaken address. At the boundary, absence of such a bit would make every true solution pass the next certificate, contrary to the preceding search. Each success replaces U, an upper bound on the size of the logged version space, by ⌊8U/15⌋.

The key query design keeps the universal prefix check on the candidate separate from the local membership test on the counted codes. Both questions have an existential block and a universal block. On long addresses, [the first disagreement lemma](Proof136/SparseInputs.lean) allows both searches to use a grid of depth O(L).

## Verification scope

The joint theorems have **no complexity, learner, counting, supplied-oracle or realizability hypotheses**. The fixed language quantifies two words of query length. Its deterministic [matrix](Proof136/StackBounds.lean) consumes one bit per transition with bounded stack and cell widths on all strings. A length-m request incurs exactly 2m+3 channel transitions including writing, receiving the answer and clearing. [OnePass](Proof136/OnePass.lean) executes a left fold on raw bits, rejects malformed lengths and proves that each live circuit agrees with the full consumed prefix.

Lean checks the query result in this bounded word model. The ordinary tape implementation of word operations and the cost of generating the programs are explained in the [paper](paper.md) on mathematical grounds. The oracle is a mathematical decision language. Enumerating both quantified blocks is prohibitively expensive. No SAT solver, lower bound or complexity-class separation is assumed or obtained.

## Reproduce

With elan, Bash and Python 3.10 or newer, use the pinned Lean 4.19.0 installation. To fetch compiled dependencies, run

    lake exe cache get Mathlib.Data.Fin.Basic Mathlib.Logic.Equiv.Fin.Basic Mathlib.Data.Fintype.BigOperators Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Data.ZMod.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.Positivity Mathlib.Tactic.NormNum

Then run

    bash verify.sh
    lake env lean Inspect.lean

The [reference log](run.log) records 457 named theorems, 1,721 replayed theorem declarations including generated helpers and 49 modules. The kernel replay starts from the listed standard and mathlib imports. Only propext, Classical.choice and Quot.sound are allowed. Four Python suites complement the formal proof. [horizon_tests.py](horizon_tests.py) checks 1,795 address searches and 1,144 small streams under two extremal versions of the gap test.

To regenerate the manuscript with Pandoc 3.1.11.1 and TeX Live with Latin Modern, run

    pandoc -s paper.md -o paper.tex
    pdflatex -halt-on-error paper.tex
    pdflatex -halt-on-error paper.tex

## Lineage, citation and rights

[MCSP-135](https://github.com/khanukov/mcsp135/tree/cfea631fa8d1915dbd66a4690eb8c3dd9789b9af) supplies the original parser, field codec and channel design. [MCSP-136 v0.4.1](https://github.com/khanukov/mcsp136/tree/8218e9322c06a885b7e61f9ea330768c049b00e5) supplies the modular test and verifier. Both earlier panel algorithms had O(nL²) reply bounds for 1 ≤ n ≤ s. [MCSP-138](https://github.com/khanukov/mcsp138/tree/976f1e97407d9860159b93a4d2be745fcdbe5b9e) obtained a quadratic bound with a deterministic third-level oracle or in expectation with a randomized second-level procedure. The present deterministic second-level result combines the advantages of those bounds.

Use the [BibTeX entries](CITATION.bib) to cite the paper or the software. [CITATION.cff](CITATION.cff) describes the Lean formalization. [Release notes](RELEASE.md) include the verification scope and deposit information.

The manuscript, written proofs and documentation are licensed under [CC BY 4.0](LICENSES/CC-BY-4.0.txt). The original Lean code, scripts, tests, build configuration and verification files use the [MIT License](LICENSES/MIT.txt). The two [Uniform V1 imports](third_party/p-np2/README.md) retain [Apache-2.0](third_party/p-np2/LICENSE). See the [license scope](LICENSE).

## Author and AI disclosure

Dmitry Khanukov is the sole author. He used OpenAI GPT-6.3 Astra for proof development, Lean 4 formalization, test design and manuscript preparation. The author takes responsibility for the work. This preprint has not been peer reviewed.
