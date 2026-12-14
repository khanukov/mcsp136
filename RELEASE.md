# Release notes and deposit information · 0.6.0

## Preprint

**Proper learning with first counterexamples and one-pass circuit search**

Dmitry Khanukov · 14 December 2026 · English · Version 0.6.0 · CC BY 4.0

**Abstract**

A lexicographically first equivalence teacher either confirms a proposed Boolean function or returns its first disagreement with an unknown table. For classes with L-bit descriptions, polynomial-time legality and evaluation, and n ≤ L input bits, we give a deterministic proper learner using at most 2L + 1 teacher calls and O(L²) one-bit answers from one fixed language in the second level of the polynomial hierarchy. The learner also rejects unrealizable targets. For Boolean circuits the bound holds for arbitrary n and gate budget s. We prove a simulation eliminating improper proposals at no additional teacher cost, and a matching Θ(L) worst-case teacher bound for circuits when r = ⌊log₂ s⌋ ≥ 16 and 2r ≤ n ≤ s. A one-pass streaming variant uses at most 10L² + 14L + 5 auxiliary replies. Its worst-case cost is quadratic in the same range. The latter lower bound concerns this particular algorithm. For n ≤ L the compact circuit predicate has O(L²) transmitted bits and O(L² log²(L + 2)) quantified bits per request. The Lean 4 artifact covers correctness, rejection, combinatorial bounds, encodings and compiled predicates. The conventional bit-time analysis is in the paper.

**Keywords** · exact learning, equivalence queries, first counterexamples, search-MCSP, streaming algorithms, polynomial hierarchy, Lean 4.

**Disclosure** · Dmitry Khanukov is the sole author and takes responsibility for the work. OpenAI GPT-6.3 Astra and Codex assisted with research, proof development, Lean formalization, testing and manuscript preparation. This preprint has not been peer reviewed.

## Software and rights

The software title appends “— Lean 4 formalization” to the paper title. [CITATION.cff](CITATION.cff) and the Zenodo software metadata describe that artifact. [CITATION.bib](CITATION.bib) separates the two citations. The original code is distributed under MIT, the paper and documentation under CC BY 4.0, and the two imported Uniform V1 modules under Apache 2.0. See [LICENSE](LICENSE) and [third-party attribution](third_party/p-np2/README.md).

For a preprint record use [paper.pdf](paper.pdf), the paper title and the abstract above. For a software record use a source archive of the exact verified revision, including licenses and the manifest. Relate the two records if both are deposited. Replace moving links with the immutable revision in external metadata. Check existing records before making a new version. This repository supplies no new DOI.

## Changes from 0.5.0

- The main theorem covers any efficiently testable and evaluable finite binary class with n ≤ L. Circuit search is a corollary, including the n > L case via a sparse grid.
- LF access and streaming access now have separate, explicit definitions. The projection theorem removes any information-theoretic advantage of improper LF proposals on realizable instances. A concrete circuit construction and prefix adversary give the matching teacher order.
- The streaming lower bound measures the decisions made by this implementation. A lower bound for every polynomial-work streaming client would require substantially more.
- A shorter powering parameter and binary Toeplitz hashes replace the modular construction on the main path. Compact requests transmit only the data. The expanded program route remains independently verified.
- The paper has five main pages and three appendices. The verification and limitations are documented in [AUDIT.md](AUDIT.md). [run.log](run.log) records the checks.

## Reproduce and package

On a clean Git checkout at the chosen commit, run `bash package.sh`. It runs the verification and type checks, archives the tracked files and writes the PDF, commit and checksum manifest into a temporary directory. No release or deposit is created by this script. The project requires Lean 4.19.0 and the pinned mathlib dependencies.
