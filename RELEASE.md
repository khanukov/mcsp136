# MCSP-136 · Publication files · 0.4.1

Dmitry Khanukov is the sole author. Version 0.4.1 adds the author byline, disclosure of AI assistance, licenses and citation files. The proof and the reference log are unchanged from [0.4.0](https://github.com/khanukov/mcsp136/tree/8cfbcdf478751851b9834b9e14499dd1cfdce04d).

## Preprint

| Field | Value |
|---|---|
| Title | One-pass circuit search with few second-level oracle calls |
| Creator | Khanukov, Dmitry |
| Version | 0.4.1 |
| Resource type | Publication / Preprint |
| Language | English |
| Manuscript date | 14 December 2026 |
| License for the paper | Creative Commons Attribution 4.0 International (CC BY 4.0) |
| Keywords | Minimum Circuit Size Problem, circuit complexity, exact learning, streaming algorithms, polynomial hierarchy, Lean 4 |
| Repository | https://github.com/khanukov/mcsp136 |

### Description

A deterministic one-pass protocol finds a circuit with at most s gates for an n-variable truth table or reports that none exists. For L-bit circuit descriptions it uses at most 2L successful mistake updates. A family of modular subset-sum hashes certifies simultaneous bounds on all dissent sets. A compiler turns each adaptive question into a program for a single binary oracle. The Lean 4 development verifies exact search, polynomial bounds on communication and persistent memory, and a fixed word verifier taking one transition per query bit after two blocks are quantified. It also checks a quantified reduction and the arithmetic of a conditional SAT consequence. Tape simulation and the uniform implementation costs of the streaming client are analyzed on paper. This companion to MCSP-135 gives a different proof of the same asymptotic decision bound.

### Author and AI disclosure

Dmitry Khanukov is the sole author. He used OpenAI GPT-6.3 Astra for proof development, Lean 4 formalization, test design and manuscript preparation. The author takes responsibility for the work. This preprint has not been peer reviewed.

## Software and rights

The [software citation](CITATION.cff) and [Zenodo metadata](.zenodo.json) identify the Lean formalization. The [BibTeX file](CITATION.bib) supplies separate citations for the paper and the software. No DOI is assumed.

* The paper, written proofs and documentation use [CC BY 4.0](LICENSES/CC-BY-4.0.txt).
* The original formalization, scripts, tests, build configuration and verification files use the [MIT License](LICENSES/MIT.txt).
* The two Uniform V1 files from khanukov/p-np2 keep [Apache-2.0](third_party/p-np2/LICENSE). See [attribution](third_party/p-np2/README.md) and the complete [license scope](LICENSE).

## Reproduction and deposit

Run bash package.sh in a clean checkout with the dependencies in [README.md](README.md). It builds the proof, audits the dependencies, replays the project in the Lean kernel, runs the tests, prints theorem signatures and exports the Git revision with a PDF and SHA-256 checksums. See [AUDIT.md](AUDIT.md) for the distinction between verified word-machine bounds and tape simulation arguments.

For a manual preprint record, upload paper.pdf and use the preprint metadata above. Link the exact source revision. If including the source archive in the same record, specify the different terms for the paper, original software and imported modules in the rights information.

For a GitHub-linked software release, the repository includes metadata for a software record with the original code under MIT. Preserve the license notices for the paper and imports. When both the paper and software have published records, cross-link them and cite their identifiers separately. Avoid duplicate deposits of the same software version.

[Zenodo upload guidance](https://help.zenodo.org/docs/deposit/create-new-upload/) · [Licenses](https://help.zenodo.org/docs/deposit/describe-records/licenses/) · [Software metadata](https://help.zenodo.org/docs/vcs/describe-software/zenodo-json/)
