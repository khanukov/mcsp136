# MCSP-135 and MCSP-136 · Publication files · 0.5.0

The combined result supersedes the panel query bound in [version 0.4.1](https://github.com/khanukov/mcsp136/tree/8218e9322c06a885b7e61f9ea330768c049b00e5). The same run can return the earlier [MCSP-135](https://github.com/khanukov/mcsp135/tree/cfea631fa8d1915dbd66a4690eb8c3dd9789b9af) format. The [proof map](AUDIT.md) distinguishes the new results from the older applications.

## Preprint

| Field | Value |
|---|---|
| Title | Deterministic one-pass circuit search with a quadratic number of second-level queries |
| Creator | Khanukov, Dmitry |
| Version | 0.5.0 |
| Resource type | Publication / Preprint |
| Language | English |
| Manuscript date | 14 December 2026 |
| License for the paper | Creative Commons Attribution 4.0 International (CC BY 4.0) |
| Keywords | Minimum Circuit Size Problem, circuit complexity, exact learning, streaming algorithms, polynomial hierarchy, Lean 4 |
| Repository | https://github.com/khanukov/mcsp136 |

### Description

A deterministic one-pass algorithm reads the truth table of a Boolean function and returns a circuit of at most s gates, or certifies that none exists. With L-bit circuit descriptions it uses at most 10L² + 14L + 5 one-bit replies from one fixed second-level oracle. This holds even for n larger than L. The algorithm selects a prefix-consistent circuit, certifies how long it can be used and extracts an observed bit with small support whenever progress is needed. A sparse address grid bounds both searches. The Lean 4 proof checks exact search on all inputs, compatibility with the MCSP-135 parser, the query bound, polynomial communication, the persistent register and a fixed bounded word verifier. The conventional tape simulation is discussed in the paper.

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
