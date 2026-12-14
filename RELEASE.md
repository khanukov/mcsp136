# MCSP-136 · Release candidate 0.4.0

The candidate includes a nine-page English preprint, source TeX and Markdown, Lean 4 proofs, reproducibility tools and the verification log. It adds a direct polynomial-length query compiler, a fixed word machine, length checking for the stream, a quantified reduction from the Uniform V1 model and a discrete simulation bound. The public repository is a research draft. There is no DOI assigned here.

## Proposed deposit metadata

| Field | Suggested entry |
|---|---|
| Title | One-pass circuit search with few second-level oracle calls |
| Version | 0.4.0 |
| Resource type | Publication / Preprint |
| Language | English |
| Manuscript date | 14 December 2026 |
| Keywords | Minimum Circuit Size Problem, exact learning, streaming algorithms, approximate counting, polynomial hierarchy, Lean 4 |
| Related project | https://github.com/khanukov/mcsp136 |
| Creator and rights | Pending human confirmation. Dmitry Khanukov is identified as research coordinator. |

### Description

A deterministic one-pass protocol finds a circuit with at most s gates for an n-variable truth table or reports that none exists. It uses at most 2L successful mistake updates for L-bit circuit descriptions. A family of modular subset-sum hashes simultaneously certifies all dissent bounds. Each adaptive question compiles to a program for the same binary oracle. Lean 4 proves exactness, a polynomial bound on total communication and persistent payload, and a uniform word verifier taking one transition per query bit after two blocks are quantified. It also checks a quantified reduction and the arithmetic of a conditional SAT consequence. Tape simulation and the uniform implementation costs of the streaming client are analyzed on paper. This companion to MCSP-135 gives a different proof of the same asymptotic decision bound. It establishes no complexity-class separation.

## Review and deposit

1. Verify the creator list, order, affiliations if any, optional ORCIDs, contribution statement and AI disclosure. The coordinator credit in the PDF is provisional. Confirm rights for the text and code. This draft grants no new license for original material. Keep the [Apache-2.0 notice and license](third_party/p-np2/README.md) for the Uniform V1 imports.
2. Check the [audit](AUDIT.md) and Section 7 before any novelty claim. Theorems 1 and 1A have unconditional Lean proofs in their stated models. Avoid describing the entire paper as machine-verified. Consider a joint journal treatment with MCSP-135.
3. If the approved byline, license, version or text changes, regenerate the PDF and commit the matching sources. Run bash package.sh from the clean reviewed revision. It runs the proof and tests, prints the theorem signatures, exports the exact Git tree and generates SHA-256 digests. Record the revision and its passing CI run.
4. For a single preprint record use paper.pdf and mcsp136-source.zip. The review material is separate. Enter the approved metadata, link the specific Git revision, preview the record and verify file hashes before publication. Avoid a second deposit of the same version via an automatic integration.
5. Once the record is public and verified, add the actual version DOI to the recommended citation and link the record from GitHub.

[Zenodo upload guide](https://help.zenodo.org/docs/deposit/create-new-upload/) · [Zenodo license guidance](https://help.zenodo.org/docs/deposit/describe-records/licenses/)
