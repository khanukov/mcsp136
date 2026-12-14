# MCSP-136 • One-pass circuit search with few second-level oracle calls

Research draft 0.1.0. Read [the paper](paper.pdf), [source](paper.md) and [proof audit](AUDIT.md).
The proposed reduction makes O(n L²) deterministic decision queries on a table of length 2^n and descriptions of length L. No unconditional separation is claimed.

## Reproduction

With Lean 4.19.0 (via elan), Bash and Python 3.10 or later, run

    bash verify.sh

Lake builds Core136.lean using only the pinned standard library. The script generates an axiom report for every theorem and runs two independent sets of finite checks. Compare run.log. A clean build needs no external Lean packages. Use pdflatex twice on paper.tex with a full TeX Live installation to typeset the manuscript. The TeX source was generated with Pandoc 3.1.11.1 using pandoc -s paper.md -o paper.tex.

The Lean development uses an explicit live list for semantics. The efficient algorithm represents the same list implicitly by mistakes. See AUDIT.md before citing any verification claim. No production SAT solver or PH oracle is bundled.

## Release status

Dmitry Khanukov coordinated the original research. AI assisted the reconstruction, tests and drafting. Authorship, license, and final release require human review. No DOI has been assigned by this project. See RELEASE.md.
