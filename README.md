# Proper learning with first counterexamples and one-pass circuit search

**Dmitry Khanukov** · Preprint and Lean 4 formalization · **0.6.0** · 14 December 2026

[Paper (PDF)](paper.pdf) · [Readable proof](paper.md) · [Proof map](AUDIT.md) · [Verification log](run.log) · [Reproduction](#reproduce) · [Citation](CITATION.cff) · [Release notes](RELEASE.md) · [Actions](https://github.com/khanukov/mcsp136/actions)

A learner proposes a Boolean function. The teacher replies with equality or the **first address of disagreement**. This single address determines the entire prefix through the error. The learner can also run on a truth table arriving one bit at a time. In both settings it outputs a legal description of the target or correctly reports nonexistence. A separate, fixed decision oracle sees only the questions the learner sends it.

## Results

Let L be the number of code bits and n the number of address bits. Multiple codes for the same function are allowed. The learner is deterministic. Every proposal is in the given class.

| Setting | Guarantee |
|---|---|
| Any fixed representation with polynomial-time legality and evaluation, n ≤ L | At most 2L + 1 lexicographically first (LF) queries and 6L² + 11L + 5 one-bit auxiliary replies. The one-pass version needs only the latter. |
| AND, OR and NOT circuits of at most s gates, all n and s | At most 10L² + 14L + 5 auxiliary replies in either model, with L = (3s + 2)(⌊log₂(n + s + 2)⌋ + 1). The LF bound stays 2L + 1. |
| Any finite binary class with LF access | Any deterministic decision tree can use only legal proposals with identical teacher cost and output on realizable targets. On other targets it can reject earlier. This comparison allows unlimited computation. |
| Circuits with r = ⌊log₂ s⌋ ≥ 16 and 2r ≤ n ≤ s | Every exact deterministic learner with LF as its only target access needs at least L/256 teacher calls in the worst case, even with arbitrary proposals. The minimax order is Θ(L). |
| This streaming algorithm, same range | Some realizable input costs at least L²/256 one-bit auxiliary replies. This lower bound uses the full code extraction after each trigger. |

The upper bounds hold on every truth table, including negative instances. Each model uses a fixed auxiliary language in the second level of the polynomial hierarchy for the given representation. A teacher reply and an auxiliary bit are different resources. The lower bound on teacher calls does not apply to a learner that sees the entire stream. The lower bound for the stream leaves open how few auxiliary replies another algorithm might use.

## The idea

One hypothesis represents all observed bits. A simultaneous Toeplitz isolation certificate controls the numbers of disagreeing codes up to a chosen address. Early errors expose a label with few supporters. At the boundary, if every observed label had too many supporters, a solution would extend the certificate past a cutoff already known to fail. This can force an update even after a correct prediction. The example on page 3 has just three distinct tables.

A log of at most 2L labels in a live state keeps membership in the counted population easy to test. Restricting **all** competitors to the full observed prefix would introduce a nested prefix test. For n > L a sparse grid covers every possible first disagreement of two circuits.

## Cost of the decision oracle

Each compact question contains exactly **(2L + 1)(n + 2) + 4L + 3n + s + 8** bits. When n ≤ L this is at most 7L². The two quantified blocks together contain at most 53,600((L + 1)(⌊log₂(n + L)⌋ + 1))² bits in that range. They are internal to the predicate.

For n = s = 32, L = 686, the bound is 1,034,589 auxiliary answers. Both versions below use the same bound. The old column counts the logical blocks before program serialization and padding.

| Bits per predicate | [0.5.0](https://github.com/khanukov/mcsp136/tree/91e26a87a3d558c9cfb3a8d94287dfb2a3296493) | 0.6.0 compact |
|---|---:|---:|
| Existential | 4,003,785,044,123,322,107,388 | 102,511,203,424 |
| Universal | 251,898,576,344,398 | 51,255,602,038 |

At these parameters the compact request is 49,562 bits and the persistent bank is 48,055 bits, excluding the cursor and accounting counter. These are bit counts. Practical performance of an oracle solver is outside this result.

## Check the claims

- [Ordered](Proof136/Ordered.lean) proves the general LF bound. [Projection](Proof136/Projection.lean) removes improper proposals. [TeacherLower](Proof136/TeacherLower.lean) and [Shatter](Proof136/Shatter.lean) prove the adversary and the circuit prefix construction.
- [StreamLower](Proof136/StreamLower.lean) proves the protocol-specific quadratic lower bound. [CompactStream](Proof136/CompactStream.lean) gives raw input and communication guarantees.
- [Proof136.lean](Proof136.lean) contains `Sparse.optimalLF` and `Sparse.compactMCSP`. The latter checks both circuit encodings. [Inspect.lean](Inspect.lean) lists the exact types to inspect.

Lean checks the finite decision protocols, correctness and rejection, the compressed data and the compiled stack verifier. The general finite theorem is parametric in legality and evaluation. The polynomial-time assumption on these operations enters the paper's uniform complexity interpretation. The ordinary tape-machine implementation of the client and construction of the verifier are argued in Appendix B. The proofs require no conjecture about complexity classes. See [AUDIT.md](AUDIT.md) for the precise boundary and earlier optional applications.

## Reproduce

Use Lean 4.19.0, Lake, Git and Python 3. The manifest pins mathlib and its dependencies. Fetching the binary cache is optional.

```sh
lake exe cache get
bash verify.sh
lake env lean Inspect.lean
```

The recorded clean build audits **555 named theorems** and replays **2,032 theorem declarations across 63 project modules**, including generated theorems. Allowed dependencies are `propext`, `Classical.choice` and `Quot.sound`. The verification script also checks the manifest of replayed modules, Lean examples and finite regression suites. [run.log](run.log) starts after Lake's progress output.

The paper is maintained in [Markdown](paper.md) with generated [TeX](paper.tex). With Pandoc and a standard TeX Live installation, run `pandoc -s paper.md -o paper.tex` followed by two runs of `pdflatex paper.tex`.

## Authorship and licenses

Dmitry Khanukov is the sole author and takes responsibility for the work. OpenAI GPT-6.3 Astra and Codex assisted with proof development, formalization, testing and writing. This preprint has not been peer reviewed. The [license notice](LICENSE) covers the paper and documentation under CC BY 4.0, original code under MIT and two upstream modules under Apache 2.0. [CITATION.bib](CITATION.bib) has separate entries for the preprint and software.
