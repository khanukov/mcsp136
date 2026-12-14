# Release checklist

1. Review the authorship, contribution statement, related work and reuse license. Fill in creators and rights in the deposit form after approval. Do not describe the entire theorem as machine checked.
2. Rebuild from a clean checkout with bash verify.sh and inspect every axiom. Ensure the PDF and source correspond. Archive the exact reviewed commit.
3. For GitHub with Zenodo integration, enable the specific repository before publishing a release. Alternatively deposit the source ZIP and PDF manually as a single record. Choose one path to avoid duplicate records.
4. Use the manuscript title and reviewed version. Suggested description follows.

A deterministic one-pass search reduction for succinct Boolean description classes, specialized to threshold MCSP. Includes a mathematical proof, conditional SAT consequence, partial Lean 4 formalization and finite regression tests. No unconditional lower bound is claimed.

Keywords: minimum circuit size problem, exact learning, streaming algorithms, polynomial hierarchy, approximate counting, Lean 4.

5. Check the published record and add its version DOI to the recommended citation only after verification.
