---
title: "Proper learning with first counterexamples and one-pass circuit search"
author: "Dmitry Khanukov"
subject: "Exact learning and streaming search-MCSP, research preprint 0.6.0, CC BY 4.0"
keywords: [exact learning, first counterexamples, MCSP, streaming algorithms, Lean 4]
date: "14 December 2026 • Preprint 0.6.0 • [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)"
papersize: a4
geometry: margin=25mm
header-includes:
  - '\setlength{\emergencystretch}{2em}'
  - '\setlength{\parskip}{5pt plus 1pt}'
  - '\definecolor{linkblue}{HTML}{15506D}'
  - '\AtBeginDocument{\hypersetup{urlcolor=linkblue,linkcolor=linkblue}}'
  - '\clubpenalty=10000'
  - '\widowpenalty=10000'
fontsize: 12pt
colorlinks: true
---

**Abstract.** A teacher compares a proposed Boolean function with an unknown table and returns their first disagreement. For classes with $L$-bit descriptions and $n\le L$ input bits, we give a deterministic proper learner using at most $2L+1$ teacher calls and $O(L^2)$ one-bit replies from a fixed $\Sigma_2^p$ language. It can also reject unrealizable targets. For circuits the bound holds for all $n,s$, where $s$ counts gates. We show that arbitrary proposals can be replaced by legal ones at no extra teacher cost. For a range of circuit sizes the optimal teacher cost is $\Theta(L)$. A streaming version finds a circuit or rejects in one pass with the same quadratic auxiliary bound. A simultaneous isolation certificate controls how far one hypothesis can represent the current population. For $n\le L$ the circuit verifier uses $O(L^2\log^2(L+2))$ quantified bits per question. Lean 4 verifies both algorithms, the lower bounds, witness lengths and the compiled predicates. We give the ordinary bit-time analysis separately.

# 1. Two ways of observing a target

Fix the ordered domain $[0,2^n)$ and an $L$-bit code space. Legality and evaluation of a code at an address have uniform polynomial-time algorithms in $n+L$. Codes may repeat a function. In the **LF model**, a lexicographically first equivalence query proposes a hypothesis $c$. The teacher returns equality or the least $i$ where $c(i)\ne f(i)$. This determines every label through $i$. In the **stream model** the client reads all labels in order and may pause between reads. In both cases a separate decision oracle receives only client-generated strings. It has no independent access to $f$.

**Theorem 1.** For $n\le L$, either observation model permits exact deterministic search with at most $6L^2+11L+5$ auxiliary replies. The LF algorithm proposes only legal codes and asks at most $2L+1$ teacher questions, including a possible equality reply. Each algorithm outputs a legal code computing $f$ or reports that none exists. For a fixed representation the auxiliary language is in $\Sigma_2^p$. Client work is polynomial in $n+L$ in total for LF and per input bit for streaming, with oracle replies charged separately.

A median of the remaining truth tables already gives a simple information-theoretic LF strategy. One first disagreement eliminates an entire side of that median. Our task is to implement selection on succinct codes with two quantifier blocks. We never sort or enumerate those truth tables.

\newpage

# 2. Certifying all small fibers at once

Let $S_x$ be a set of $L$-bit words for each address $x$, with polynomial-time membership given the request data. We need one certificate for the whole family, even when the number of addresses is exponential.

**Lemma 2.** There is a total test $\mathrm{Slim}(S,M)$ with an existential and a universal block. For positive $M$, it accepts whenever $16|S_x|\le15M$ for all $x$. Acceptance implies $|S_x|<M$ for every $x$. Acceptance also survives restriction to the constant family repeating any one fiber.

**Proof.** Reject at $M=0$ and check universal emptiness at $M=1$. Otherwise put
$$
 k=\lfloor\log_2(n+L)\rfloor+1,\quad t=11(2k+10),\quad d=Lt,\quad r=n+d+1,
$$
$$
 a=\lfloor15M/16\rfloor,\qquad b=\min\{d+2,\lfloor\log_2(a^t)\rfloor+2\}.
$$
Here $\log_2 0$ in the integer convention is zero. Regard a tuple in $S_x^t$ as a $d$-bit vector. Use binary $b\times d$ Toeplitz matrices. For distinct vectors the collision probability of a uniform matrix is $2^{-b}$. Indeed, for the first nonzero column $j$ of their difference, output row $i$ has a fresh diagonal at index $i+d-1-j$. All other contributing diagonals have smaller indices. Choosing these fresh bits in order realizes any output, and linearity gives equally many preimages.

In the small case $2|S_x^t|\le 2^b$, using both $|S_x|\le a$ and $|S_x|\le2^L$. A fixed tuple collides with some other member of its fiber with probability at most $1/2$. Among $r$ independent matrices, the probability of no isolating matrix is at most $2^{-r}$. Fewer than $2^r$ address-tuple pairs occur. A single family isolates all pairs. The algorithm uses this existence argument without sampling.

For soundness, encode each tuple by an isolating matrix index and its image. Within each powered fiber this map is injective. Since $2\cdot15^{11}\le16^{11}$ and $4r<2^{2k+10}$,
$$
 |S_x|^t\le r2^b\le 4r a^t < 2^{2k+10}a^t\le M^t.
$$
The strict inequality for $r$ follows from $n+L<2^k$, $t\le132\cdot 2^k$ and $r=n+Lt+1$.

Guess the whole family $H$. Universally supply $x$, a tuple $v$ and one competitor $z_j$ for each matrix. If $v\in S_x^t$, require that some index $j$ satisfies
$$
 (z_j\in S_x^t\ \land\ H_jv=H_jz_j)\ \Longrightarrow\ v=z_j .
$$
The verifier loops over polynomially many indices. When no index isolates $v$, simultaneous distinct colliders refute the test. Restriction follows by using the same family and specializing $x$. This last property matters inside the gap. $\square$

\newpage

# 3. A certificate for an initial interval

Keep a log $\ell$ of labeled examples. Let $V$ be all legal codes agreeing with $\ell$, initially all legal codes. Maintain an upper bound $U$ on $|V|$, initially $2^L$. Put $u=\lfloor8U/15\rfloor$ and $M=u+1$. A separate checkpoint describes the known prefix of length $i$ by the last installed hypothesis and a possible correction at $i-1$. Write $F$ for the labels so described. At the first installation $i=0$.

**Installation.** For a cutoff $z\le N=2^n$, ask whether some $c\in V$ agrees with $F$ before $i$ and passes Lemma 2 for the fibers
$$
 S_x(c,z)=\{g\in V:g(x)\ne c(x)\}\quad(x<z),\qquad S_x=\varnothing\quad(x\ge z).
$$
Call this predicate $P(z)$, setting $P(N+1)$ false. Reject if $P(0)$ fails. Bisect the interval $[0,N+1]$ for $n+1$ steps, retaining a true left endpoint and a false right endpoint. This yields $P(z)$ and $\neg P(z+1)$. Only endpoint truth values matter. Recover a passing code with $L$ more calls, tentatively fixing each next bit to zero. All these questions share the same test, with a mask for the fixed positions.

**Observation.** In streaming mode, keep $c$ at the next address $j$ if $j<z$ and $c(j)=f(j)$. Otherwise process a trigger at $j$. In LF mode, propose $c$. Return it on equality. On disagreement jump directly to the returned address $j$ and trigger there, even when the jump crosses $z$. In either mode $F$ through $j$ is now $c$ before $j$ and the observed or inferred label at $j$.

**Update.** Call $x\le j$ light if Lemma 2 accepts the constant family with fiber $B_x=\{g\in V:g(x)=F(x)\}$. Ask whether some light address lies below a given cutoff. Check existence first, then use $n$ bisections to find one. Reject on failure. On success append $(x,F(x))$, set $U=u$ and reinstall at prefix length $j+1$.

**Lemma 3.** If a full solution $g$ exists, every trigger has a light address.

**Proof.** All solutions remain in $V$. At an error before $z$, the label is binary, so $B_j=S_j(c,z)$. Restriction makes $j$ light. Otherwise $j\ge z$. If no address is light, then for every $x\le z$ we have $16|B_x|>15M>8U$. Each dissent set for $g$ on these addresses has size below $U/2$. All other fibers at cutoff $z+1$ are empty. Lemma 2 makes $g$ a witness for $P(z+1)$ at the original installation, a contradiction. This also covers a correct prediction at the boundary. $\square$


**Example.** Take $n=2,L=6$ and use all 64 codes. In address order their tables are $1100$ (22 codes), $1010$ (21) and $0110$ (21). Initially $M=35$. Only the first group passes at $z=2$, with 21 dissenters on each of the first two bits. At $z=3$ every code has at least 42 dissenters on some coordinate. Thus the boundary is 2. If the target is $1100$, the third prediction is correct, yet only 22 codes support that bit. Recording it discards 42 codes. All comparisons here lie outside the gap.

\newpage

# 4. Counting replies and applying the method to circuits

**Proof of Theorem 1.** If a solution exists, it witnesses $P(0)$ at each installation. Lemma 3 therefore makes every rejection sound. Successful installation gives a legal code matching the whole checkpoint. Quiet streaming steps preserve prefix agreement, so a live code at the end computes the target. In LF mode the teacher confirms the output directly.

After recording a light point we have $|V_{\rm new}|=|B_x|<M$, hence $|V_{\rm new}|\le u$. As $2u^2\le U^2$, after $m$ records the current bound satisfies $2^m U^2\le 2^{2L}$. A live code requires $U\ge1$, so $m\le2L$. There are at most $2L+1$ triggers including a possible terminal failure. Each LF question either ends the run or triggers an update. It follows from the same live-state bound that at most $2L+1$ proposals are made.

Write $D=n$ for now. Installation costs $1+(D+1)+L$ decisions. A trigger costs at most $1+D$ more before reinstallation. In total
$$
 Q=(L+D+2)+(2L+1)(L+2D+3).
$$
This gives the stated bound. For a pick, guess $c$ and the hashes together. For a point, guess $x$ and the hashes. A universal address checks prefix agreement of $c$ alongside the isolation test. Membership in $V$ checks only the short log, even for competitors. Thus a tag selects between two polynomial-time matrices of a single $\exists\forall$ language. Queries encode dimensions in unary. The client uses polynomially many local operations per step, and LF jumps need no prefix scan. $\square$

**Why keep a separate log?** The prefix test is universal over addresses. If we required every competitor to satisfy it, then an invalid competitor could require an additional witness address inside the universal block. A log of actual labels makes the sets counted in Lemma 2 locally decidable. Only the chosen code has to pass the full comparison.

**Corollary 4 (search-MCSP).** For circuits with $n$ inputs and at most $s$ gates over AND, OR and NOT, take $L=(3s+2)(\lfloor\log_2(n+s+2)\rfloor+1)$ as in Appendix A. For every $n,s\ge0$ the same conclusions hold with $Q\le10L^2+14L+5\le14L^2$ and client costs polynomial in $n+s+2$.

**Proof.** Only $n>L$ needs a change. Set $a_0=\lfloor\log_2(n+2)\rfloor+1$, $R=2\lfloor L/a_0\rfloor$, $D=a_0R\le2L$. Restrict nonempty dissent fibers and light points to addresses of weight at most $R$. Two codes together mention at most $2(3s+2)\le R$ input wires. Clearing any unmentioned set bit preserves both outputs. Thus a first disagreement has weight at most $R$. If a solution exists, this applies to every early error. The boundary argument uses only the restricted fibers. Appendix A gives an ordered grid of depth $D$ for both searches. Prefix comparisons still cover every address. Substitution gives the bound since $L\ge4$. $\square$

\newpage

# 5. What can be optimal?

**Theorem 5 (proper proposals for free in teacher calls).** For any finite binary class, a deterministic LF decision tree can be made proper with the same teacher cost and output on every realizable target. On an arbitrary target it either simulates the tree or correctly rejects with no increase in teacher calls. This statement allows unlimited local computation.

**Proof.** Reject if the class is empty. For a proposal $g$, choose a legal $h$ matching the longest possible initial segment of $g$. Let $i$ be their first difference, using $N$ for equality. Ask about $h$ and receive $j$ in the same convention. If $i\ne j$, the original reply is $\min(i,j)$. If both equal $N$, return equality to the simulated tree. If $i=j<N$, the target agrees with $g$ through $i$, since both bits differ from $h(i)$. This contradicts maximality for any realizable target. Reject. Iterating this rule proves the claim. $\square$

For succinct proposals with a fixed polynomial-time evaluator, this simulation has a simple oracle implementation. Ask if any legal code agrees with $g$ before a cutoff. This is an $\exists\forall$ test. Check nonemptiness, bisect for the longest prefix, then recover a code bit by bit. This costs at most $n+L+2$ extra decisions per proposal. Theorem 5 itself only counts teacher calls.

**Theorem 6 (matching LF order).** Let $r_0=\lfloor\log_2 s\rfloor\ge16$ and $2r_0\le n\le s$. Every deterministic learner exact on realizable targets, with LF as its only target access, needs at least $L/256$ teacher calls in the worst case. Proposals may be arbitrary and target-independent auxiliary computation unrestricted.

**Proof.** First suppose every labeling of the first $H$ addresses has a legal extension. With $i<H$ bits fixed, answer a proposal by fixing bit $i$ opposite to its prediction and returning the first actual mismatch, possibly earlier. All extensions give this answer. After fewer than $H$ calls, two realizable completions have different next bits and identical transcripts, so the learner cannot halt. A completion after $H$ steps witnesses the lower bound.

Put $p=\lfloor\log_2\lfloor r_0/2\rfloor\rfloor$, $q=r_0-3$, $u=2^p$, $H=2^{p+q}$. Then $u\ge8$, $2u\le r_0<4u$ and $p+q<n$. On these addresses the low $p$ bits index a row and the next $q$ bits select a column. Precompute all $2^u$ column functions using at most $5u$ gates each. A binary tree with constant leaves uses four gates per selector. Share the results and select the desired column with at most $4\cdot2^q$ further gates. As $10u\le2^u$, the cost is at most $2^{2u-1}+2^{r_0-1}\le s$. Field width is at most $r_0+3$, hence $L\le4sr_0$. Now $2^{r_0}r_0\le32H$ and $s<2^{r_0+1}$ give $L\le256H$. $\square$

**Corollary 7 (this streaming algorithm).** In the same regime there is a realizable stream costing at least $L^2/256$ auxiliary replies. At each of the first $H$ steps set the next label opposite the live prediction. Every prefix still has a legal completion. The state depends only on the prefix, so each trigger forces a successful $L$-bit extraction. This proof is specific to the extraction rule. A general oracle lower bound remains open.

\newpage

# Appendix A. Encodings and costs

**Circuit code.** Each of $3s+2$ little-endian fields has width $w=\lfloor\log_2(n+s+2)\rfloor+1$. Two give gate count and output. The $s$ slots each give tag and two operands. Tags $0,1,2$ denote AND, OR and NOT respectively. Wires start with constants 0 and 1 followed by input bits in order of increasing significance. Gates refer only to earlier wires with arbitrary fanout. NOT has zero second operand. Unused slots are zero. The output must exist. The alternative MCSP-135 parser uses two-bit tags and big-endian indices. The two encodings agree on existence by translating active slots in order and padding with zeros.

**Ordered grid.** For $n>L$, set $E=2^D$. Read an index below $E$ as $R$ digits of $a_0$ bits, most significant first. An empty list or leading zero gives zero. A positive digit $b$ gives $h+\min(h-1,v)$ for $h=2^{b-1}$ and recursively decoded suffix $v$. Cap at $N$, and append $G(E)=N$, $G(E+1)=N+1$. Consecutive leading-digit blocks have ordered ranges. Listing set-bit positions from largest to smallest, increased by one and zero-padded, hits every eligible address. Thus in $[G(i),G(i+1))$ the only possible eligible point is $G(i)$. Repetitions are harmless. Adjacent opposite pick replies transfer to $P(G(i))$ and $\neg P(G(i)+1)$ since the eligible fibers are unchanged up to the next grid value. For light points bisect the existence predicate with cutoffs $G(E-j)$, $0\le j\le E$. The transition locates a light point at the lower cutoff. Only queried grid entries are evaluated. When $n\le L$ use the identity grid.

**Request size.** Send unary $n,s$ with terminators, $2L+1$ log slots of $n+2$ bits, $U$ in $L+1$ bits, prefix length in $n+1$, the old code and last bit, a cutoff of width $n+2$, a tag and two $L$-bit fields for mask and values. A slot has a presence bit, an address and a label. Each of $q$ calls sends exactly
$$
 A=(2L+1)(n+2)+4L+3n+s+8
$$
bits, with $A\le7L^2$ when $n\le L$. Between streaming steps the bank takes $2L(n+2)+2L+n+3$ bits apart from cursor and reply counter. Temporary query buffers are separate.

**Quantified bits.** A seed of $d+b$ bits includes one unused diagonal bit. Reserve $2d+2$ bits for it. The existential and universal blocks respectively have lengths
$$
 P=n+L+(2d+2)r,\qquad Y=n+L+d+dr .
$$
For $T=(L+1)k$, we have $d\le132T$, $r\le n+133T$, hence $P+Y\le400T(n+133T)$. When $n\le L$ this is at most $53600T^2$, or $O(L^2\log^2(L+2))$.

\newpage

# Appendix B. Verification and interpretation

**A concrete scale.** The following values use the actual field widths and worst-case reply bounds at $n=s=32$. Here $L=686$, $k=10$, $t=330$ and $r=226{,}413$.

| Quantity | Value |
|:---|---:|
| LF teacher calls, upper bound | $1{,}373$ |
| Auxiliary replies, upper bound in either model | $1{,}034{,}589$ |
| Persistent bank, bits | $48{,}055$ |
| Outgoing bits per compact request | $49{,}562$ |
| Existential bits in the verifier | $102{,}511{,}203{,}424$ |
| Universal bits in the verifier | $51{,}255{,}602{,}038$ |

The verifier assigns the two large blocks internally. The client obtains one bit. These figures do not imply a practical solver. The lower-bound regime of Theorem 6 excludes this small example.

**Uniformity.** A fixed verifier parses the unary dimensions, checks the body length and validates parameter ranges. On well-formed data it builds the straight-line test for Lemma 2, the chosen task and the circuit parser. It loops over polynomially many hashes, tuple entries, gates and log entries. Powers such as $a^t$ have $O((L+1)t)$ bits because $M\le2^L+1$. The client uses the same polynomial bounds for grid recursion and data encoding. For arbitrary representations in Theorem 1 one uses the assumed polynomial-time algorithms for legality and evaluation and transmits $n,L$ in unary.

The stack program evaluates the matrix under a supplied assignment. Each Toeplitz row uses binary products and sums modulo two. A tape machine can generate the finite templates using nested counters, scan lists to retrieve entries, and evaluate the program with a polynomial number of cells of polynomial width. Even copying a whole list at each operation incurs polynomial overhead. The test on arbitrary input strings therefore gives a $\Sigma_2^p$ language. Evaluating its quantified truth by enumeration may take far longer.

**Proof boundary.** The [Lean 4 project](https://github.com/khanukov/mcsp136) checks the finite-class argument, proper simulation, the explicit circuit construction and the two lower bounds. For circuits it checks raw stream input, the binary request format, the computation of the matrix, the block and program lengths, the reply counts and the bank. A second, expanded encoding includes the program and has a separate verified bit-channel clock. The two encodings agree on the adaptive path. The ordinary tape implementation and its polynomial time analysis above are mathematical arguments outside the Lean development.

Run \texttt{bash verify.sh} with Lean 4.19.0 and the pinned mathlib. Use \texttt{lake env lean Inspect.lean} to print the types of \texttt{Sparse.optimalLF}, \texttt{Sparse.Ordered.noTeacherGap}, \texttt{Sparse.compactMCSP}, \texttt{Sparse.Short.streamLower} and the intermediate results. The [proof map](https://github.com/khanukov/mcsp136/blob/main/AUDIT.md) explains which encodings each theorem concerns.

\newpage

# Appendix C. Closest comparisons

**Learning.** A first counterexample is stronger than an arbitrary one. Ibarra and Jiang [1] study this teacher for languages. Bshouty et al. [2] learn circuits with ordinary equivalence queries and randomized expected NP assistance or deterministic third-level assistance, using larger hypotheses. Kakade and Kalai [3] analyze expected mistakes in realizable transductive learning. Attias et al. [4] count calls when access to the class itself is restricted to ERM or consistency oracles. Here the code and evaluator are known. A correct prediction can cost an update. The prefix adversary in Theorem 6 is related to Klivans et al. [5], with the additional requirement that the answer be the earliest true mismatch.

**Streaming.** McKay, Murray and Williams [6, Algorithm 1] merge a stored circuit with each block of about $s\log s$ bits, using a minimum-circuit search operation reduced to short $\Sigma_3$ queries. For ordinary circuits and any feasible output, one can also ask if some code matches the block and agrees with the old prefix at every earlier address. This gives an adaptive $\Sigma_2^p$ implementation with $O(L)$ decisions per block by fixing code bits. This observation is our comparison. Our contribution concerns the total number of answers across the entire stream. The price includes a larger request and a large verification predicate. A positive lower bound on auxiliary calls for *all* polynomial-work clients in this model would already rule out $\mathrm P=\mathrm{NP}$, which would make the auxiliary test locally computable.

**Background and provenance.** Isolation and approximate counting are classical [7, 8]. This version combines the [MCSP-135](https://github.com/khanukov/mcsp135/tree/cfea631fa8d1915dbd66a4690eb8c3dd9789b9af) parser, the [MCSP-136](https://github.com/khanukov/mcsp136/tree/91e26a87a3d558c9cfb3a8d94287dfb2a3296493) boundary argument and adaptations of [MCSP-138](https://github.com/khanukov/mcsp138/tree/976f1e97407d9860159b93a4d2be745fcdbe5b9e) hashing and circuit constructions. The comparison concerns the stated models. Priority for the precise combination remains open to review.

**References**

\small

1. O. H. Ibarra and T. Jiang. [Learning regular languages from counterexamples](https://doi.org/10.1016/0022-0000%2891%2990016-X). JCSS 43 (1991), 299–316.
2. N. H. Bshouty, R. Cleve, R. Gavaldà, S. Kannan and C. Tamon. [Oracles and queries that are sufficient for exact learning](https://doi.org/10.1006/jcss.1996.0032). JCSS 52 (1996), 421–433.
3. S. Kakade and A. T. Kalai. [From batch to transductive online learning](https://proceedings.neurips.cc/paper_files/paper/2005/file/17693c91d9204b7a7646284bb3adb603-Paper.pdf). NeurIPS 2005.
4. I. Attias, S. Hanneke and A. Ramaswami. [Tradeoffs between mistakes and ERM oracle calls in online and transductive online learning](https://proceedings.nips.cc/paper_files/paper/2025/hash/6d8452744e2dd26f3dfcba34cff6e06e-Abstract-Conference.html). NeurIPS 2025.
5. A. Klivans, P. Kothari and I. C. Oliveira. [Constructing hard functions from learning algorithms](https://www.dcs.warwick.ac.uk/~igorcarb/documents/papers/KKO13.pdf). ECCC TR13-129, revision 1 (2013), p. 10.
6. D. M. McKay, C. D. Murray and R. R. Williams. [Weak lower bounds on resource-bounded compression imply strong separations of complexity classes](https://doi.org/10.1145/3313276.3316396). STOC 2019.
7. M. Sipser. A complexity theoretic approach to randomness. STOC 1983, 330–335.
8. L. Stockmeyer. On approximation algorithms for #P. SIAM J. Comput. 14 (1985), 849–861.

**Disclosure.** Dmitry Khanukov is the sole author and takes responsibility for the work. OpenAI GPT-6.3 Astra and Codex assisted with proofs, formalization, testing and writing. This preprint has not been peer reviewed. © 2026 Dmitry Khanukov. Paper and documentation under CC BY 4.0, original code under MIT, two upstream modules under Apache 2.0.
