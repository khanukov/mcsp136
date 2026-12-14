---
title: "One-pass circuit search with few second-level oracle calls"
subtitle: "MCSP-136 • Research draft 0.1.0"
date: "14 December 2026"
geometry: margin=1in
fontsize: 11pt
---

**Abstract.** A short description class admits a deterministic mistake-driven compressor whose expensive operations occur only at changes of hypothesis. For $L$-bit descriptions on $n$ variables, we give a one-pass exact search reduction with at most $2L$ nonempty updates and $O(nL^2)$ decisions by one fixed $\Sigma_2^p$-complete language. It handles unrealizable streams using a retrospective decoder. The key quantifier choice places an address inside a public-coin set-size test. A consequence is a conditional running-time implication for SAT. The paper gives mathematical proofs. Lean verifies selected deterministic lemmas only.

# 1. Model and statement

Fix $n\ge1$, $N=2^n$, and $L\ge1$. A nonempty class is given by a polynomial-time validity test on $L$-bit codes and a polynomial-time Boolean evaluator on code and $n$-bit address. Time is measured in $n+L$ with uniform algorithms and polynomially bounded public parameters. Count descriptions with multiplicity across equivalent functions. Read the $N$ labels in binary address order. The parameters are known in advance. An answer is any valid code computing all labels, or NONE.

**Theorem 1.** There is a deterministic one-pass algorithm using at most $2L+1$ predictor constructions, at most $(2L+1)(1+L+KL)+1+L$ decisions for $K=256(n+1)+1$, and polynomial query length, initialization, worst-case update, finalization and working space in $n+L$. Total time is $N\,\mathrm{poly}(n+L)$. The oracle is truth of Boolean circuits with an existential input block followed by a universal block. It is fixed for all classes. Only the answer bit costs one step. Building and writing each query is charged.

For MCSP take unary $s\ge n$. Number inputs and two constants first. With $w=\lceil\log_2(n+s+2)\rceil$, use a $w$-bit gate count, $s$ slots of two type bits and two $w$-bit indices, then a $w$-bit output index. Active types AND, OR, NOT use earlier wires only, with zero second field for NOT. Reject spare types, nonzero padding, excessive counts and unavailable outputs. Hence $L=2w+s(2+2w)$. A linear sequence of gate evaluations suffices with polynomial indexing overhead. This is threshold search, with no minimum-size requirement.

# 2. A total large-fiber test

**Lemma 2.** For polynomial-time predicates defining $A_x\subseteq\{0,1\}^L$ and $x\in\{0,1\}^n$, a uniform total $\Pi_2^p$ test accepts if some fiber has size at least $M$, and rejects if all have size at most $15M/16$. In between, either value is permitted. The same holds for one set by ignoring the index.

**Proof.** Reject malformed encodings. Accept threshold zero, reject $M>2^L$, and use existential nonemptiness for $M=1$ with an unused universal block. For $2\le M\le2^L$, set $k$ to the bit length of $\lfloor M^{80}/8\rfloor$ minus one. Thus
$$8\cdot 2^k\le M^{80}<16\cdot 2^k.$$
A challenge consists of a binary $k\times80L$ matrix and a $k$-bit offset, independently uniform, using $d_0=k(80L+1)$ bits. Ask for an ordered tuple from $A_x^{80}$ mapping to zero under the affine map. For two different tuples the difference has a nonzero coordinate. Per row, varying that column determines the output difference and varying the offset determines the first output. This proves uniform pairwise independence across tuples.

Writing $X$ for the number of hits and $\lambda=|A_x|^{80}2^{-k}$, summing indicators and distinct pairs gives $E X=\lambda$ and $E X^2\le\lambda+\lambda^2$. Apply Cauchy--Schwarz to $X\,1_{X>0}$ and use $1_{X>0}\le X$ to sandwich the success probability between $\lambda/(1+\lambda)$ and $\min(1,\lambda)$, including the empty case directly. Large fibers give at least $8/9$. Small fibers give below $1/8$ since $128\cdot15^{80}<16^{80}$.

Take $a=n+d_0+2$, $R=16a^2$, $d=Rd_0$. Let $B$ consist of $d$-bit challenge strings admitting **one common** $x$ and successful tuples in at least half the independent trials. For fixed $x$, the probability of at least half errors is at most $2^R(1/8)^{R/2}=2^{-R/2}$ by choosing a subset of failed trials (false successes in the small case). A large fiber fixes one good index. In the all-small case union bound over the $2^n$ possible indices, even when chosen after the coins. Thus the respective densities are at least $1-1/[2(d+1)]$ and at most $1/4$. Indeed $2(d+1)\le34a^3\le2^{6+3a}\le2^{8a^2}$ and $8a^2\ge n+2$. A witness has $n+R(1+80L)$ bits using a mask and padded tuples. Verification loops over the selected trials, checks memberships and computes matrix products.

Use the predicate
$$\forall t_1,\ldots,t_{d+1}\ \exists u,w_1,\ldots,w_{d+1}:
\bigwedge_{i=1}^{d+1} V_B(u\oplus t_i,w_i).$$
Each shift and $u$ has $d$ bits. In the dense case the fraction excluded by all translated complements together is at most one half. In the sparse case independent shifts leave expected intersection size at most $2^d4^{-(d+1)}<1$, so some intersection is empty. The conjunction is a polynomial loop. This proves the lemma, including totality independent of the promise. $\square$

# 3. Synthesis without another alternation

Let $E$ be the explicit list of mistakes, and $V$ the valid codes agreeing with them. Test nonemptiness by NP, a subcase of the oracle. Assume $m=|V|>0$. Use Lemma 2 on $V$, negating the answer to a query for the complement. Maintain accepted and rejected endpoints initially $1,2^L+1$. Replace the endpoint having the midpoint's answer. The width halves in $L$ steps. Consecutive endpoints $U,U+1$ imply
$$m\le U,\qquad15U<16m.$$
Indeed rejection at $U+1$ excludes $m\ge U+1$, and acceptance excludes the small case at $U$. No monotonicity is used.

**Lemma 3.** With $M=\lceil3U/5\rceil$ one can deterministically construct a list of $K$ members of $V$ whose majority $H$ has fewer than $16m/25$ dissenters at every address, in $KL$ further decisions.

**Proof.** For a list, use Lemma 2 on $A_x=\{c\in V:c(x)\ne H(x)\}$. Require a valid list and rejection of that test. For every passing list,
$$|A_x|<M\ \Longrightarrow\ |A_x|<3U/5<16m/25,$$
where the first implication uses integrality. To prove existence, sample with replacement. For each address Hoeffding's inequality gives error probability at most $2\exp(-K/128)$ for deviation greater than $1/16$ from the population frequency of ones. The sum over $N$ addresses is below one. For a simultaneous approximation, the fraction dissenting from the sample majority is at most $9/16$, and $9m/16\le15M/16$. Thus every fiber is small, forcing rejection.

For any prescribed prefix the query is
$$\exists(\text{list},t)\ \forall(u,w):
\quad\text{prefix and membership checks}\ \land\
\neg\bigwedge_i V_B(u\oplus t_i,w_i).$$
Here $t$ is the shift tuple, and $w$ includes all index and tuple witnesses. Trivial threshold branches use their corresponding complemented matrices. Quantifying an address outside the test would lose this argument. Try zero at each position and choose one if zero has no extension. A passing extension remains after every step. Uniformly unroll the polynomial verifier as a Boolean circuit by representing each bounded tape configuration and its local successor for each clock step, hardwiring the instance. This has polynomial size and construction time. Internal wires are gates, so no extra witness block is needed. This also gives completeness of the chosen oracle for the two-block class. $\square$

# 4. Stream, decoder and costs

Start with $E$ empty. Predict each next bit with the current list. On agreement change only the counter. On disagreement store the address, true bit and old list, append the labeled address to $E$, test nonemptiness and rebuild if possible. If empty, return NONE after consuming the remainder. A true code survives every filter. Each nonempty update retains fewer than $16/25$ of the old codes, since the label is binary. Two consecutive updates retain less than half, as $2\cdot16^2<25^2$. Starting from at most $2^L$, there are at most $2L$ nonempty updates, plus possibly one terminal failure. This proves the claimed construction count.

For a completed nonempty run, on address $i$ find the first logged address at least $i$. Use its stored label on equality, its old list's prediction if strictly larger, or the current prediction if none exists. This returns the observed bit because the predictor was constant throughout that interval and every disagreement was logged. Compile this decoder $D$ by unrolling the polynomial scan. Ask
$$\exists c\ \forall x:\quad \mathrm{valid}(c)\land c(x)=D(x).$$
Return NONE on rejection and otherwise recover a code by $L$ prefix decisions. This establishes exactness on arbitrary inputs. For example, with allowed tables 1000, 0100, 0010, their majority 0000 makes no mistakes on 0000 but no allowed code works.

Each attempt uses one nonemptiness test, and only successful ones use the remaining $L+KL$ queries. A terminal attempt follows at most $2L+1$ successful attempts. In that case the final search is omitted, so the stated bound covers both branches. The history costs $O(L(KL+n))$ bits. Polynomial scratch suffices for synthesis, query buffers, evaluations and decoding. With a pausable separate input and one two-way work tape, simulate each local polynomial computation by bounded sweeps over that region, reusing scratch. Check the end marker after exactly $N$ bits, rejecting early termination or an extra bit. These observations prove Theorem 1.

**Corollary 4 (learning).** For realizable targets the same construction learns with at most $2L+1$ equivalence queries allowing arbitrary majority circuits as hypotheses. Each counterexample provides the opposite label and triggers a nonempty update. No membership queries or ordering of counterexamples are needed. This formulation permits improper intermediate and final hypotheses.

# 5. Conditional time consequence

Let $r=\lceil\sqrt n\rceil$, $s=2^r$ (handle finitely many cases with $s<n$ by the same encoding). Suppose the fixed oracle language has a uniform deterministic solver in time $2^{o((\log_2 u)^2)}$ on length $u$. Both the number and maximum length of calls are $2^{O(r)}$. Taking a maximum over shorter lengths preserves the bound $2^{o(n)}$ by separating the finitely many lengths below any fixed cutoff. Simulating each solver independently with polynomial overhead and multiplying by the call count still costs $2^{o(n)}$. Ordinary work costs $N2^{O(r)}$.

For an initially blank work tape and separate one-way input with no length advice, copy the input on one track. Maintain a binary length counter beside the advancing head on another track, shifting it one cell per bit in logarithmic time. Check the resulting length is a power of two and recover $n$. Return left carrying the parameters. During replay keep the compact ordinary workspace anchored at the current symbol on separate tracks. Move that workspace one cell right after each symbol by a right-to-left copy and a return sweep. During solver calls freeze the anchor, preserve ordinary tracks and use fresh tracks to its right with a marked high-water position. Encode simulated two-way tapes by folding at their origins. Standard sweeps through at most polynomially many visited cells per simulated step, followed by clearing to the marked boundary and returning, cost polynomial in query length plus solver time. The input track is never altered. This proves the same time bound for this specific one-work-tape model with unrestricted space. A single tape initially containing the input also suffices by first counting on a separate track. This extension loses the compact space bound.

If SAT takes $2^{O((\log u)^\alpha)}$ time for fixed $1\le\alpha<\sqrt2$, guess the existential assignment and decide the remaining universal condition by negating SAT on the negated matrix with that assignment fixed. Gate variables in this inner SAT instance encode gate values by local equivalences. The resulting nondeterministic computation has a uniform clock $T=2^{O((\log u)^\alpha)}$ (choose a rational exponent strictly between $\alpha$ and $\sqrt2$ if necessary). The Cook--Levin tableau has construction time and length polynomial in $T$. Applying the SAT solver to it costs $2^{O((\log u)^{\alpha^2})}$ with the chosen exponent, sufficient for the premise above. Consequently a lower bound excluding time $N2^{n^{2/3}}$ in the specified model would rule out all these SAT algorithms. No such lower bound is established here. The strict endpoint matters.

# 6. Relation to earlier work

Littlestone's mistake model and the halving strategy predate this work. Bshouty et al. give randomized NP-assisted and deterministic third-level equivalence learning. Their framework motivates Corollary 4. The set-size and shift arguments use classical approximate counting and public coins. Our question is the simultaneous cost of deterministic selection, streaming and exact rejection.

McKay, Murray and Williams (MMW), Algorithm 1, split the stream into blocks of length about $s\log s$. Each merge replaces a prefix description by one consistent with that prefix and the next block. Thus the scheduled number of merges is of order $N/(s\log s)$ when blocks fit, rounding up and padding the last block as needed. Even a second-level query can request a consistent extension by guessing a code and universally checking addresses, with prefix search for output. The distinction here is the number of expensive phases. MMW have tighter space and query length and treat oracle circuits. Our decision count is advantageous when $nL^2=o(N/(s\log s))$, including the specialization above. It gives no general speedup in ordinary work. The comparison is to a particular algorithm, with no lower bound on alternatives.

**References**

1. N. Littlestone (1988). Learning Quickly When Irrelevant Attributes Abound. Machine Learning 2, 285–318.
2. N. H. Bshouty et al. [Oracles and Queries That Are Sufficient for Exact Learning](https://www.cs.upc.edu/~gavalda/papers/OraclesAndQueries.pdf). JCSS 52 (1996).
3. L. Stockmeyer. On Approximation Algorithms for #P. SIAM J. Comput. 14 (1985), 849–861.
4. S. Goldwasser and M. Sipser. Private Coins versus Public Coins in Interactive Proof Systems. STOC 1986.
5. D. M. McKay, C. D. Murray and R. R. Williams. [Weak Lower Bounds on Resource-Bounded Compression Imply Strong Separations of Complexity Classes](https://doi.org/10.1145/3313276.3316396). STOC 2019, Theorems 1.2 and 4.1.
6. M. Cheraghchi, S. Hirahara, D. Myrisiotis and Y. Yoshida. [One-Tape Turing Machine and Branching Program Lower Bounds for MCSP](https://doi.org/10.4230/LIPIcs.STACS.2021.23). STACS 2021. See also [ECCC revision](https://eccc.weizmann.ac.il/report/2020/103/revision/1/), Lemmas 9 and 16.

**Provenance.** Based on Dmitry Khanukov's MCSP-136 research materials. AI assistance was used for proof reconstruction, writing, formalization and testing. Draft for human review. Authorship and publication approval pending.
