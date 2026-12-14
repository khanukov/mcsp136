---
title: "Deterministic one-pass circuit search with a quadratic number of second-level queries"
subtitle: "MCSP-135 and MCSP-136"
author: "Dmitry Khanukov"
subject: "MCSP-135 and MCSP-136, research preprint, version 0.5.0, CC BY 4.0"
keywords: [MCSP, circuit complexity, exact learning, streaming algorithms, Lean 4]
date: "14 December 2026 • Preprint 0.5.0 • [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)"
papersize: a4
geometry: margin=24mm
header-includes:
  - '\setlength{\emergencystretch}{2em}'
  - '\clubpenalty=10000'
  - '\widowpenalty=10000'
fontsize: 11pt
colorlinks: true
---

**Abstract.** Given an $n$-variable truth table in address order and a gate bound $s$, we find a circuit of at most $s$ gates or report that none exists. Our deterministic one-pass algorithm uses at most $10L^2+14L+5$ one-bit answers from a single language in $\Sigma_2^p$, where $L$ is the length of a circuit description. The bound holds even when an address is longer than a description. One circuit represents the observed prefix. A simultaneous isolation certificate controls disagreement up to a chosen address. At that boundary we either find a previously observed bit that reduces a population bound or certify rejection. Two searches on a sparse set of addresses suffice. Lean 4 verifies the search, the quadratic bound, the bit-level interface and a fixed bounded word machine for the two-block predicate. We give the usual tape simulation argument separately.

# 1. Problem and result

Let $N=2^n$. The input stream consists of $f(0),\ldots,f(N-1)$ in that order. The algorithm knows the natural numbers $n,s$ and may pause while processing a bit. Its output is a legal circuit for the whole table or the answer NONE. It need not find the smallest circuit. A query is a binary string and its only reply is a bit. In particular the oracle never returns a circuit, a hash family or an address.

Put $w=\lfloor\log_2(n+s+2)\rfloor+1$ and $L=(3s+2)w$. Each of the $3s+2$ fields has $w$ bits. The first two unsigned fields give gate count and output index. Each of $s$ slots has three fields of width $w$ for tag and two incoming wires. Fields are little-endian. Wires start with constants 0 and 1 followed by the input bits from least significant to most significant. Tags 0, 1 and 2 mean AND, OR and NOT. An active gate sees only earlier wires. NOT uses a zero second field. Inactive slots are zero. The output must be available. Arbitrary fanout is allowed. All field values are at most $n+s+2$. Legal arrays define the circuit model, and packing then parsing recovers each such array.

**Theorem 1 (deterministic search).** For all $n,s\ge0$ and all tables the algorithm returns a correct answer after one pass. Whenever live, it holds a legal circuit consistent with every bit already consumed. Let $D\le2L$ be the search depth from Section 2. The total number of one-bit replies is at most
$$
 Q=(L+D+2)+(2L+1)(L+2D+3)
 \ \le\ 10L^2+14L+5\ \le\ 14L^2 .
$$
If $n\le L$ one may take $D=n$ and $Q\le6L^2+11L+5$. The persistent payload between input bits has $2L(n+2)+2L+n+3$ bits, apart from the address cursor and a counter used only to report the number of replies. All requests go to the same language. Their individual and aggregate bit lengths are polynomial in $n+s+2$.

**What changes the bound.** Reconstructing a panel of $\Theta(n+1)$ descriptions at each of $O(L)$ updates costs $O((n+1)L^2)$ decisions. We recover one description per update. It represents the past exactly and has a certificate for a specified initial interval of addresses. The interval may end before a prediction fails. Crossing its endpoint is a reason to act even when the current prediction is correct. The argument in Section 5 explains why the bits already seen suffice to make progress in that case.

# 2. Searching short encodings of addresses

An $n$-bit address is an integer in $[0,N)$. Put $a=\lfloor\log_2(n+2)\rfloor+1$. When $n\le L$, all addresses are eligible and $D=n$. When $n>L$, set
$$
 R=2\lfloor L/a\rfloor,\qquad D=aR.
$$
An address is then eligible if it has at most $R$ one-bits. In either case $D\le2L$.

**Lemma 2 (first disagreement).** The first disagreement of any two circuits, when it exists, is eligible.

**Proof.** Suppose bit $j$ is set there and wire number $j+2$ appears in no field of either circuit. Clearing that bit produces a smaller address. For each circuit, the two evaluations agree on every wire index mentioned in its fields. This holds initially for the constants and the unchanged input wires. Appending a gate preserves agreement because its operands are mentioned indices and the list lengths are equal. In particular the outputs do not change, contradicting the choice of address. The two arrays together mention at most $2(3s+2)$ distinct indices. This is at most $R$ when $n>L$, since $a\le w$. Counting every field, even a tag, only enlarges the bound. $\square$

**Lemma 3 (ordered grid).** Write $E=2^D$. There is a nondecreasing function $G$ on $0,\ldots,E+1$ with $G(0)=0$, $G(E)=N$, $G(E+1)=N+1$ that hits every eligible address. If an eligible $x$ lies in $[G(j),G(j+1))$, it equals $G(j)$.

**Proof.** For $n\le L$ take the identity. Otherwise decode a $D$-bit index below $E$ in $R$ digits of $a$ bits, most significant first. The empty string decodes to zero. A leading digit zero gives zero as well. For a positive digit $b$ set $h=2^{b-1}$ and return
$$
 h+\min(h-1,\text{value of remaining digits}).
$$
Cap the final answer at $N$, then append the two stated endpoints. Each leading-digit block stays within $[h,2h)$, so induction gives monotonicity. To hit $x$, list the positions of its set bits in decreasing order, increased by one and padded with zeros. These digits fit because $2^a>n$. The lower part of $x$ is smaller than its highest power of two, so clipping leaves it unchanged. The last assertion follows from monotonicity and coverage. Repeated grid values cause no difficulty. A single entry requires only $R$ levels of recursion, with $2^a\le2(n+2)$. The grid is never enumerated. $\square$

# 3. Certifying small sets with two quantifiers

**Lemma 4 (total gap test).** Let $S_x$ be subsets of the $L$-bit words, one for each address $x$. There is a two-block test Small with these guarantees for $M>0$.

* If $16|S_x|\le15M$ for every $x$, Small accepts.
* If Small accepts, then $|S_x|<M$ for every $x$.

Membership in a fiber will be tested locally. The predicate has a definite value even between the two thresholds.

**Proof.** Reject $M=0$. For $M=1$ universally check that no word belongs to any fiber. Otherwise set
$$
 t=16(2(n+L)+10),\quad r=n+Lt+1,\quad d=\lfloor15M/16\rfloor,\quad B=2d^t+1.
$$
Regard each ordered tuple in $S_x^t$ as an $Lt$-bit string. For a coefficient vector $h$ over $\mathbb{Z}/B\mathbb{Z}$ define the hash of $a$ to be the sum modulo $B$ of the coefficients in the one-positions of $a$.

For distinct $a,b$, equality of hashes determines any one coefficient in a differing position once the others are fixed. Its sign is $+1$ or $-1$, so this holds for composite moduli. Formally, the pair consisting of a colliding vector and a free residue injects into all vectors by replacing that coefficient with the free residue. Thus at most a $1/B$ fraction collide.

Choose $r$ such vectors independently. Call $a$ isolated in a fiber if for some vector its hash differs from the hash of every other member of that fiber's power. In the small case $|S_x^t|\le d^t$. For a fixed pair $(x,a)$ the fraction of single vectors that collide with a competitor is at most $d^t/B \le 1/2$. At most a $2^{-r}$ fraction of vector families fail for that pair. There are at most $2^{n+Lt}$ pairs, so a single family isolates all required pairs. This is a finite counting argument, and the protocol never draws random coins.

Conversely an isolating family injects each powered fiber into $rB$ positions by recording an isolating index and its hash. We claim $rB<M^t$. Indeed $2d^{16}\le M^{16}$ since $2\cdot15^{16}\le16^{16}$. Also $3r<2^{2(n+L)+10}$ by $n+L+1\le2^{n+L}$ and expansion. Since $d\ge1$,
$$
 rB\le3rd^t <2^{2(n+L)+10}d^t\le M^t.
$$
Consequently isolation excludes a fiber of size at least $M$.

To express isolation, guess the entire family $H$. Universally challenge it with an address $x$, a block $a$, and one competitor $z_j$ per hash. If $a$ belongs to the powered fiber, require at least one $j$ for which
$$
 z_j\in S_x^t\ \land\ h_j(a)=h_j(z_j) \quad\Longrightarrow\quad a=z_j.
$$
If no hash isolates $a$, choose one distinct colliding competitor for each hash to violate the condition. Conversely an isolating index passes every challenge. The search for $j$ loops over $r$ positions inside the matrix. Supplying just one common competitor would break the converse. $\square$

**Restriction.** If the test accepts a family of sets, it accepts the constant family repeating any one member. Reuse the same hashes and specialize the universal condition to the selected address. For $M=1$ this follows from emptiness. We will use restriction inside the gap, where the two numerical implications alone are insufficient.

# 4. The algorithm

Keep a log $\ell$ of address and label pairs. Write $V$ for the set of legal codes matching this log, with distinct codes counted separately. The client never enumerates $V$. Keep an integer $U$ with $|V|\le U$, initially $2^L$ with the empty log. At any given installation set
$$
 u=\lfloor8U/15\rfloor,\qquad M=u+1 .
$$
Initially run the selection procedure below with an empty checkpoint. A checkpoint describes the first $i$ observed bits by a circuit $h$ and the last bit $b$. Thus $F(x)=b$ for $x+1=i$ and $F(x)=h(x)$ otherwise, for $x<i$. At $i=0$ the condition is vacuous.

**Selecting a circuit.** For $t\le N$ and a code $c$ define the family
$$
 S_x(c,t)=
 \begin{cases}
 \{g\in V:g(x)\ne c(x)\}, & x<t\text{ and }x\text{ eligible},\\
 \varnothing, & \text{otherwise}.
 \end{cases}
$$
A pick request asks for the existence of a code $c\in V$ satisfying specified code bits, agreeing with $F$ everywhere before $i$, and passing $\mathrm{Small}(S(c,t),M)$. For $t>N$ the answer is false. Let $P(t)$ denote the request with no specified code bits.

1. Ask $P(0)$. Reject if the answer is false.
2. Start with indices $0,E+1$ with answers true and false respectively for $P(G(j))$. For $D+1$ rounds ask about the midpoint rounded down. Move the true endpoint on a true answer and the false endpoint otherwise.
3. Write $j$ for the final true index and $t=G(j)$. Recover one passing $c$ at $t$ with $L$ pick requests. In each position try zero with the earlier bits fixed. If this fails fix one. Keep $(\ell,U,c,t)$.

The bracket ends with consecutive indices. The invariant only uses the two endpoint values, so it also works for a nonmonotone Boolean test. We have $P(t)$ and $\neg P(t+1)$. Indeed if $t=N$ the latter is automatic. Otherwise $j<E$ and $G(j+1)\le N$. The endpoints differ because their answers differ. By Lemma 3 the eligible addresses before $G(j+1)$ are exactly those before $t+1$. The families agree, hence the false answer transfers.

**Processing address $i$.** Read $b=f(i)$. When $i<t$ and $c(i)=b$, retain the state. Otherwise form the new checkpoint of length $i+1$ using $c$ and $b$. For any $x<i+1$ put
$$
 B_x=\{g\in V:g(x)=F(x)\}.
$$
Call $x$ light if it is eligible and the test accepts the constant family with value $B_x$ at threshold $M$. A point request with cutoff $z$ asks whether some light $x<z$ has been observed.

1. Ask the point request at $N$. If it fails, reject.
2. Search the cutoffs $G(E-j)$ with indices $0,E$ and initial answers true and false. After $D$ midpoint requests the true index $j$ has a false successor. A light address lies between these consecutive grid values. By Lemma 3 it must be $x=G(E-j-1)$.
3. Add $(x,F(x))$ to $\ell$, set $U$ to $u$ and install a circuit at the new checkpoint. The selected address may precede the current bit.

After rejection the client consumes the remaining bits without further calls. At the end return the current circuit if live, and NONE otherwise. A separate length check rejects truncated and overlong raw lists.

**Example.** Take a synthetic class of 64 descriptions with initial three-bit prediction strings $110,101,011$ of multiplicities $22,21,21$. All three addresses are eligible. Here $M=35$. Every minority count is at most 22 and every majority count at least 42. A circuit with prefix $11$ passes through the first two positions, while none passes through all three. At the third bit a zero agrees with that circuit but has support only 22, so an update is justified. A one would give the impossible prefix $111$, with no light address. This example exercises both outcomes of the boundary check.

# 5. Proof of the search bound

**Invariant.** Every solution remains in $V$. The bound $|V|\le U$ holds and the installed code $c$ matches the log and the observed prefix. For the current $t$, the test on $S(c,t)$ has passed. If $t<N$, no full solution $g$ can pass the test on $S(g,t+1)$ with this log and threshold.

Initially every legal code is in $V$ and there are at most $2^L$ codes. At installation every solution satisfies the checkpoint and log. Since all dissent sets at zero are empty, failure of $P(0)$ proves impossibility. Successful installation establishes the final invariant clause by the false endpoint from Section 4. The clause continues to hold as the prefix grows, since it concerns every full solution.

**Lemma 5 (progress).** If a full solution exists and processing a bit triggers the point search, there is an observed light address.

**Proof.** Let $g$ be any full solution. The new checkpoint gives exactly the bits read so far, including the bit that triggered the search. There are two cases.

* If $i<t$, the current prediction is wrong. Circuits $c$ and $g$ agreed before $i$. By Lemma 2, $i$ is eligible. Since labels are binary, $B_i=S_i(c,t)$. Restriction of the installed certificate makes $i$ light.
* Suppose $i\ge t$ and there is no observed light address. Every eligible $x\le t$ has already been observed. By the acceptance implication in Lemma 4, the absence of a certificate for its support forces
  $$
  16|B_x|>15M>8U .
  $$
  As $g(x)=F(x)$, its dissent at $x$ has size $|V|-|B_x|<U/2$. All other fibers of $S(g,t+1)$ are empty. Thus $16|S_x(g,t+1)|\le15M$ simultaneously. Lemma 4 certifies the full family, contradicting the last invariant clause because $t\le i<N$.

This argument includes a boundary already behind the cursor. $\square$

It follows that failure to find a light address certifies rejection. When it succeeds, adjoining the selected pair replaces $V$ by exactly $B_x$. Soundness gives $|B_x|<M$, hence $|B_x|\le u$. All full solutions remain. This reasoning does not require the selected address to be new, and it is $U$ that must decrease even if the actual set stays unchanged. Reinstalling restores the invariant. At the end a live circuit is legal and agrees everywhere. This proves exactness on both positive and negative tables.

**Accounting.** After $k$ recorded pairs,
$$
 2^k U^2\le 2^{2L}.
$$
Indeed $15u\le8U$ implies $2u^2\le U^2$. A live state has at least one code in $V$, so $U\ge1$ and $k\le2L$. Each trigger either adds a pair or terminates the active computation. Including one possible terminal failure there are at most $2L+1$ triggers. Installation costs at most $I=1+(D+1)+L$. A trigger costs at most $J=1+D+I$. No further reply is needed to emit the final code. Therefore the reply count is at most $I+(2L+1)J$. Substituting $D\le2L$ and $L\ge4$ proves the two quadratic bounds. With $D=n\le L$ the same calculation gives the sharper bound.

One state bit records whether the search is live. Each of $2L$ positions contains a presence bit, an address and a label. Store $U$ in $L+1$ bits, the code in $L$ and the boundary in $n+1$. This gives the stated payload. The live code itself recovers older labels when a point request needs them. The implementation never reads a previous stream position.

# 6. One fixed language

**Quantifier placement.** Membership of $g$ in $V$ checks legality and an explicit list of at most $2L+1$ examples. In a pick request the existential block supplies the candidate $c$ and a family of coefficients. A universal address checks prefix consistency of $c$ and also indexes the dissent family. This shared address ranges over the whole domain. The remaining universal bits specify the challenge in Lemma 4. The prefix condition applies only to $c$. Each competitor is tested using just the log, the addressed evaluations and the eligibility condition. In particular the counting test has no prefix-consistency subquery.

For a point request the first block supplies $x$ and the coefficients. The matrix checks the cutoff, eligibility and $x<i$ for the checkpoint length $i$. The support set depends only on $x$, so the universal address may be ignored in this request. Both formats use the same two blocks, with unused fields left free. Coefficients are decoded modulo $B$ from $(L+1)t+2$ bits each, with $t$ denoting the powering parameter of Lemma 4. Every residue occurs because $M\le2^L+1$. The decoder for each block is surjective.

**Theorem 6 (compiled protocol).** There is one fixed language $O$ on binary strings. For every string $w$ of length $m$,
$$
 w\in O\quad\Longleftrightarrow\quad
 \exists p\in\{0,1\}^{m}\ \forall y\in\{0,1\}^{m}:
 \operatorname{verdict}(\operatorname{run}(w,p,y))=1 .
$$
The matrix is a fixed deterministic word machine using exactly $m$ transitions, stack depth and vector lengths at most $m$, and integers below $2^{m+1}$. Let $A$ be the encoded request length bound in the formalization, $S$ the persistent payload size, $q$ the actual reply count and $W$ the total number of query bits written. The protocol uses $W\le qA$ bits of outgoing traffic. The channel performs exactly $2W+3q$ transitions. A single integer $e$ satisfies
$$
 Q+A+(2A+3)Q+S+n+2\le(n+s+2)^e
$$
for all parameters.

**Proof.** The compiler expands each Boolean test into a postorder stack program. It evaluates legal arrays gate by gate, tests a log by a conjunction and computes eligibility by summing the addressed bits. A modular hash is the sum of coefficients selected by a block, reduced modulo the supplied modulus. The simultaneous challenge loops over a polynomial number of copies, positions and hashes. Each loop has a fixed expansion for the parameters of the request. Structural induction proves equality on every assignment and bounds program size by sums and products of the loop bounds and the sizes of their bodies. The unused panel field in the inherited witness layout is padding and is never recovered by the client.

The wire format starts with a one, followed by the two block lengths, instruction count and instruction numbers, each encoded in unary with a terminating zero. Argument references are bounded by the total number of input pins plus a constant. A program of size $k$ on $d$ pins therefore needs at most $1+(d+2+(k+1+k(19+d)))$ bits. Both blocks are padded to the resulting query length. Every pair of assignments to the unpadded blocks extends to padded words.

The reader consumes one bit at a time, executing a stack instruction at each completed opcode. It accepts only with a finished program and one true bit on the stack. Its transition function specifies the behavior on every string. Induction on the consumed bits bounds the counters, stack and cell widths, including failed parses. The final state is the deterministic fold of these transitions. Equality of compiled and logical replies on each reached request preserves the entire adaptive run. A channel starts each request, writes its bits individually, reads one answer, clears the bits individually and resumes. This gives $2m+3$ transitions per request. Summing proves the traffic and channel bounds. Polynomial closure gives the common exponent. $\square$

**Machine interpretation.** The word operations here admit ordinary polynomial bit implementations. One can store the stack as at most $m$ cells of $O(m+1)$ bits, scan it for a vector lookup, and implement addition and comparison by scans. For a nonzero divisor, compute remainder from high to low bits by doubling the residue, adjoining the next bit and subtracting the divisor if necessary. The zero-divisor convention returns the dividend. These operations give a deterministic polynomial-time matrix on every string, hence $O\in\Sigma_2^p$. A client can generate a grid entry by the recursion in Section 2 and expand the finite program templates in polynomial work per request. Even a direct construction that copies intermediate lists costs only a polynomial in their bounded lengths. Circuit evaluation and copying the bank use polynomial work per input bit. This gives polynomial work per update with oracle replies counted separately.

## 6.1. Compatibility with the earlier binary format

**Corollary 7 (MCSP-135).** Let $w_5=\lfloor\log_2(n+s+1)\rfloor+1$ and $L_5=2w_5+s(2+2w_5)$. The same execution can output a word accepted by the MCSP-135 parser, or report that no such word computes the input. The number of replies is at most $56L_5^2$.

**Proof.** The earlier format uses big-endian fields of width $w_5$ for the count, output and operands, and two bits for each tag. From a legal array, emit the header, then the active triples in order, then zero padding. The largest needed wire index is $n+s+1$. Induction on the number of active gates shows that parsing each new triple appends exactly the next wire value. The parser therefore returns the same bit at every address.

Conversely, a successful parse at address zero gives a count at most $s$, legal references relative to the current wire length at every step, the zero second operand of each NOT gate, zero padding and a valid output index. Read those fields into an array and set unused slots to zero. The length before gate $j$ is $n+2+j$, independently of input values. Inducting on the remaining triples gives agreement at every address. Hence the two formats agree on nonexistence too. Finally $w\le w_5+1$ implies $L\le2L_5$. Apply Theorem 1 and observe that conversion uses no oracle. $\square$

**Formal scope.** Theorems 1 and 6 and Corollary 7 are checked in Lean 4 in their stated query and bounded word models. The entry points are \texttt{Sparse.quadraticMCSP} and \texttt{Sparse.jointMCSP135}. The prefix, malformed-input and local bounds are in \texttt{jointPrefix} and the \texttt{Horizon} namespace. The machine interpretation in Section 6 is an implementation argument on paper. The formal channel clock excludes constructing the query and the work inside the oracle. No single-tape simulation theorem or efficient implementation of the quantified truth function is claimed.

# 7. Context and limitations

The halving principle and isolation by hashing are classical [1, 3, 4, 7]. Bshouty et al. [2] study exact learning with an equivalence teacher, including deterministic third-level assistance. Kakade and Kalai [8, Theorem 2] give a proper randomized prediction rule for realizable transductive learning and analyze its expected number of mistakes. Our procedure uses the fixed address order and allows rejection. A switch can also occur after a correct prediction, so a mistake bound alone would not justify the query count.

McKay, Murray and Williams [5, Algorithm 1] already maintain a prefix circuit for search-MCSP. Their algorithm schedules a merge for each block of about $s\log s$ bits and gives tight control of space and query length, also for oracle circuits. See also [6]. The comparison here concerns the number of one-bit answers over an entire stream of ordinary circuit values. The bound does not imply optimality, a faster ordinary implementation, or a complexity-class separation.

**Project history.** [MCSP-135](https://github.com/khanukov/mcsp135/tree/cfea631fa8d1915dbd66a4690eb8c3dd9789b9af) searches for a small simultaneous isolation range and verifies a bit channel. [MCSP-136 v0.4.1](https://github.com/khanukov/mcsp136/tree/8218e9322c06a885b7e61f9ea330768c049b00e5) develops modular isolation and a query compiler. Both recover panels and give $O(nL^2)$ decisions for $1\le n\le s$, with different encoding conventions. [MCSP-138](https://github.com/khanukov/mcsp138/tree/976f1e97407d9860159b93a4d2be745fcdbe5b9e) gives quadratic third-level decisions deterministically or quadratic second-level decisions in expectation. Here a certified prefix boundary and a separate search for one observed example achieve the deterministic second-level bound. The sparse grid removes the remaining address-length cost. The comparison is to these specified algorithms. Priority over all possible formulations is open to review.

**An instance of the bounds.** For $n=s=32$ the MCSP-136 code has $L=686$ bits. With $K=256(n+1)+1$ the previous guarantee was $(2L+1)(1+L+KL)+1+L=7{,}958{,}871{,}160$ replies. The new expression with $D=32$ gives $1{,}034{,}589$. These are upper bounds on replies. Program size can be large, so the comparison cannot be interpreted as a measurement of running time.

\newpage

# Reproducing the proof

Use Lean 4.19.0 with the pinned mathlib revision in the [repository](https://github.com/khanukov/mcsp136). Run \texttt{bash verify.sh} to build, audit axiom dependencies, replay the project declarations in the Lean kernel and run regressions. Run \texttt{lake env lean Inspect.lean} to display the quantified statements and their dependencies.

| Result | Main Lean declarations |
|:---|:---|
| First disagreement and short search | \texttt{circuitSeparated}, \texttt{gridHit}, \texttt{adjacentCell} |
| Simultaneous test | \texttt{small\_accept}, \texttt{small\_sound}, \texttt{restrictSmall} |
| Progress and rejection | \texttt{missed}, \texttt{crossed}, \texttt{mustFind} |
| Reply count | \texttt{scanSpec}, \texttt{queryBound}, \texttt{quadratic} |
| Compiled questions and fixed verifier | \texttt{wireSpec}, \texttt{twoBlocks}, \texttt{channel} |
| Main theorem and compatibility | \texttt{quadraticMCSP}, \texttt{jointMCSP135} |

The proof files include the earlier panel construction and separate conditional applications. The joint theorems take no algorithmic assumptions from those applications. The proof map in the repository records the source provenance and the role of each test.

**References**

1. N. Littlestone (1988). Learning Quickly When Irrelevant Attributes Abound. Machine Learning 2, 285–318.
2. N. H. Bshouty et al. [Oracles and Queries That Are Sufficient for Exact Learning](https://www.cs.upc.edu/~gavalda/papers/OraclesAndQueries.pdf). JCSS 52 (1996).
3. L. Stockmeyer. On Approximation Algorithms for #P. SIAM J. Comput. 14 (1985), 849–861.
4. S. Goldwasser and M. Sipser. Private Coins versus Public Coins in Interactive Proof Systems. STOC 1986.
5. D. M. McKay, C. D. Murray and R. R. Williams. [Weak Lower Bounds on Resource-Bounded Compression Imply Strong Separations of Complexity Classes](https://doi.org/10.1145/3313276.3316396). STOC 2019, Theorems 1.2 and 4.1.
6. M. Cheraghchi, S. Hirahara, D. Myrisiotis and Y. Yoshida. [One-Tape Turing Machine and Branching Program Lower Bounds for MCSP](https://doi.org/10.4230/LIPIcs.STACS.2021.23). STACS 2021. See also [ECCC revision](https://eccc.weizmann.ac.il/report/2020/103/revision/1/), Lemmas 9 and 16.
7. M. Sipser. A Complexity Theoretic Approach to Randomness. STOC 1983, 330–335.
8. S. Kakade and A. T. Kalai. [From Batch to Transductive Online Learning](https://proceedings.neurips.cc/paper_files/paper/2005/file/17693c91d9204b7a7646284bb3adb603-Paper.pdf). NeurIPS 18, 2005, Section 3.

**Author and AI disclosure.** Dmitry Khanukov is the sole author. He used OpenAI GPT-6.3 Astra for proof development, Lean 4 formalization, test design and manuscript preparation. The author takes responsibility for the work. This preprint has not been peer reviewed.

**Availability and licensing.** The [project repository](https://github.com/khanukov/mcsp136) contains the proof, verification log and a map of the machine-checked results. © 2026 Dmitry Khanukov. The preprint and documentation are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The original code is distributed under the MIT License. The two Uniform V1 modules from the upstream project retain their Apache 2.0 license.
