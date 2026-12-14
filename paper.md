---
title: "One-pass circuit search with few second-level oracle calls"
subtitle: "MCSP-136 • Preprint draft 0.3.0"
date: "14 December 2026"
geometry: margin=0.89in
fontsize: 11pt
colorlinks: true
---

**Abstract.** Given a truth table in order, find a circuit of size at most $s$ computing every entry or certify that none exists. We construct a deterministic one-pass reduction with at most $2L$ successful mistake updates and $O(nL^2)$ one-bit oracle answers, where $n$ is the address width and $L$ is the circuit description length. A single family of modular subset-sum hashes certifies simultaneous upper bounds on all dissent sets. This lets the algorithm synthesize a small voting panel by existential-universal queries. A log reconstructs the entire stream, including on unrealizable inputs. Lean 4 verifies the finite binary protocol, exact output, request count, packet widths and persistent payload bound. We also verify an equivalence learner and a reduction to one fixed language of quantified formulas. The unconditional construction of these formulas can be exponentially large. Polynomial implementation costs and the time consequence for SAT still rely on paper arguments.

# 1. Results and model

A table has $N=2^n$ bits in increasing index order $0,\ldots,N-1$. The parameters $n,s$ are known before streaming. A call has one binary reply. We count every prefix decision, including those recovering an output. A description is valid if it encodes a circuit with at most $s$ gates. Any such description computing the table is an acceptable answer. Equivalence of two descriptions does not merge them in a count.

**Theorem 1 (finite binary protocol, Lean).** For all natural $n,s$ and every table, the deterministic protocol below returns a valid answer or returns NONE exactly when no such circuit exists. Define
$$
 w=\lfloor\log_2(n+s+2)\rfloor+1,\qquad L=(3s+2)w,\qquad K=256(n+1)+1.
$$
The number of oracle replies is at most
$$
 (2L+1)(1+L+KL)+1+L.
$$
Initialization and each single update use at most $1+L+KL$ replies each. Final extraction uses at most $1+L$. Between updates, the persistent payload fits in $1+2L(n+2+KL)+KL$ bits, apart from the address cursor. Every query uses the fixed binary format in Section 5. Its answer is the truth value of an explicit existential-universal Boolean predicate. The proof takes no promise on answers, no hypothesis on circuit complexity and no realizability assumption.

**Theorem 2 (machine implementation, paper proof).** For $s\ge n\ge 1$, the same query bound holds with one fixed $\Sigma_2^p$-complete decision oracle, with query lengths, workspace, initialization, worst-case update and finalization polynomial in $n+s$. Ordinary time is $N\,\mathrm{poly}(n+s)$. This includes the cost of constructing the queries. The machine has a pausable one-way input, a two-way work tape and a query interface. Only the oracle's computation is excluded.

**Encoding.** The first two $w$-bit unsigned fields give gate count and output index. Each of $s$ slots has three fields of width $w$ for tag and two incoming wires. Fields are little-endian. Wires start with constants 0 and 1 followed by the input bits from least significant to most significant. Tags 0, 1 and 2 mean AND, OR and NOT. An active gate sees only earlier wires. NOT uses a zero second field. Inactive slots are zero. The output must be available. Arbitrary fanout is allowed. These conventions give a representation of any circuit in the stated basis by topological ordering and padding. Lean defines the circuit model directly by these legal arrays and verifies packing followed by parsing for all of them.

The finite proof works more generally for arbitrary predicates of validity and evaluation on $L$-bit codes. The machine bound for a general class additionally requires uniform polynomial-time validity and evaluation. This distinction matters, since the finite theorem does not restrict the cost of an arbitrary function.

# 2. Certifying small fibers simultaneously

**Lemma 3 (total gap test).** Let $S_x$ be subsets of the $L$-bit words, one for each address $x$. There is a two-block test Small with these guarantees for $M>0$.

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

# 3. Constructing a panel

Let $V$ be the set of valid descriptions agreeing with the stored mistakes. A live query tests whether any such code exists. For nonempty $V$ write $m=|V|$. Apply Small to the constant family $S_x=V$, overriding it to true above $2^L$. Start a bisection with false endpoint 1 and true endpoint $2^L+1$. Replace the endpoint having the midpoint's answer. After $L$ decisions the endpoints are consecutive $U,U+1$, and
$$m\le U,\qquad 15U<16m.$$
The first inequality follows from the true upper endpoint or the universe bound. The second follows from the false lower endpoint. No monotonicity in the gap is required.

**Lemma 4 (integer sampling).** Write $q=128(n+1)$ and $K=2q+1$. Some ordered list of $K$ elements of $V$, with repetitions allowed, has at most $9m/16$ dissenters from its majority at every address.

**Proof.** Consider the at most $2^{n+1}$ pairs $(x,b)$ for which at most $7m/16$ codes output $b$ at $x$. For one such pair assign weight 9 to a code outputting $b$ and 7 to each other code. The weight sum is at most $63m/8$. Assign to a list the product of its weights. The sum over lists is at most $(63m/8)^K$ by distributivity. A list giving the pair a majority has weight at least $9\cdot63^q$. Since $2\cdot63^{128}\le64^{128}$, we have
$$
 2^{n+1}63^K<8^K\cdot9\cdot63^q.
$$
The total weight over all selected pairs and lists is therefore below $m^K\cdot9\cdot63^q$. Some list gives none of the selected pairs a majority. Its majority always has population support greater than $7m/16$, which proves the claim. $\square$

For a candidate list let $S_x$ be the codes in $V$ dissenting from its majority at $x$. Use $M=\lceil3U/5\rceil$. A passing panel must have every entry in $V$ and pass Small on these fibers. Lemma 4 ensures existence because $9m/16\le15M/16$. Conversely every passing list has
$$
 |S_x|<M \quad\Longrightarrow\quad |S_x|<3U/5<16m/25,
$$
where the first step uses integrality. The panel bits join the existential block containing the hash family. Existence subject to any prescribed bits therefore uses the same two blocks. Ask if the next bit can be zero, taking one otherwise. After $KL$ decisions the reconstructed panel passes. At no point must a prover supply a unique witness.

# 4. Stream correctness and accounting

Initialize the log to empty and install a panel by a live test, bisection and panel extraction. On an agreement, keep the payload unchanged. On a mistake, append the address, observed label and old panel. Reinstall using all logged labels. A failed live test changes the payload to the absorbing empty state. A true code survives every filter. In the nonempty case the remaining space is exactly the old dissent set, since labels are binary. Two consecutive mistakes retaining nonempty spaces reduce their cardinality by a factor strictly below one half. From at most $2^L$ codes this permits at most $2L$ nonempty updates.

On a completed live run, find the first logged address at least $i$ in chronological order. Return the stored label on equality. If the address is larger, evaluate its old panel at $i$. If no such entry exists, evaluate the current panel. This decoder equals the original stream because every interval used one panel and all exceptions were logged. The implementation stores entries newest first and recursively discards later updates.

A live space alone cannot establish success. The three allowed tables 1000, 0100 and 0010 predict 0000 by majority with no mistakes, although 0000 is absent. The final query guesses a valid code and universally compares its evaluation to the decoder. On success, recover the code with $L$ additional decisions. This makes the search exact even on negative tables.

Each installation costs either one reply on emptiness or $1+L+KL$ replies on success. There are at most $2L+1$ successful installations. A failed one costs one more and then finalization needs no replies. Otherwise finalization costs at most $1+L$. This proves the aggregate bound. For realizable targets the same argument gives an improper equivalence learner with at most $2L+1$ equivalence queries. Each counterexample triggers a nonempty update irrespective of order. The theorem \texttt{Sparse.equivalenceLearning} formalizes this corollary. The teacher sees the previous log and the new panel and can return any disagreement. Its address determines the label by Boolean complementation. If the teacher certifies equivalence, the learner returns the panel. For $k$ equivalence queries the binary reply count is exactly $k(1+L+KL)$. The proof uses only survival and shrinkage, so it needs no stream ordering.

# 5. Binary interface and proof scope

For fixed parameters let $E=n+2+KL$ be the bits per optional event, including a presence flag. The state uses a live flag, $2L$ event slots and one current panel. A request has room for the extra mistake just before an emptying check. Its fixed width is
$$
 P=2+(2L+1)E+(L+2)+KL+2KL+2L.
$$
These fields hold a tag, log, threshold, panel, panel mask and values, and code mask and values. Unused fields are padded. Masks preserve the set of unfixed positions even if a list is reordered. The current input cursor and bookkeeping cost counter are external to the payload.

Set $b=(L+1)t+2$. All queried thresholds satisfy $M\le 2^L+1$, hence $B\le 2^b$. Decode each $b$-bit coefficient by reduction modulo $B$. Every residue has a preimage. For all four query types the reply equals
$$
 \exists p\in\{0,1\}^{F}\ \forall y\in\{0,1\}^{J}:\quad R(n,s,\mathrm{packet},p,y),
$$
where $F=L+KL+b(tL)r$ and $J=n+L+Lt+Ltr$. The extra $L$ bits in the universal block support the empty-fiber test. Live and final queries use the code field. The panel query uses the panel and hash fields. The count query uses just the hash fields. Unused challenges are ignored. The code in the repository gives the full verifier including all threshold branches.

**Formal boundary.** The Lean theorems \texttt{Sparse.binaryMCSP} and \texttt{Sparse.localResources} establish Theorem 1. The sequential driver and a decision tree have equal results and reply counts. Every reached request obeys the size restrictions. The verification instantiates the binary predicate; it does not postulate an accurate counting oracle. The reference truth function quantifies over both finite blocks. Its direct enumeration is not the fast implementation. Lean models a table of exactly the stated length and treats its index as the external cursor.

## 5.1. A fixed language of quantified formulas

**Proposition 5 (Lean).** The same search and reply bound hold with one total decision language over finite binary strings. Its inputs encode a negated CNF under two quantifier blocks. On the generated instances each clause has at most five literals. This finite statement gives no polynomial bound in $n+s$ on the cost of producing the instances.

Use the deterministic machine semantics of \href{https://github.com/khanukov/p-np2/tree/88f8c84eb0026a2f991640a7cc45c337ee2251c0/pnp3/Complexity/Uniform/V1}{Uniform V1} with $q$ control states, absorbing verdicts, alphabet consisting of two bits and a blank, and a clamped tape. On an input of $m$ bits and budget $B$ take $W=m+B+1$ cells. Each row records one bit per state, one per head position, and three per cell. Write $R=q+4W$. To fix any bit, impose a guarded assignment $d=f(v)$ for a unary Boolean map $f$. For each possible source bit $b$ write the clause expressing that if every guard bit is set and $v=b$, then $d=f(b)$. Each clause has at most three guard literals and two data literals. Constants use a dummy source.

The initial row uses unguarded assignments. Every subsequent row has $3qW$ possible triggers indexed by the old state, head position and scanned symbol. For each trigger impose a guarded assignment for every bit of the next row. These specify the new state and head, overwrite the scanned cell, and copy all other cells. By induction every legal row equals the true row. Conversely the actual run satisfies every assignment. Thus the input determines a unique legal tableau, including all false bits. A unit clause sets the final acceptance bit. Setting it to zero includes timeouts. Absorption identifies acceptance at the deadline with acceptance by the deadline.

Prepend $k$ public bits to the guess $p$ and challenge $y$, then pin the public input by $k$ unit clauses. Including input variables, the counts of variables and clauses are
$$
 V=m+(B+1)R,\qquad D=k+2R+B(3qW)(2R)+1.
$$
Let $C_0$ be this CNF with final acceptance bit zero. The oracle decides
$$
  \exists p\;\forall u,y,z\;\neg C_0(u,p,y,z),
$$
where $u$ is the public input copy and $z$ the tableau. Incorrect copies and illegal tableaux cannot witness failure. The four block lengths, list lengths and literal indices are unary with a zero terminator. Each sign takes one bit. Malformed encodings give false. The verified length bound is $V+4+(D+1)+D(6+5(V+1))$. With the acceptance bit set to one, ordinary satisfiability instead expresses existence of an accepting extension.

For a packet the public bits encode $n,s$ in unary followed by the packet. In the unconditional instantiation, a separate machine for each parameter pair stores an input counter and an entire $m$-bit buffer in its control. On the blank after the input its transition table selects the value of the finite predicate. This costs $2+(m+1)2^m$ states and $m+1$ steps. The theorem \texttt{Sparse.fixedOracleMCSP} applies this construction to every actual packet. The exponential state count explains why this theorem alone does not establish Theorem 2.

## 5.2. Efficient implementation

**Proof of Theorem 2.** Encode $n,s$ in unary or hardwire them into the query's verifier circuit. Parse bounded fields, rejecting malformed lengths. Decode the bit blocks by slicing and modular reduction. Validity and evaluation scan the slots and a list of available wire values. Checking a code against the log takes at most $2L+1$ evaluations in addition to validity. A vote evaluates $K$ codes. For Small, each of the $r+1$ blocks has $t$ words, and hashing uses at most $Lt$ modular additions per hash and block. Bit lengths for powers, sums and residues are polynomial by the displayed bounds. All verifier loops have polynomial extent. Bisection, prefix fixing, copying lists, and the final scan for an interval have polynomial cost per input bit or endpoint. The bit order for a panel may be any explicit traversal of its rectangular index set. An online implementation stores the current payload, materializing the next query only when required.

Use one finite control for these loops on the unary parameters and packet, with a fixed polynomial clock. In Section 5.1, $q$ is now constant and $m,B$ are polynomial in $n+s$. Enumerating rows, triggers, coordinates and unary indices uses polynomial time and space. The language belongs to $\Sigma_2^p$ by the explicit unary bounds and direct clause checking. Applying the same construction to any polynomial-time matrix with two polynomially bounded bit blocks gives hardness under polynomial-time many-one reductions. Use fixed block lengths by padding. Each logical question produces one quantified formula query. Simulate each compact computation by polynomially many sweeps on a single work tape and pause input while doing so. Check an end marker immediately after $N$ bits if length validation is required. This proves Theorem 2. Lean verifies the bounded tableau and length bound. A single efficient packet verifier, construction time, completeness in a machine cost model and the driver simulation remain paper arguments. $\square$

# 6. Conditional time consequence

Let $a=\lceil\sqrt n\rceil$, $s=2^a$ (handle finitely many cases with $s<n$ by the same encoding). Suppose the fixed oracle language has a uniform deterministic solver in time $2^{o((\log_2 u)^2)}$ on length $u$. Both the number and maximum length of calls are $2^{O(a)}$. Taking a maximum over shorter lengths preserves the bound $2^{o(n)}$ by separating the finitely many lengths below any fixed cutoff. Simulating each solver independently with polynomial overhead and multiplying by the call count still costs $2^{o(n)}$. Ordinary work costs $N2^{O(a)}$.

For an initially blank work tape and separate one-way input with no length advice, copy the input on one track. Maintain a binary length counter beside the advancing head on another track, shifting it one cell per bit in logarithmic time. Check the resulting length is a power of two and recover $n$. Return left carrying the parameters. During replay keep the compact ordinary workspace anchored at the current symbol on separate tracks. Move that workspace one cell right after each symbol by a right-to-left copy and a return sweep. During solver calls freeze the anchor, preserve ordinary tracks and use fresh tracks to its right with a marked high-water position. Encode simulated two-way tapes by folding at their origins. Standard sweeps through at most polynomially many visited cells per simulated step, followed by clearing to the marked boundary and returning, cost polynomial in query length plus solver time. The input track is never altered. This proves the same time bound for this specific one-work-tape model with unrestricted space. A single tape initially containing the input also suffices by first counting on a separate track. This extension loses the compact space bound.

We now reduce this solver assumption to a SAT time bound. If SAT takes $2^{O((\log u)^\alpha)}$ time for fixed $1\le\alpha<\sqrt2$, guess the existential assignment and decide the remaining universal condition by negating SAT on the negated matrix with that assignment fixed. For the language above, the inner SAT instance is the bad-run CNF with unit clauses fixing the guess. Fix a rational $\beta$ with $\alpha<\beta<\sqrt2$. The resulting nondeterministic computation has a uniform clock $T=2^{O((\log u)^\beta)}$. The Cook--Levin tableau has construction time and length polynomial in $T$. Applying the SAT solver to it costs $2^{O((\log u)^{\beta^2})}$, sufficient for the premise above. Consequently a lower bound excluding time $N2^{n^{2/3}}$ in the specified model would rule out all these SAT algorithms. No such lower bound is established here. The strict endpoint matters.

**Formal scope of the SAT argument.** For the Section 5.1 language, fixing $p$ adds one unit clause per guess bit to the bad-run CNF. Lean proves that the query is true exactly when some such CNF is unsatisfiable. The outer SAT reduction takes a bounded machine for this inner test as an explicit premise. Its proof covers the logical equivalence and clause count. Implementing that test from a SAT solver, bounding construction and simulation costs and substituting the exponents remain outside the formal result.

# 7. Prior work and interpretation

The proof combines halving, Sipser-style isolation and approximate counting. The modular calculation and the integer weight argument are included to make every counting step explicit. A separate Lean development, [CSLib Frontier, Approximate Counting](https://www.cslib.io/cslib-frontier/CslibFrontier/Probability/ApproximateCounting.html), formalizes a probabilistic Stockmeyer estimator. Our test instead gives a total binary predicate with a simultaneous guarantee over a family of fibers. No priority claim is made for hashing or for the general idea of a finite verification.

Bshouty et al. study realizable learning via equivalence queries using randomized NP assistance or deterministic third-level assistance. Our panel construction places the supplied bits and an isolation certificate in one existential block. Streaming adds an independent issue because a negative table may still agree with a sequence of predictors. The final check resolves it.

McKay, Murray and Williams (MMW), Algorithm 1, split the stream into blocks of length about $s\log s$. Each merge replaces a prefix description by one consistent with that prefix and the next block. Thus the scheduled number of merges is of order $N/(s\log s)$ when blocks fit, rounding up and padding the last block as needed. Even a second-level query can request a consistent extension by guessing a code and universally checking addresses, with prefix search for output. The distinction here is the number of expensive phases. MMW have tighter space and query length and treat oracle circuits. Our decision count is advantageous when $nL^2=o(N/(s\log s))$, including the specialization above. It gives no general speedup in ordinary work. The comparison is to a particular algorithm, with no lower bound on alternatives.

**References**

1. N. Littlestone (1988). Learning Quickly When Irrelevant Attributes Abound. Machine Learning 2, 285–318.
2. N. H. Bshouty et al. [Oracles and Queries That Are Sufficient for Exact Learning](https://www.cs.upc.edu/~gavalda/papers/OraclesAndQueries.pdf). JCSS 52 (1996).
3. L. Stockmeyer. On Approximation Algorithms for #P. SIAM J. Comput. 14 (1985), 849–861.
4. S. Goldwasser and M. Sipser. Private Coins versus Public Coins in Interactive Proof Systems. STOC 1986.
5. D. M. McKay, C. D. Murray and R. R. Williams. [Weak Lower Bounds on Resource-Bounded Compression Imply Strong Separations of Complexity Classes](https://doi.org/10.1145/3313276.3316396). STOC 2019, Theorems 1.2 and 4.1.
6. M. Cheraghchi, S. Hirahara, D. Myrisiotis and Y. Yoshida. [One-Tape Turing Machine and Branching Program Lower Bounds for MCSP](https://doi.org/10.4230/LIPIcs.STACS.2021.23). STACS 2021. See also [ECCC revision](https://eccc.weizmann.ac.il/report/2020/103/revision/1/), Lemmas 9 and 16.
7. M. Sipser. A Complexity Theoretic Approach to Randomness. STOC 1983, 330–335.

**Provenance and limitations.** Dmitry Khanukov coordinated the original MCSP-136 research. AI assistance was used to modify the proof, develop Lean files, test and draft the text. The source and audit are available in the [project repository](https://github.com/khanukov/mcsp136). This is a research draft for author approval and independent review. The conditional simulation is a paper argument. No separation of complexity classes is claimed.
