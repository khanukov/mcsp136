---
title: "One-pass circuit search with few second-level oracle calls"
subtitle: "MCSP-136 • Modular isolation and a verified query compiler"
author: "Dmitry Khanukov"
subject: "MCSP-136, research preprint, version 0.4.1, CC BY 4.0"
keywords: [MCSP, circuit complexity, exact learning, streaming algorithms, Lean 4]
date: "14 December 2026 • Preprint 0.4.1 • [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)"
papersize: a4
geometry: margin=24mm
header-includes:
  - '\setlength{\emergencystretch}{2em}'
  - '\clubpenalty=10000'
  - '\widowpenalty=10000'
fontsize: 11pt
colorlinks: true
---

**Abstract.** A stream of $2^n$ bits specifies a Boolean function. We seek a circuit of size at most $s$ for the entire stream, allowing a negative answer. For $L$-bit circuit descriptions a deterministic one-pass algorithm needs at most $2L$ successful mistake updates and $O((n+1)L^2)$ one-bit replies from a fixed second-level oracle. Modular subset sums certify simultaneous bounds on dissent at every address. We compile each adaptive question into a short program with two quantified bit blocks. Lean 4 verifies the search, including rejection, the compiler, a polynomial bound on total communication and a single bounded word machine for the oracle matrix. The machine reads one query bit per transition. The cost of simulating word operations on tapes and the uniform implementation of the streaming client are analyzed on paper. We also give a conditional implication for SAT and identify its verified arithmetic. This companion to MCSP-135 studies a different certificate for the same asymptotic search bound.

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
Initialization and each single update use at most $1+L+KL$ replies each. Final extraction uses at most $1+L$. Between updates, the persistent payload fits in $1+2L(n+2+KL)+KL$ bits, apart from the address cursor. Each request in this version uses the fixed-width fields of Section 5. Its reply is the exact truth value of an explicit existential-universal predicate, including in the gap of its counting test. The theorem requires neither a complexity hypothesis nor a promise that the table is realizable.

**Theorem 1A (compiled search, Lean).** The same result, reply bound $Q$ and persistent payload bound $S$ hold for a single language of finite bit strings, independent of $n,s$. Let $A$ be the per-query bound in Section 5.2. The sum of the lengths of all questions on the actual path is at most $QA$, and
$$
  \exists e\in\mathbb N\ \forall n,s\qquad Q+A+QA+S\le(n+s+2)^e.
$$
On any $u$-bit query the language quantifies an existential and a universal block of $u$ bits each. Its matrix takes exactly $u$ transitions on a fixed word stack machine. After $i$ transitions the stack has depth at most $i$, vectors have length at most $i$ and numerical entries are below $2^{i+1}$. The streaming client detects any table length different from $2^n$. These statements concern word transitions, bit lengths and oracle replies.

**Theorem 2 (machine implementation, paper proof).** For $s\ge n\ge 1$, the same query bound holds with one fixed $\Sigma_2^p$-complete decision oracle, with query lengths, client workspace, initialization, worst-case update and finalization polynomial in $n+s$. Ordinary time is $N\,\mathrm{poly}(n+s)$. This includes the cost of constructing the queries. The machine has a pausable one-way input, a two-way work tape and a query interface. Only the oracle's computation is excluded.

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

**Formal boundary.** The Lean theorems \texttt{Sparse.binaryMCSP} and \texttt{Sparse.localResources} establish Theorem 1. The sequential driver and a decision tree have equal results and reply counts. Every reached request obeys the size restrictions. The reference truth function quantifies over both finite blocks. Direct enumeration would be expensive. Section 5.2 compiles the same logical requests directly, without first serializing this intermediate packet.

## 5.1. A tableau for bounded computations

**Proposition 5 (Lean).** As an alternative to the direct compiler, the same search and reply bound hold with one total decision language over finite binary strings. Its inputs encode a negated CNF under two quantifier blocks. On the generated instances each clause has at most five literals. This finite statement gives no polynomial bound in $n+s$ on the cost of producing the instances.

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

For a packet the public bits encode $n,s$ in unary followed by the packet. In this alternative construction, a separate machine for each parameter pair stores an input counter and an entire $m$-bit buffer in its control. On the blank after the input its transition table selects the value of the finite predicate. This costs $2+(m+1)2^m$ states and $m+1$ steps. The theorem \texttt{Sparse.fixedOracleMCSP} applies this construction to every actual packet. The exponential state count explains why this theorem alone does not establish Theorem 2.

## 5.2. Direct compilation and a fixed verifier

**Proof of Theorem 1A.** A query starts with a one bit. It gives $F,J$, an instruction count $h$, then $h$ instruction numbers. Each integer $i$ is written as $i$ ones and a zero. The reader counts the ones in the current field. After the header, each terminating zero executes the next instruction. A missing field, a wrong tag or any extra input after the declared instructions causes rejection. Only a final singleton stack holding the Boolean true accepts. The two quantified strings are padded to the query length. Only the first $F$ and $J$ bits are accessible. Every pair of shorter assignments extends to padded strings independently.

The stack stores bits, unsigned integers and bit vectors. Instructions 0 through 18 supply constants, Boolean operations, comparison, conversion, increment, addition, remainder, list operations, a conditional selection and a gate update. Instruction $19+i$ reads bit $i$ of the concatenated active blocks. Out-of-range reads give false. Underflow clears the stack. Projection to a wrong type gives false, zero or the empty vector, respectively. A zero divisor returns the dividend. A gate update reads two earlier wires by index and appends one result to the vector if the gate is active. All operations are total. One step pushes at most one cell, extends a vector by at most one bit, and increases the maximum necessary integer width by at most one relative to the current width bound. This follows for addition by the carry bound, for remainder by comparison with the dividend and for vector conversion by its length. The sum of the active counters is at most the length read. The Lean results \texttt{readerBound} and \texttt{quantifiedMachine} apply even to malformed words.

The client constructs a Boolean expression with the actual request data as constants and the two quantified blocks as inputs. Emit its tree in postorder. By induction, execution leaves the value on top of the original stack. There are four cases in the compiler.

1. **Live.** Check the guessed circuit and evaluate it on every logged address. A gate update takes the preceding wire vector as a single operand. This prevents the expression for the preceding gates from being copied twice at each step.
2. **Count.** Use the threshold test of Section 3. For each hash, sum the raw $b$-bit coefficients at selected positions, then take a single remainder. Reduction modulo $B$ commutes with summation, and $b+1$ bits suffice for the modulus. The cases $M=0,1$ and the override above $2^L$ are explicit.
3. **Panel.** Check the prescribed bits and all $K$ entries. Substitute the dissent predicate for membership in the gap test. Use a separate competitor for each hash, with the same challenge address and the same panel throughout.
4. **Final.** Check the prescribed code bits, legality and agreement with the decoder at the challenge address. Nested conditional selections implement the newest-first log scan.

The theorem \texttt{programSpec} identifies the expression with the original matrix on every assignment for each bounded request. In particular the legality check is part of the expression. For the program size let $H$ be the explicit upper bound \texttt{budget} in \texttt{MatrixProgram.lean}. Writing $x=n+s+2$, we have $L,t=O(x^2)$, $r,b=O(x^4)$ and $K=O(x)$. A net costs $O(x^2)$ instructions. One membership check including possible dissent costs $O(x^4)$. The powered test uses $O((r+1)t)$ such checks and $O(rLt(b+1))$ instructions for the hashes and comparisons. The log decoder uses $O((L+1)(Kx^2+n))$. Thus $H=O(x^{12})$ suffices. These coarse powers illustrate the growth. Lean proves polynomial boundedness directly by closure under addition and multiplication, without optimizing the degree.

Write $D=F+J$. Each instruction number is below $19+D$. Including the tag and all terminators gives
$$
 A=1+(D+2)+(H+1)+H(19+D).
$$
Exact agreement at a reached node forces the same next branch. Induction transfers the result and count, proves the length limit at each reached node and bounds total traffic. The outer stream is a left fold on the input bits. Its cursor saturates at $2^n+1$. At end of input an outer failure indicates a wrong length, distinct from a completed run returning NONE. For the correct length the fold equals the indexed driver. The results are \texttt{shortOracleMCSP}, \texttt{stackLocal}, \texttt{streamExact} and \texttt{lengthError}. $\square$

## 5.3. Simulation and completeness

**Proof of Theorem 2.** For membership in $\Sigma_2^p$, the two blocks have linear length. The deterministic matrix on $u$ bits uses $O((u+1)^2)$ bits for its stack and counters. A fixed machine simulates each transition by polynomially many scans. It can copy or select a vector, compare integers and perform binary addition directly. For nonzero remainder, scan the dividend from the most significant bit, doubling the running residue and adding the next bit, then subtract the divisor once if necessary. Prefix residues stay below the divisor. This gives polynomial time also on malformed inputs.

For hardness start with any uniform polynomial-time matrix on a public word and two polynomially bounded blocks, padded to fixed lengths. Use Section 5.1 with a constant number of states and a polynomial clock. Rearrange the inputs so the single challenge block supplies $u,y,z$ and the guess block supplies $p$. Compile $\neg C_0$ with a disjunction of signed tests per clause, a conjunction over clauses and one negation. Each literal uses at most three instructions and its disjunction step one more. A width-five clause therefore takes at most 21 instructions including the false initializer. With $D_0$ clauses, the whole expression uses at most $2+22D_0$ instructions. The theorem \texttt{uniformToStack} proves equivalence and a serialized length bound for every matrix in the Uniform V1 model. Enumerating the tableau rows, triggers and indices, then emitting these instructions, takes polynomial time. This establishes many-one hardness on the same language used for search.

For the client, use arrays for codes and masks, and bounded counters for bisection and prefix selection. At most $2L+1$ event slots are needed even while testing an update. A vote needs $K$ evaluations of a size-$s$ net. Input addresses, tuple coordinates and argument projections are generated by bounded index loops. Compute $B$ by $t$ multiplications with polynomial bit lengths. Generate the tree of Section 5.2 by these loops, count its instructions and write the header and postorder code. This takes polynomial time and space per question. The number of questions at any single update is polynomial. One may simulate the arrays by sweeps of a work tape, pausing the input while processing one bit. The cursor and final end check take polynomial time per bit. The resulting ordinary cost is $N\,\mathrm{poly}(n+s)$. This argument concerns a uniform implementation. The Lean bounds on communication and verifier transitions do not measure the tape cost of constructing or running the program. $\square$

# 6. Conditional time consequence

Let $h=\lceil\sqrt n\rceil$, $s=2^h$ (handle finitely many cases with $s<n$ by the same encoding). Suppose the fixed oracle language has a uniform deterministic solver in time $2^{o((\log_2 u)^2)}$ on length $u$. Both the number and maximum length of calls are $2^{O(h)}$. Taking a maximum over shorter lengths preserves the bound $2^{o(n)}$ by separating the finitely many lengths below any fixed cutoff. Simulating each solver independently with polynomial overhead and multiplying by the call count still costs $2^{o(n)}$. Ordinary work costs $N2^{O(h)}$.

For an initially blank work tape and separate one-way input with no length advice, copy the input on one track. Maintain a binary length counter beside the advancing head on another track, shifting it one cell per bit in logarithmic time. Check the resulting length is a power of two and recover $n$. Return left carrying the parameters. During replay keep the compact ordinary workspace anchored at the current symbol on separate tracks. Move that workspace one cell right after each symbol by a right-to-left copy and a return sweep. During solver calls freeze the anchor, preserve ordinary tracks and use fresh tracks to its right with a marked high-water position. Encode simulated two-way tapes by folding at their origins. Standard sweeps through at most polynomially many visited cells per simulated step, followed by clearing to the marked boundary and returning, cost polynomial in query length plus solver time. The input track is never altered. This proves the same time bound for this specific one-work-tape model with unrestricted space. A single tape initially containing the input also suffices by first counting on a separate track. This extension loses the compact space bound.

**Conditional corollary.** Suppose SAT has a deterministic uniform algorithm taking $2^{O((\log u)^\alpha)}$ time for fixed $1\le\alpha<\sqrt{2}$. Then at this threshold the search can be performed deterministically in time $N2^{n^{2/3}}$ for all sufficiently large $n$, in the stated model with unrestricted workspace.

**Argument.** Fix a rational $\beta=a/b$ with $\alpha<\beta<\sqrt2$. Guess the first padded block. A violating second block is an NP witness, since the reader for the matrix has a polynomial tape simulation. Construct the accepting tableau of Section 5.1 for this violation test, fixing the public input and the guess. Negate the answer of the SAT solver on that polynomial-size CNF. This gives a deterministic test of a proposed guess, with a uniform clock $2^{O((\log u)^\beta)}$. One can round the logarithm up and take an integer $b$-th root of its $a$-th power to specify a constructible upper clock.

The remaining existential choice of the guess now reduces to SAT by a second accepting tableau for the deterministic test, leaving the guess free. Both the construction time and the length are polynomial in the inner clock, hence bounded by a function $T(u)=2^{O((\log u)^\beta)}$. Choose a nondecreasing bound $U(v)=2^{O((\log v)^\beta)}$ covering a SAT call of any length up to $v$ and the polynomial overheads. Enlarge the two bounds to cover small lengths and the cost of writing the formulas as well. The resulting cost per query is bounded by $U(T(u))=2^{O((\log u)^{\beta^2})}$. Since $\beta^2<2$, the simulation above applies and $O(\sqrt n)<n^{2/3}$ eventually. An exclusion of this search time would therefore rule out all these SAT algorithms. We prove no such exclusion. $\square$

**Verified arithmetic.** Let $\ell(u)=1+\lfloor\log_2 u\rfloor$ for $u>0$ and $\ell(0)=1$. In Lean a clock of type $(a,b)$ satisfies $\ell(T(u))^b\le C\ell(u)^a$ at every length for one constant $C$. Composition multiplies exponents. For any such $T,U$, any $e$ and positive $b$ with $a^2<2b^2$, \texttt{twoClockBound} proves that eventually, uniformly over tables, some integer $r$ with $r^3\le n^2$ satisfies
$$
 N(n+s+2)^e+\sum_{w\ \mathrm{queried}}U(T(|w|))\le N2^r.
$$
The sum includes repetitions along the actual adaptive path. The arithmetic needs no monotonicity. The proof bounds all the shorter lengths at once. For any fixed power, the logarithm of that power of the total query cost is $o(n)$, since the input lengths have logarithm $O(\sqrt n)$ and $a^2/b^2<2$. The separate result \texttt{planTime} formalizes this bound in integer form. The file \texttt{TwoSAT.lean} verifies the inner logical reduction for a negated CNF and the outer tableau given a bounded test. Realizing these clocks from a SAT algorithm and costing the tape simulations are paper arguments.

# 7. Prior work and interpretation

The proof combines halving, Sipser-style isolation and approximate counting. The modular calculation and the integer weight argument are included to make every counting step explicit. A separate Lean development, [CSLib Frontier, Approximate Counting](https://www.cslib.io/cslib-frontier/CslibFrontier/Probability/ApproximateCounting.html), formalizes a probabilistic Stockmeyer estimator. Our test instead gives a total binary predicate with a simultaneous guarantee over a family of fibers. No priority claim is made for hashing or for the general idea of a finite verification.

Bshouty et al. study realizable learning via equivalence queries using randomized NP assistance or deterministic third-level assistance. Shaltiel and Umans derive deterministic NP-assisted learning under a circuit hardness assumption. Our panel construction places the supplied bits and an isolation certificate in one existential block. Streaming adds an independent issue because a negative table may still agree with a sequence of predictors. The final check resolves it.

McKay, Murray and Williams (MMW), Algorithm 1, split the stream into blocks of length about $s\log s$. Each merge replaces a prefix description by one consistent with that prefix and the next block. Thus the scheduled number of merges is of order $N/(s\log s)$ when blocks fit, rounding up and padding the last block as needed. Even a second-level query can request a consistent extension by guessing a code and universally checking addresses, with prefix search for output. The distinction here is the number of expensive phases. MMW have tighter space and query length and treat oracle circuits. Our decision count is advantageous when $nL^2=o(N/(s\log s))$, including the specialization above. It gives no general speedup in ordinary work. The comparison is to a particular algorithm, with no lower bound on alternatives.

**Overlap within the project.** [MCSP-135, version 0.3.0](https://github.com/khanukov/mcsp135/tree/cfea631fa8d1915dbd66a4690eb8c3dd9789b9af) already gives deterministic one-pass search with $O(nL^2)$ second-level decisions for $s\ge n\ge1$. It minimizes the range of a binary matrix hash on powered dissent sets. The present route estimates the surviving population with a total gap test and then uses modular isolation to certify a $16/25$ shrink factor. This yields the $2L$ nonempty-update bound in our encoding. Length conventions differ. We make no claim of a new asymptotic bound over MCSP-135. The verified compiler and the use of one bounded reader for all inputs are central to this companion.

[MCSP-138, version 0.3.0](https://github.com/khanukov/mcsp138/tree/7b6f5514df04e518fbc7a5056f1b5394cb3c1c60) keeps a single prefix-consistent circuit. It obtains $O(L^2)$ third-level decisions deterministically and expected $O(L^2)$ second-level decisions with randomization. Our predictor may be outside the target class. Its final successful output is a legal circuit.

**References**

1. N. Littlestone (1988). Learning Quickly When Irrelevant Attributes Abound. Machine Learning 2, 285–318.
2. N. H. Bshouty et al. [Oracles and Queries That Are Sufficient for Exact Learning](https://www.cs.upc.edu/~gavalda/papers/OraclesAndQueries.pdf). JCSS 52 (1996).
3. L. Stockmeyer. On Approximation Algorithms for #P. SIAM J. Comput. 14 (1985), 849–861.
4. S. Goldwasser and M. Sipser. Private Coins versus Public Coins in Interactive Proof Systems. STOC 1986.
5. D. M. McKay, C. D. Murray and R. R. Williams. [Weak Lower Bounds on Resource-Bounded Compression Imply Strong Separations of Complexity Classes](https://doi.org/10.1145/3313276.3316396). STOC 2019, Theorems 1.2 and 4.1.
6. M. Cheraghchi, S. Hirahara, D. Myrisiotis and Y. Yoshida. [One-Tape Turing Machine and Branching Program Lower Bounds for MCSP](https://doi.org/10.4230/LIPIcs.STACS.2021.23). STACS 2021. See also [ECCC revision](https://eccc.weizmann.ac.il/report/2020/103/revision/1/), Lemmas 9 and 16.
7. M. Sipser. A Complexity Theoretic Approach to Randomness. STOC 1983, 330–335.
8. R. Shaltiel and C. Umans. [Pseudorandomness for Approximate Counting and Sampling](https://doi.org/10.1007/s00037-007-0218-9). Computational Complexity 15 (2006), 298–341.

**Author and AI disclosure.** Dmitry Khanukov is the sole author. He used OpenAI GPT-6.3 Astra for proof development, Lean 4 formalization, test design and manuscript preparation. The author takes responsibility for the work. This preprint has not been peer reviewed.

**Availability and licensing.** The [project repository](https://github.com/khanukov/mcsp136) contains the proof, verification log and a map of the machine-checked results. © 2026 Dmitry Khanukov. The preprint and documentation are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The original code is distributed under the MIT License. The two Uniform V1 modules from the upstream project retain their Apache 2.0 license.
