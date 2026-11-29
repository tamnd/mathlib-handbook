---
title: Certificates for matrix literals and determinants
kind: theory
modules:
  - Mathlib.Tactic.Matrix.Cert
  - Mathlib.Tactic.Matrix.Parsing
  - Mathlib.Tactic.Matrix.Swaps
  - Mathlib.Tactic.Simproc.IsIndecomposable
  - Mathlib.Tactic.Determinant.Bird.Cert
  - Mathlib.Tactic.Determinant.Echelon.Cert
explains:
  E2: ["Mathlib.Tactic.Matrix.matchMatrixLit?", Mathlib.Tactic.Matrix.certifyRowsEq, Mathlib.Tactic.Matrix.certifyProductEq, Mathlib.Tactic.Matrix.certifyOfArray, Mathlib.Tactic.Matrix.permOfSwaps, Mathlib.Tactic.Matrix.mkSwapsLitQ, Mathlib.Tactic.Matrix.certifyPermSign, Mathlib.Tactic.Matrix.certifyPermEq, Mathlib.Tactic.Matrix.IsIndecomposable.SpansFrom, Mathlib.Tactic.Matrix.IsIndecomposable.isClosed, Mathlib.Tactic.Matrix.IsIndecomposable.packRows, Mathlib.Tactic.Matrix.IsIndecomposable.packedAdj, Mathlib.Tactic.Matrix.IsIndecomposable.decideStronglyConnected, Mathlib.Tactic.Determinant.certEntry, Mathlib.Tactic.Determinant.certSumFromStop, Mathlib.Tactic.Determinant.certSumFromStep, Mathlib.Tactic.Determinant.certIterStepEntry, Mathlib.Tactic.Determinant.certifyDiagProd]
  E1: auto
lower:
  "Mathlib.Tactic.Matrix.matchMatrixLit?": "the parser that reads a literal for the matrix tactics; it proves nothing and only feeds Mathlib.Tactic.Matrix.ofLists"
  Mathlib.Tactic.Matrix.certifyRowsEq: "a helper of Mathlib.Tactic.Matrix.certifyProductEq that proves two lists of rows equal entry by entry"
  Mathlib.Tactic.Matrix.certifyProductEq: "a proof builder whose mathematics is Mathlib.Tactic.Matrix.ofLists_mul"
  Mathlib.Tactic.Matrix.certifyOfArray: "a proof builder whose mathematics is Mathlib.Tactic.Matrix.toArray_ofLists"
  Mathlib.Tactic.Matrix.permOfSwaps: "the product of a list of Equiv.swap; its sign is Mathlib.Tactic.Matrix.intCast_sign_permOfSwaps"
  Mathlib.Tactic.Matrix.mkSwapsLitQ: "a helper that builds the argument of Mathlib.Tactic.Matrix.permOfSwaps"
  Mathlib.Tactic.Matrix.certifyPermSign: "a proof builder that applies Mathlib.Tactic.Matrix.intCast_sign_permOfSwaps"
  Mathlib.Tactic.Matrix.certifyPermEq: "a proof builder for the row arrangement Matrix.submatrix of a literal"
  Mathlib.Tactic.Matrix.IsIndecomposable.SpansFrom: "the hypothesis of Mathlib.Tactic.Matrix.IsIndecomposable.isIndecomposable_of_spansFrom"
  Mathlib.Tactic.Matrix.IsIndecomposable.isClosed: "the hypothesis of Mathlib.Tactic.Matrix.IsIndecomposable.not_isIndecomposable_of_isClosed"
  Mathlib.Tactic.Matrix.IsIndecomposable.packRows: "the bit encoding of a literal for Matrix.reduceIsIndecomposable; its property is Mathlib.Tactic.Matrix.IsIndecomposable.packedAdj_packRows_iff"
  Mathlib.Tactic.Matrix.IsIndecomposable.packedAdj: "the reading of the bit encoding Mathlib.Tactic.Matrix.IsIndecomposable.packRows"
  Mathlib.Tactic.Matrix.IsIndecomposable.decideStronglyConnected: "the search that finds the certificate for Matrix.reduceIsIndecomposable; the proof does not depend on it"
  Mathlib.Tactic.Determinant.certEntry: "a link of the certificate of BirdDet.birdDet that applies BirdDet.get_eq"
  Mathlib.Tactic.Determinant.certSumFromStop: "a link of the certificate of BirdDet.birdDet that applies BirdDet.sumFrom_stop"
  Mathlib.Tactic.Determinant.certSumFromStep: "a link of the certificate of BirdDet.birdDet that applies BirdDet.sumFrom_step"
  Mathlib.Tactic.Determinant.certIterStepEntry: "a link of the certificate of BirdDet.birdDet that unfolds one step BirdDet.stepEntry"
  Mathlib.Tactic.Determinant.certifyDiagProd: "a proof builder that evaluates Mathlib.Tactic.Determinant.diagProd by Mathlib.Tactic.Determinant.diagProd_add_one_cons"
families: []
requires: [V00]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Certificates for matrix literals and determinants

### Overview

Sections 7 and 8 of this chapter describe the tactics that compute with a concrete matrix: a product, a determinant, the indecomposability of a square matrix. Each of these tactics finds an answer by a program and then builds a proof that the kernel of Lean checks. This section gives the small results and the proof builders behind those proofs.

A program outside the logic computes some data: the rows of a product, a list of row swaps, a search tree in a graph. The data is a *certificate*. A lemma says that the data proves the claim when a simple condition holds. The kernel checks the condition by computation, and the lemma does the rest. The kernel never trusts the program.

The section has three parts. The first part is about literals: how a tactic reads a matrix, and how it proves that two lists of rows are equal. The second part is about permutations of rows, which an elimination needs for the sign of a determinant. The third part is about two certificates with a combinatorial content: the strong connectivity of a graph, which decides whether a matrix is indecomposable, and the chain of equations that evaluates the division-free determinant of Bird.

### Definitions

#### Literals

A tactic must first read the matrix. A literal `!![a, b; c, d]` is a nested term of vectors.

**Definition (Reading a literal).** The function `Mathlib.Tactic.Matrix.matchMatrixLit?` takes a term. If the term is a matrix literal indexed by `Fin m` and `Fin n`, it returns $m$, $n$, the type of the entries and the array of the rows of entries. By default it accepts only a closed literal, with no free variable.

The tactics then work with the form `Mathlib.Tactic.Matrix.ofLists m n rows` of Section 7, a matrix given by a list of rows.

**Definition (Equality of rows).** The function `Mathlib.Tactic.Matrix.certifyRowsEq` takes two lists of rows of entries and a procedure that proves an equation $a = b$ of two entries. It returns a proof that the two lists are equal, built from the equations of the entries by congruence.

**Definition (Certified product).** The function `Mathlib.Tactic.Matrix.certifyProductEq` proves $A \cdot B = U$ for literals $A$, $B$ and $U$. It takes the expanded product of $A$ and $B$, and it proves the expansion equal to $U$ with `Mathlib.Tactic.Matrix.certifyRowsEq`.

**Definition (Certified array).** The function `Mathlib.Tactic.Matrix.certifyOfArray` proves that `Matrix.toArray` of a literal is the array of its entries in row order. The algorithm of Bird works on this array.

#### Permutations of rows

**Definition (Product of swaps).** For a list $l = [(a_0, b_0), \dots, (a_{k-1}, b_{k-1})]$ of pairs, `Mathlib.Tactic.Matrix.permOfSwaps l` is the permutation

$$\sigma_l = \mathrm{swap}(a_0, b_0) \circ \mathrm{swap}(a_1, b_1) \circ \dots \circ \mathrm{swap}(a_{k-1}, b_{k-1}),$$

where $\mathrm{swap}(a, b)$ is the transposition `Equiv.swap a b` and the empty product is the identity.

An elimination with row swaps records each swap as a pair of row numbers. The permutation $\sigma_l$ is the product of all the swaps, and its sign enters the determinant.

**Definition (Swap literal).** The function `Mathlib.Tactic.Matrix.mkSwapsLitQ` turns an array of pairs of natural numbers, the output of an elimination, into a list literal of pairs in `Fin m`. This literal is the argument of `Mathlib.Tactic.Matrix.permOfSwaps` in a proof.

**Definition (Certified sign).** The function `Mathlib.Tactic.Matrix.certifyPermSign` takes the swap literal and its length $k$. It returns $(-1)^k$ and a proof that the sign of $\sigma_l$, cast to the ring, is $(-1)^k$.

**Definition (Certified arrangement).** The function `Mathlib.Tactic.Matrix.certifyPermEq` proves `A.submatrix σ id = Aσ`, where $A_\sigma$ is the matrix with row $i$ equal to row $\sigma(i)$ of $A$. The two sides are equal by definition, and the proof only expands the entries.

#### Graphs as bits

Let $M$ be an $n \times n$ matrix. Its graph has the vertices $0, \dots, n - 1$ and an edge $i \to j$ when $M_{ij} \ne 0$. The simproc `Matrix.reduceIsIndecomposable` of Section 7 decides whether this graph is strongly connected. It stores the graph, and sets of vertices, as natural numbers: bit $v$ of a number $s$ is $1$ when $v$ is in the set.

**Definition (Packed rows).** For a row $r = [r_0, \dots, r_{n-1}]$, let $\beta(r) = \sum_{j : r_j \ne 0} 2^j$. For a list of rows $r^{(0)}, r^{(1)}, \dots$, the number `Mathlib.Tactic.Matrix.IsIndecomposable.packRows n rows` is

$$P = \sum_{i} 2^{i n} \big(\beta(r^{(i)}) \bmod 2^n\big).$$

The reduction modulo $2^n$ drops the entries past column $n - 1$. So bit $i n + j$ of $P$ holds the entry $(i, j)$, for $j < n$.

**Definition (Packed adjacency).** For numbers $n$ and $P$, `Mathlib.Tactic.Matrix.IsIndecomposable.packedAdj n P i j` is bit $i n + j$ of $P$. It reads a packed number as a Boolean matrix.

**Definition (Spanning list).** Let $\mathrm{adj}$ be a Boolean matrix on `Fin n`, let $e$ be a list of pairs $(p, c)$ and let $\rho$ be a vertex. Start with the set $\{\rho\}$. For each pair $(p, c)$ of $e$ in order, add $c$ to the set if $p$ is in the set and $p \to c$ is an edge. Then `Mathlib.Tactic.Matrix.IsIndecomposable.SpansFrom adj e ρ` says that the final set is the set of all $n$ vertices, that is, the number $2^n - 1$.

The list $e$ holds the edges of a search tree. The check is one pass over the list.

**Definition (Closed set).** For a Boolean matrix $\mathrm{adj}$ and a number $s$, `Mathlib.Tactic.Matrix.IsIndecomposable.isClosed adj s` is true when no edge leaves the set $S$ of $s$: for each $i \in S$ and each $j$, either $j \in S$ or there is no edge $i \to j$.

**Definition (Search for a certificate).** The function `Mathlib.Tactic.Matrix.IsIndecomposable.decideStronglyConnected` takes a Boolean matrix. It runs a search by breadth from vertex $0$ along the edges. If the search misses a vertex, it returns the set that the search reached. Otherwise it runs the same search along the reversed edges. If that search misses a vertex, it returns the complement of the reached set. Otherwise it returns the two search trees as lists of edges.

#### Links of the determinant chain

Section 8 describes the algorithm `BirdDet.birdDet` and the certificates of the form $s = r$, where $r$ is the normal form of $s$ in the sense of `ring`. Four functions make the links for the parts of the algorithm. In each of them, $F_t$ is the matrix after $t$ steps.

**Definition (Entry link).** The function `Mathlib.Tactic.Determinant.certEntry i j` gives the certificate of the entry `BirdDet.get n A i j`, which is the entry $n i + j$ of the array, by `BirdDet.get_eq`. It keeps the results in a cache.

**Definition (Sum links).** The function `Mathlib.Tactic.Determinant.certSumFromStop lo f` gives the certificate $\sum_{lo \le k < n} f(k) = 0$ when $lo \ge n$, by `BirdDet.sumFrom_stop`. The function `Mathlib.Tactic.Determinant.certSumFromStep lo f` takes the certificates of $f(lo)$ and of the sum from $lo + 1$, and gives the certificate of the sum from $lo$, by `BirdDet.sumFrom_step`.

**Definition (Step link).** The function `Mathlib.Tactic.Determinant.certIterStepEntry t i j` gives the certificate of $(F_t)_{ij}$. For $t = 0$ it is the entry link. For $t + 1$ it unfolds one step to the formula of `BirdDet.stepEntry` and combines the certificates of the two sums. It keeps the results in a cache keyed by $(t, i, j)$, and it skips a product when one factor has the normal form $0$.

**Definition (Diagonal link).** The function `Mathlib.Tactic.Determinant.certifyDiagProd` takes a square literal with rows $r^{(0)}, \dots, r^{(m-1)}$. It returns the product $r^{(0)}_0 \cdot r^{(1)}_1 \cdots r^{(m-1)}_{m-1}$ and a proof that `Mathlib.Tactic.Determinant.diagProd 0 m rows` equals it.

### Theorems and proofs

#### Search trees and strong connectivity

**Lemma (Invariant of the spanning check).** Let $\mathrm{adj}$ be a Boolean matrix on `Fin n` and let $\rho$ be a vertex. If the spanning check of a list $e$ from $\rho$ holds, then each vertex $v$ is reachable from $\rho$ by a path of edges.

*Proof.* Let $S_0 = \{\rho\}$ and let $S_{t+1}$ be the set after the pair $t$ of $e$. The claim "each vertex of $S_t$ is reachable from $\rho$" holds for $t = 0$, by the empty path. If it holds for $S_t$ and the pair $(p, c)$ adds $c$, then $p \in S_t$ and $p \to c$ is an edge, so a path to $p$ followed by this edge reaches $c$. So the claim holds for the final set, which is the set of all vertices. $\square$

The theorem `Mathlib.Tactic.Matrix.IsIndecomposable.SpansFrom.reflTransGen` is this lemma. With a forward list from $\rho$ and a backward list for the reversed edges, each vertex $u$ reaches $\rho$ and $\rho$ reaches each vertex $v$. So the graph is strongly connected, and $M$ is indecomposable by `Matrix.isIndecomposable_iff_reflTransGen`. This is `Mathlib.Tactic.Matrix.IsIndecomposable.isIndecomposable_of_spansFrom` of Section 7.

**Lemma (A closed set separates).** Let $\mathrm{adj}$ match the graph of $M$: $\mathrm{adj}(i, j)$ holds exactly when $M_{ij} \ne 0$. If the set of $s$ is closed for $\mathrm{adj}$ and the bits $i$ and $j$ of $s$ differ, then $M$ is not indecomposable.

*Proof.* By `Matrix.isIndecomposable_iff_reflTransGen`, it is enough to find two vertices with no path from the first to the second. Let $S$ be the set of $s$. A path that starts in $S$ stays in $S$, because no edge leaves $S$. One of $i$ and $j$ is in $S$ and the other is not. So there is no path from the one in $S$ to the other. $\square$

The theorem `Mathlib.Tactic.Matrix.IsIndecomposable.not_isIndecomposable_of_isClosed` states it.

**Proposition (The search always returns a valid certificate).** Let the graph have $n \ge 1$ vertices. If `Mathlib.Tactic.Matrix.IsIndecomposable.decideStronglyConnected` returns a set, that set is closed, it contains a vertex and misses a vertex. If it returns two lists, they pass the spanning check from the vertex $0$ for the edges and for the reversed edges.

*Proof.* A search by breadth adds a vertex $c$ only along an edge $p \to c$ from a reached vertex $p$, so its tree in the order of the search satisfies the spanning check when it reaches all vertices. If the forward search misses a vertex, its set $F$ is closed, because the search follows each edge out of each reached vertex. The set contains $0$ and misses a vertex. If the backward search misses a vertex, let $T$ be its set, the vertices that reach $0$. Take $i \notin T$ and an edge $i \to j$. If $j \in T$, then $i$ reaches $0$ through $j$, so $i \in T$, which is false. So the complement of $T$ is closed. It contains a missed vertex and misses $0$. $\square$

The proposition says that the simproc never fails on a literal. The proof in Lean does not need it: the kernel checks the certificate that the search returns, and a wrong certificate makes the check fail.

#### The packed matrix

**Lemma (Bits of the packed rows).** Let $P$ be the packed number of a list of rows, for the size $n$. For $i < n$ and $j < n$, bit $i n + j$ of $P$ is $1$ exactly when the entry $(i, j)$ of `Mathlib.Tactic.Matrix.ofLists n n rows` is not $0$.

*Proof.* Bit $j$ of $\beta(r)$ is $1$ exactly when $r_j \ne 0$, by induction on the row, where a missing entry counts as $0$. The number $\beta(r^{(i)}) \bmod 2^n$ has only the bits below $n$. So the terms $2^{i n}(\beta(r^{(i)}) \bmod 2^n)$ occupy disjoint blocks of $n$ bits, and the block $i$ holds the bits of row $i$. For $j < n$, bit $i n + j$ of $P$ is then bit $j$ of $\beta(r^{(i)})$. $\square$

In Mathlib the lemma is `Mathlib.Tactic.Matrix.IsIndecomposable.testBit_packRows`, and `Mathlib.Tactic.Matrix.IsIndecomposable.packedAdj_packRows_iff` restates it with the packed adjacency. So the packed matrix satisfies the hypothesis on $\mathrm{adj}$ of both lemmas above.

#### Permutations and sums

**Lemma (Sign of a product of swaps).** If each pair of $l$ has two distinct entries and $l$ has length $k$, then $\operatorname{sign}(\sigma_l) = (-1)^k$.

*Proof.* Each factor $\mathrm{swap}(a_t, b_t)$ with $a_t \ne b_t$ is a transposition, of sign $-1$. The sign is a homomorphism, so the sign of the product is $(-1)^k$. $\square$

This lemma is `Mathlib.Tactic.Matrix.intCast_sign_permOfSwaps`, treated in Section 7 of this chapter. The kernel checks its two hypotheses by computation on the literal.

**Lemma (Unfolding of a sum).** For $lo < n$, $\sum_{lo \le k < n} f(k) = f(lo) + \sum_{lo + 1 \le k < n} f(k)$. For $lo \ge n$, the sum is $0$.

*Proof.* Both equations are the definition of `BirdDet.sumFrom`, which is a recursion on $lo$. $\square$

So the certificate of a sum has one step link for each index $lo < n$ and one stop link.

### Examples

**Example.** Let $M = \begin{pmatrix} 0 & 1 & 0 \\ 0 & 0 & 1 \\ 1 & 0 & 0 \end{pmatrix}$. Its graph has the edges $0 \to 1$, $1 \to 2$ and $2 \to 0$, a cycle. The packed rows are $\beta(r^{(0)}) = 2$, $\beta(r^{(1)}) = 4$, $\beta(r^{(2)}) = 1$, so $P = 2 + 4 \cdot 2^3 + 1 \cdot 2^6 = 98$. The forward search from $0$ gives the list $[(0, 1), (1, 2)]$. The check starts with $\{0\}$, adds $1$, then adds $2$, and ends with the number $7 = 2^3 - 1$. The backward search follows the reversed edges $0 \to 2$, $2 \to 1$, and gives $[(0, 2), (2, 1)]$. Both checks pass, so $M$ is indecomposable.

**Counterexample.** Let $M = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$. The edges are $0 \to 0$, $0 \to 1$ and $1 \to 1$. The forward search from $0$ reaches both vertices. The backward search from $0$ follows the reversed edges into $0$. The only edge into $0$ is the loop $0 \to 0$, so the search reaches only $\{0\}$. The complement $\{1\}$, the number $s = 2$, is closed: the only edge out of $1$ is the loop. Bits $0$ and $1$ of $s$ differ, so $M$ is not indecomposable. Indeed $M$ is already upper triangular with two blocks of size $1$.

**Example.** Take $l = [(0, 1), (1, 2)]$ in `Fin 3`. Then $\sigma_l = \mathrm{swap}(0, 1) \circ \mathrm{swap}(1, 2)$. It sends $0 \mapsto 0 \mapsto 1$, $1 \mapsto 2 \mapsto 2$ and $2 \mapsto 1 \mapsto 0$, so it is the cycle $0 \mapsto 1 \mapsto 2 \mapsto 0$. Its sign is $(-1)^2 = 1$, and a $3$-cycle is indeed even.

**Example.** For $A = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$, the determinant of Bird is $(-1)^1 (F_1)_{00}$. The step link for $(F_1)_{00}$ unfolds to $-\big(\sum_{1 \le k < 2} (F_0)_{kk}\big) A_{00} + \sum_{1 \le k < 2} (F_0)_{0k} A_{k0}$. Each sum has one step link at $k = 1$ and one stop link at $k = 2$. The entry links give $(F_0)_{11} = d$, $A_{00} = a$, $(F_0)_{01} = b$ and $A_{10} = c$. So the chain proves $(F_1)_{00} = -da + bc$, and the result is $ad - bc$.

### The library around it

- `Mathlib.Tactic.Matrix.matchMatrixLit?`: reads the size, the entry type and the rows of a matrix literal, or returns nothing.
- `Mathlib.Tactic.Matrix.certifyRowsEq`: proves two lists of rows equal from the equations of their entries.
- `Mathlib.Tactic.Matrix.certifyProductEq`: proves that a product of two literals is a third literal, by `Mathlib.Tactic.Matrix.ofLists_mul`.
- `Mathlib.Tactic.Matrix.certifyOfArray`: proves that `Matrix.toArray` of a literal is its array of entries, by `Mathlib.Tactic.Matrix.toArray_ofLists`.
- `Mathlib.Tactic.Matrix.permOfSwaps`: the product $\mathrm{swap}(a_0, b_0) \circ \dots \circ \mathrm{swap}(a_{k-1}, b_{k-1})$ of a list of swaps.
- `Mathlib.Tactic.Matrix.mkSwapsLitQ`: builds the list literal of the recorded swaps.
- `Mathlib.Tactic.Matrix.certifyPermSign`: returns $(-1)^k$ and a proof that it is the sign of the product of $k$ swaps.
- `Mathlib.Tactic.Matrix.certifyPermEq`: proves the row arrangement `A.submatrix σ id = Aσ`.
- `Mathlib.Tactic.Matrix.IsIndecomposable.packRows`: the graph of a list of rows as the bits of one natural number.
- `Mathlib.Tactic.Matrix.IsIndecomposable.packedAdj`: the entry $(i, j)$ of a packed Boolean matrix, bit $i n + j$.
- `Mathlib.Tactic.Matrix.IsIndecomposable.SpansFrom`: a list of edges, checked in order, reaches all vertices from a root.
- `Mathlib.Tactic.Matrix.IsIndecomposable.isClosed`: no edge leaves a set of vertices.
- `Mathlib.Tactic.Matrix.IsIndecomposable.decideStronglyConnected`: two searches by breadth that return either two spanning lists or a closed set.
- `Mathlib.Tactic.Determinant.certEntry`: the certificate of an entry of the array.
- `Mathlib.Tactic.Determinant.certSumFromStop`: the certificate of an empty sum.
- `Mathlib.Tactic.Determinant.certSumFromStep`: the certificate of a sum from the certificates of its first term and its tail.
- `Mathlib.Tactic.Determinant.certIterStepEntry`: the certificate of an entry of the matrix after $t$ steps of Bird.
- `Mathlib.Tactic.Determinant.certifyDiagProd`: the product of the diagonal of a square literal, with a proof.

The packed form also has a faster test for closed sets. The function `Mathlib.Tactic.Matrix.IsIndecomposable.isClosedPacked` reads one row of $P$ at once as a block of $n$ bits $w$, and checks $w \land s = w$ for each row in $S$. The theorem `Mathlib.Tactic.Matrix.IsIndecomposable.isClosed_of_isClosedPacked` says that it implies the closed test. The two certificates of the simproc are built by `Mathlib.Tactic.Matrix.IsIndecomposable.certifyIsIndecomposable` and `Mathlib.Tactic.Matrix.IsIndecomposable.certifyNotIsIndecomposable`.

The function `Mathlib.Tactic.Determinant.certifyDiagProd` follows the recursion of `Mathlib.Tactic.Determinant.diagProd`: `Mathlib.Tactic.Determinant.diagProd_zero` gives the empty product, and `Mathlib.Tactic.Determinant.diagProd_add_one_cons` takes the entry $d$ at position $k$ of the first row and multiplies it with the product of the rest from position $k + 1$. The echelon certificate of Section 8 calls it twice, for the diagonals of $L$ and of $U$.

### Exercises

1. (A) Compute the packed number of the rows $[0, 5]$ and $[7, 0]$ for $n = 2$, and list the edges of the graph that it encodes.
2. (A) Let $l = [(0, 1), (0, 1)]$. Show that $\sigma_l$ is the identity, and check that the formula $(-1)^k$ gives its sign.
3. (B) Give a list $l$ with a pair $(a, a)$ for which the formula $(-1)^{\text{length}}$ gives the wrong sign. Explain why `Mathlib.Tactic.Matrix.intCast_sign_permOfSwaps` asks each pair to have distinct entries.
4. (B) Show that the order of the list matters in the spanning check: for the cycle of the first example, give an order of the two forward edges for which the check fails.
5. (B) Let $M$ be the $3 \times 3$ matrix with $M_{01} = M_{10} = 1$, $M_{22} = 1$ and zeros elsewhere. Run the two searches from vertex $0$, find the closed set, and give a reordering of the indices that makes $M$ block triangular.
6. (B) Prove that a matrix with all entries nonzero is indecomposable, by giving the two spanning lists from vertex $0$.
7. (C) Show that the number of certificate links that `Mathlib.Tactic.Determinant.certIterStepEntry` builds for an $n \times n$ matrix with no zero entry is $O(n^4)$ with the cache. Estimate the number without the cache for $n = 4$.
8. (C) A directed graph is strongly connected when each vertex reaches each other vertex. Prove that it is enough that one vertex reaches every vertex and every vertex reaches this one. This is the reason why the simproc runs two searches from a single root.

### Notes and history

The idea of a certificate checked by a small trusted kernel is the principle of de Bruijn: a proof assistant may use any program to find a proof, as long as a small checker accepts the result. The tactics of this chapter apply it to linear algebra. The equivalence between the indecomposability of a matrix and the strong connectivity of its graph is a standard result in the theory of nonnegative matrices, where indecomposable matrices are called irreducible, as in the theorem of Perron and Frobenius. The division-free determinant algorithm carries the name of Bird, both in the literature and in Mathlib.

### Reference

<?reference?>
