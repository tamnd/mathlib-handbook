---
title: The theorem of Birkhoff on doubly stochastic matrices
kind: theory
modules:
  - Mathlib.Analysis.Convex.DoublyStochasticMatrix
  - Mathlib.Analysis.Convex.Birkhoff
explains:
  E3: [doublyStochastic_eq_convexHull_permMatrix]
  E2: []
  E1: auto
families: []
requires: [V03, V07]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The theorem of Birkhoff on doubly stochastic matrices

### Overview

A square matrix with nonnegative entries is doubly stochastic if each row and each column has the sum $1$. A permutation matrix is doubly stochastic, and a convex combination of doubly stochastic matrices is doubly stochastic. The theorem of Birkhoff says that there are no others: the doubly stochastic matrices are exactly the convex combinations of permutation matrices. In the language of Section 7 of this chapter, the set of doubly stochastic matrices is the convex hull of the permutation matrices.

Section 5 of this chapter states the theorem in the library. This section proves it. The proof is by induction on the number of nonzero entries. Its main step finds a permutation that uses only positive entries of the matrix, and this step is the marriage theorem of Hall, which Volume 30 proves. The theorem has applications to the assignment problem and to inequalities between vectors.

### Definitions

In this section $\mathbb{K}$ is an ordered field, such as $\mathbb{Q}$ or $\mathbb{R}$, and $n$ is a finite index set with $m$ elements. Matrices have rows and columns indexed by $n$.

**Definition (doubly stochastic matrix).** A matrix $M$ with entries in $\mathbb{K}$ is *doubly stochastic* if $M_{ij} \ge 0$ for all $i, j$, $\sum_j M_{ij} = 1$ for each row $i$, and $\sum_i M_{ij} = 1$ for each column $j$.

The definition comes from probability. A matrix with nonnegative entries and row sums $1$ is *stochastic*: row $i$ is a probability distribution on $n$, the law of a step of a Markov chain from the state $i$. The column condition says that the uniform distribution is invariant: the vector $\mathbf{1}$ of ones satisfies $\mathbf{1}^{T} M = \mathbf{1}^{T}$. In matrix form, the row and column conditions are $M\mathbf{1} = \mathbf{1}$ and $\mathbf{1}^{T} M = \mathbf{1}^{T}$, and this is the form in Mathlib. The first properties are these.

1. The identity matrix is doubly stochastic, and so is the matrix $\tfrac1m J$, where $J$ has all entries $1$.
2. The set of doubly stochastic matrices is convex. The conditions $M\mathbf{1} = \mathbf{1}$ and $\mathbf{1}^{T}M = \mathbf{1}^{T}$ are affine, and $M_{ij} \ge 0$ is kept by convex combinations.
3. A product of doubly stochastic matrices is doubly stochastic. The entries of $MN$ are nonnegative, $MN\mathbf{1} = M\mathbf{1} = \mathbf{1}$ and $\mathbf{1}^{T}MN = \mathbf{1}^{T}N = \mathbf{1}^{T}$. So the set is a monoid under multiplication.
4. Each entry of a doubly stochastic matrix is in $[0, 1]$, since it is at most the sum of its row.

**Definition (permutation matrix).** For a permutation $\sigma$ of $n$, the *permutation matrix* $P_\sigma$ has the entry $1$ at $(i, \sigma(i))$ for each $i$, and $0$ at the other places.

Each row and each column of $P_\sigma$ has exactly one entry $1$, since $\sigma$ is a bijection. So $P_\sigma$ is doubly stochastic. The matrix $P_\sigma$ sends the basis vector of index $\sigma(i)$ to the basis vector of index $i$, and $P_\sigma P_\tau = P_{\tau\sigma}$. There are $m!$ permutation matrices.

::: mathlib
`doublyStochastic_eq_convexHull_permMatrix` · `Mathlib.Analysis.Convex.Birkhoff`

`doublyStochastic_eq_convexHull_permMatrix : ↑(doublyStochastic R n) = convexHull R {x | ∃ σ, σ.permMatrix R = x}` over a linearly ordered field `R`. Here `doublyStochastic R n` is a `Submonoid (Matrix n n R)`, with the carrier `{M | (∀ i j, 0 ≤ M i j) ∧ M *ᵥ 1 = 1 ∧ 1 ᵥ* M = 1}`, and `Equiv.Perm.permMatrix R σ` is the matrix of the partial equivalence `σ.toPEquiv`.

<?decl doublyStochastic_eq_convexHull_permMatrix?>
:::

### Theorems and proofs

The proof uses the marriage theorem of Hall. Let $X$ and $Y$ be finite sets, and for each $x \in X$ let $N(x) \subseteq Y$ be a set. For $A \subseteq X$ put $N(A) = \bigcup_{x \in A} N(x)$. The theorem says: if $|N(A)| \ge |A|$ for each $A \subseteq X$, then there is an injective map $\sigma : X \to Y$ with $\sigma(x) \in N(x)$ for each $x$. Volume 30 proves it, and Mathlib has it as `Finset.all_card_le_biUnion_card_iff_exists_injective`.

**Lemma 1 (a positive permutation).** Let $M$ be a matrix with nonnegative entries such that each row and each column has the same sum $s > 0$. Then there is a permutation $\sigma$ of $n$ with $M_{i\sigma(i)} > 0$ for each $i$.

*Proof.* For a row $i$, let $N(i)$ be the set of columns $j$ with $M_{ij} > 0$. Let $A$ be a set of rows. For $i \in A$, the entries $M_{ij}$ with $j \notin N(A)$ are $0$. So
$$s\,|A| = \sum_{i \in A} \sum_j M_{ij} = \sum_{i \in A} \sum_{j \in N(A)} M_{ij} \le \sum_{j \in N(A)} \sum_i M_{ij} = s\,|N(A)|.$$
The inequality holds because the entries are nonnegative, and the last sum is over the full columns. Since $s > 0$, $|N(A)| \ge |A|$. By the theorem of Hall, there is an injective map $\sigma$ from the rows to the columns with $\sigma(i) \in N(i)$, so $M_{i\sigma(i)} > 0$. An injective map of the finite set $n$ to itself is a bijection. $\square$

**Lemma 2 (decomposition with any sum).** Let $M$ be a matrix with nonnegative entries such that each row and each column has the same sum $s$. Then there are weights $w_\sigma \ge 0$, one for each permutation $\sigma$, with $\sum_\sigma w_\sigma = s$ and $M = \sum_\sigma w_\sigma P_\sigma$.

*Proof.* Strong induction on the number $k$ of nonzero entries of $M$. If $s = 0$, then each entry is $0$, because the entries are nonnegative with the sum $0$ in each row. Take all $w_\sigma = 0$. This covers the case $k = 0$.

Let $s > 0$. Lemma 1 gives a permutation $\sigma$ with $M_{i\sigma(i)} > 0$ for each $i$. Let $c$ be the smallest of the $m$ numbers $M_{i\sigma(i)}$, so $c > 0$. Put $M' = M - cP_\sigma$. The entries of $M'$ are nonnegative: an entry at $(i, \sigma(i))$ drops by $c \le M_{i\sigma(i)}$, and the other entries do not change. Each row and each column of $M'$ has the sum $s - c$, since $P_\sigma$ has exactly one entry $1$ in each row and in each column. An entry that is $0$ in $M$ is $0$ in $M'$, and the entry at the place $(i, \sigma(i))$ where $c$ is attained becomes $0$. So $M'$ has fewer than $k$ nonzero entries. The induction hypothesis gives $w'_\tau \ge 0$ with $\sum_\tau w'_\tau = s - c$ and $M' = \sum_\tau w'_\tau P_\tau$. Put $w_\sigma = w'_\sigma + c$ and $w_\tau = w'_\tau$ for $\tau \ne \sigma$. Then $\sum_\tau w_\tau = s$ and $M = M' + cP_\sigma = \sum_\tau w_\tau P_\tau$. $\square$

**Theorem 3 (theorem of Birkhoff).** The set of doubly stochastic $m \times m$ matrices over $\mathbb{K}$ is the convex hull of the $m!$ permutation matrices.

*Proof.* The permutation matrices are doubly stochastic, and the set of doubly stochastic matrices is convex, by property 2. Since the hull is the smallest convex set that contains the permutation matrices, it is contained in the set of doubly stochastic matrices.

Conversely, let $M$ be doubly stochastic. Lemma 2 with $s = 1$ gives $w_\sigma \ge 0$ with $\sum_\sigma w_\sigma = 1$ and $M = \sum_\sigma w_\sigma P_\sigma$. This is a convex combination of permutation matrices, so $M$ is in the hull by Theorem 2 of Section 7. $\square$

The proof is an algorithm. Each step removes at least one nonzero entry, so a doubly stochastic $m \times m$ matrix is a convex combination of at most $m^2$ permutation matrices, and the steps find them.

**Corollary 4 (the assignment problem).** Let $C$ be an $m \times m$ real matrix. The largest value of $\sum_{i,j} C_{ij} M_{ij}$ over the doubly stochastic matrices $M$ is the largest value of $\sum_i C_{i\sigma(i)}$ over the permutations $\sigma$.

*Proof.* The function $M \mapsto \sum_{i,j} C_{ij} M_{ij}$ is linear, so it is convex. Its value at $P_\sigma$ is $\sum_i C_{i\sigma(i)}$. By Theorem 3, each doubly stochastic $M$ is in the hull of the permutation matrices, and by Corollary 4 of Section 7, the value at $M$ is at most the value at some $P_\sigma$. The permutation matrices are doubly stochastic, so the two maxima are equal. $\square$

So the problem to assign $m$ workers to $m$ tasks at the best total value $C_{i\sigma(i)}$ is a linear program over a convex set.

### Examples

**Example (size two).** A doubly stochastic $2 \times 2$ matrix has the form
$$\begin{pmatrix} a & 1 - a \\ 1 - a & a \end{pmatrix} = a\begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix} + (1 - a)\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$$
with $0 \le a \le 1$. The row condition gives the entries $1 - a$, and the column condition then fixes the last entry. So the set is a segment between the two permutation matrices.

**Example (a circulant matrix).** Let $\gamma$ be the cyclic permutation $0 \mapsto 1 \mapsto 2 \mapsto 0$ of $\{0, 1, 2\}$. The matrix $P_\gamma$ has the entries $1$ at $(0, 1)$, $(1, 2)$ and $(2, 0)$, and $P_{\gamma^2}$ has the entries $1$ at $(0, 2)$, $(1, 0)$ and $(2, 1)$. Run the algorithm on
$$M = \begin{pmatrix} 0.5 & 0.3 & 0.2 \\ 0.2 & 0.5 & 0.3 \\ 0.3 & 0.2 & 0.5 \end{pmatrix}.$$
The identity permutation has the positive entries $0.5$ on the diagonal, so the first step removes $0.5\,I$. The rest has the positive entries $0.3$ at the places of $P_\gamma$, so the second step removes $0.3\,P_\gamma$. The rest is $0.2\,P_{\gamma^2}$. So $M = 0.5\,I + 0.3\,P_\gamma + 0.2\,P_{\gamma^2}$.

**Example (the decomposition is not unique).** For $m = 3$, the matrix $\tfrac13 J$ is $\tfrac13(I + P_\gamma + P_{\gamma^2})$, with the three even permutations. It is also $\tfrac13$ times the sum of the matrices of the three transpositions $(0\,1)$, $(0\,2)$ and $(1\,2)$: a diagonal place $(i, i)$ gets $1$ from the one transposition that fixes $i$, and a place $(i, j)$ with $i \ne j$ gets $1$ from the transposition of $i$ and $j$. So the weights $w_\sigma$ in Theorem 3 are not unique.

**Example (an assignment).** Let
$$C = \begin{pmatrix} 4 & 1 \\ 2 & 3 \end{pmatrix}.$$
The identity gives $4 + 3 = 7$ and the transposition gives $1 + 2 = 3$. By Corollary 4, $\sum_{i,j} C_{ij} M_{ij} \le 7$ for each doubly stochastic $M$. For the matrix of the first example, the value is $7a + 3(1 - a)$, which is at most $7$.

### The library around it

The file `Mathlib.Analysis.Convex.DoublyStochasticMatrix` defines `doublyStochastic R n` as a submonoid, which is property 3. It has `convex_doublyStochastic`, which is property 2, and `permMatrix_mem_doublyStochastic`. The lemmas `sum_row_of_mem_doublyStochastic` and `sum_col_of_mem_doublyStochastic` state the sums of rows and columns, and `nonneg_of_mem_doublyStochastic` and `le_one_of_mem_doublyStochastic` bound the entries, which is property 4.

The file `Mathlib.Analysis.Convex.Birkhoff` has Lemma 2 for $s = 1$ as `exists_eq_sum_perm_of_mem_doublyStochastic`, and the general form is a private lemma. Theorem 3 is `doublyStochastic_eq_convexHull_permMatrix`. Its proof in Mathlib is the proof above: `convexHull_min` for one inclusion and `mem_convexHull_of_exists_fintype` for the other. The theorem `extremePoints_doublyStochastic` says that the extreme points of the set are the permutation matrices. A consequence for norms is `Matrix.l2_opNorm_le_one_of_mem_doublyStochastic`: a real doubly stochastic matrix has operator norm at most $1$ on the Euclidean space.

### Exercises

1. (A) Show that the transpose of a doubly stochastic matrix is doubly stochastic, and that $P_\sigma^{T} = P_{\sigma^{-1}}$.
2. (A) Write the matrix $\tfrac12\begin{pmatrix} 1 & 1 & 0 \\ 0 & 1 & 1 \\ 1 & 0 & 1 \end{pmatrix}$ as a convex combination of permutation matrices.
3. (A) Show that a doubly stochastic matrix with entries in $\{0, 1\}$ is a permutation matrix.
4. (B) Show that Lemma 1 fails without the column condition. Find a $2 \times 2$ matrix with nonnegative entries and row sums $1$ for which no permutation $\sigma$ has $M_{i\sigma(i)} > 0$ for each $i$.
5. (B) Let $M$ be doubly stochastic and $x \in \mathbb{R}^m$. Show that $\max_i (Mx)_i \le \max_i x_i$ and that $\sum_i (Mx)_i = \sum_i x_i$.
6. (B) Let $f : \mathbb{R} \to \mathbb{R}$ be convex, let $M$ be doubly stochastic and let $x \in \mathbb{R}^m$. Show that $\sum_i f((Mx)_i) \le \sum_i f(x_i)$, with the inequality of Jensen of Section 7.
7. (C) Show that a permutation matrix is an extreme point of the set of doubly stochastic matrices: it is not the mean of two other doubly stochastic matrices.
8. (C) Let $G$ be a finite bipartite graph in which each vertex has the same degree $d \ge 1$. Use Lemma 1 to show that the edges of $G$ are the union of $d$ perfect matchings.

### Notes and history

The theorem of Birkhoff is also known as the theorem of Birkhoff and von Neumann. It is a basic result of combinatorial optimization, and it links the convex geometry of Section 7 with the matching theory of finite graphs. The file `Mathlib.Analysis.Convex.Birkhoff` and the file `Mathlib.Analysis.Convex.DoublyStochasticMatrix` have the author Bhavik Mehta.

### Reference

<?reference?>
