---
title: Totally nonnegative, totally unimodular and irreducible matrices
kind: theory
modules:
  - Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg
  - Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
  - Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
explains:
  E3: [Matrix.IsTotallyNonneg, Matrix.isIrreducible_iff_exists_pow_pos]
  E2: [Matrix.IsTotallyNonneg.nonneg, Matrix.IsTotallyNonneg.zero, Matrix.IsTotallyNonneg.diagonal, Matrix.IsTotallyNonneg.one, Matrix.IsTotallyNonneg.smul, Matrix.IsTotallyNonneg.transpose, Matrix.IsTotallyNonneg.conjTranspose, Matrix.IsTotallyNonneg.submatrix, Matrix.IsTotallyUnimodular.apply, Matrix.pow_apply_pos_iff_nonempty_path, Matrix.IsIrreducible.transpose]
  E1: auto
lower:
  Matrix.IsTotallyNonneg.nonneg: "the case of the minors of size one in the definition Matrix.IsTotallyNonneg"
  Matrix.IsTotallyNonneg.zero: "a first example for Matrix.IsTotallyNonneg, since each minor of size at least one is zero"
  Matrix.IsTotallyNonneg.diagonal: "the basic family of examples for Matrix.IsTotallyNonneg, from Matrix.det_diagonal and a zero row"
  Matrix.IsTotallyNonneg.one: "the case of Matrix.IsTotallyNonneg.diagonal with all diagonal entries one"
  Matrix.IsTotallyNonneg.smul: "a closure property of Matrix.IsTotallyNonneg that follows from Matrix.det_smul"
  Matrix.IsTotallyNonneg.transpose: "a closure property of Matrix.IsTotallyNonneg that follows from Matrix.det_transpose"
  Matrix.IsTotallyNonneg.conjTranspose: "the form of Matrix.IsTotallyNonneg.transpose for a star ordered ring"
  Matrix.IsTotallyNonneg.submatrix: "a closure property of Matrix.IsTotallyNonneg: composites of strictly monotone maps are strictly monotone"
  Matrix.IsTotallyUnimodular.apply: "the case of the minors of size one in the definition Matrix.IsTotallyUnimodular"
  Matrix.pow_apply_pos_iff_nonempty_path: "the main step of the proof of Matrix.isIrreducible_iff_exists_pow_pos"
  Matrix.IsIrreducible.transpose: "a closure property of Matrix.IsIrreducible: the quiver of the transpose has the reversed arrows"
families: []
requires: [V07.C03, V05.C07]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Totally nonnegative, totally unimodular and irreducible matrices

### Overview

Section 5 of this chapter describes classes of matrices from combinatorics, optimization and probability, and it states their definitions. This section proves the first properties of three of these classes. Two of them are conditions on the minors: a totally nonnegative matrix has all its minors with increasing indices nonnegative, and a totally unimodular matrix has all its square minors in $\{-1, 0, 1\}$. The third is a condition on the positive entries: an irreducible matrix is a nonnegative matrix whose graph of positive entries is strongly connected.

The results on the minors are closure properties. The entries of a matrix are its minors of size $1$, so a condition on all minors gives a condition on the entries. The identity, the diagonal matrices with nonnegative entries and the zero matrix are totally nonnegative, and the class is closed under the transpose, under nonnegative multiples and under the submatrices with increasing indices. Each proof is one rule for determinants of Section 1.

The main theorem of the section is about irreducible matrices. It says that a nonnegative matrix $A$ is irreducible if and only if, for each pair of indices $(i, j)$, some positive power $A^k$ has a positive entry at $(i, j)$. The proof translates the powers of $A$ into paths in a graph: the entry $(i, j)$ of $A^k$ is positive exactly when there is a path of length $k$ from $i$ to $j$. This is the form of irreducibility in the theory of Markov chains and in the theorem of Perron and Frobenius, and it permits a test by computation.

### Definitions

Let $R$ be a commutative ring with a partial order that is compatible with the ring operations, an ordered ring, such as $\mathbb{Z}$ or $\mathbb{R}$. For a matrix $M$ and maps $f, g : \{1, \dots, k\} \to \iota$, the minor $M[f, g]$ is the $k \times k$ matrix with the entries $M_{f(s), g(t)}$. The map $f$ is strictly increasing when $s < t$ implies $f(s) < f(t)$.

**Definition (Totally nonnegative matrix).** Let $\iota$ be a partially ordered set and $M$ a square matrix over $R$ indexed by $\iota$. Then $M$ is *totally nonnegative* when $\det M[f, g] \ge 0$ for each $k$ and all strictly increasing maps $f, g : \{1, \dots, k\} \to \iota$.

The order of the indices matters here. A permutation of the rows of a minor can change the sign of its determinant, so the condition only takes the minors with increasing indices. The case $k = 0$ gives the empty minor, with determinant $1$. The first properties are the closure properties below: the entries are nonnegative, and the class contains the nonnegative diagonal matrices and is closed under the transpose and under submatrices with increasing indices.

::: mathlib
`Matrix.IsTotallyNonneg` · `Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg`

The predicate `0 ≤ (M.submatrix rows cols).det` for all `n` and all `StrictMono` maps `rows cols : Fin n → ι`. The index type `ι` needs a `PartialOrder` and need not be finite, and the ring needs a `CommRing` with a `PartialOrder`.

<?decl Matrix.IsTotallyNonneg?>
:::

**Definition (Totally unimodular matrix).** Let $R$ be a commutative ring and $A$ an $m \times n$ matrix over $R$. Then $A$ is *totally unimodular* when $\det A[f, g] \in \{-1, 0, 1\}$ for each $k$ and all injective maps $f : \{1, \dots, k\} \to \{1, \dots, m\}$ and $g : \{1, \dots, k\} \to \{1, \dots, n\}$.

Section 5 states this definition as `Matrix.IsTotallyUnimodular`, and `Matrix.isTotallyUnimodular_iff` removes the condition that $f$ and $g$ are injective.

**Definition (Graph of a matrix, irreducible matrix).** Let $R$ be an ordered ring with a linear order, and $A$ a square matrix over $R$ indexed by a set $N$. The *graph* of $A$ has the vertices $N$ and an arrow from $i$ to $j$ when $A_{ij} > 0$. A *path of length $k$* from $i$ to $j$ is a sequence $i = i_0, i_1, \dots, i_k = j$ with an arrow from $i_{t-1}$ to $i_t$ for each $t$. The matrix $A$ is *irreducible* when all its entries are nonnegative and, for all $i, j \in N$, there is a path of positive length from $i$ to $j$.

The path of length $0$ from $i$ to $i$ is the sequence with one term. It is not enough for the definition, so a $1 \times 1$ matrix $(a)$ with $a \ge 0$ is irreducible exactly when $a > 0$. In Mathlib the graph is the quiver `Matrix.toQuiver A`, and the condition on paths is `Quiver.IsSStronglyConnected`. Section 5 states `Matrix.IsIrreducible`.

### Theorems and proofs

#### Minors of size one and the first examples

In this part, $R$ is an ordered commutative ring, $\iota$ is a partially ordered set, and $M$ is a square matrix over $R$ indexed by $\iota$.

**Proposition (Entries of a totally nonnegative matrix).** If $M$ is totally nonnegative, then $M_{ij} \ge 0$ for all $i, j \in \iota$.

*Proof.* Take $k = 1$, $f(1) = i$ and $g(1) = j$. A map on a set with one element is strictly increasing. The minor $M[f, g]$ is the $1 \times 1$ matrix $(M_{ij})$, with the determinant $M_{ij}$. $\square$

**Proposition (Entries of a totally unimodular matrix).** If $A$ is totally unimodular, then each entry $A_{ij}$ is $-1$, $0$ or $1$.

*Proof.* The same argument with the minor of size $1$ with the row $i$ and the column $j$. $\square$

The converse of these two results is false. The entries of $\begin{pmatrix} 1 & 2 \\ 1 & 1 \end{pmatrix}$ are positive and its determinant is $-1$, and the entries of $\begin{pmatrix} 1 & 1 \\ -1 & 1 \end{pmatrix}$ are signs and its determinant is $2$.

**Proposition (Zero matrix).** The zero matrix is totally nonnegative.

*Proof.* A minor of size $k \ge 1$ of the zero matrix is the zero matrix of size $k$, with the determinant $0$. The minor of size $0$ has the determinant $1 \ge 0$. $\square$

**Proposition (Diagonal matrices).** Let $d : \iota \to R$ with $d_i \ge 0$ for each $i$. Then the diagonal matrix $D$ with the diagonal $d$ is totally nonnegative.

*Proof.* Let $f, g : \{1, \dots, k\} \to \iota$ be strictly increasing. First let $f$ and $g$ have the same image. Two strictly increasing maps from $\{1, \dots, k\}$ with the same image are equal, since both list the image in increasing order. So $f = g$, and $D[f, f]$ is the diagonal matrix with the entries $d_{f(1)}, \dots, d_{f(k)}$. Its determinant is the product of these entries, by `Matrix.det_diagonal`, and it is nonnegative. Now let the images differ. They have $k$ elements each, so some $f(s)$ is not a value of $g$. The row $s$ of $D[f, g]$ has the entries $D_{f(s), g(t)} = 0$, since $f(s) \neq g(t)$ for each $t$. A matrix with a zero row has the determinant $0$. $\square$

**Corollary (Identity matrix).** The identity matrix is totally nonnegative.

*Proof.* It is the diagonal matrix with all diagonal entries $1 \ge 0$. $\square$

#### Closure properties

**Proposition (Scalar multiples).** If $M$ is totally nonnegative and $c \ge 0$, then $c M$ is totally nonnegative.

*Proof.* The minor $(c M)[f, g]$ is $c \cdot M[f, g]$. Its determinant is $c^k \det M[f, g]$, by the rule for scalar multiples of Section 1. Both factors are nonnegative, so the product is nonnegative. $\square$

**Proposition (Transpose).** If $M$ is totally nonnegative, then $M^{\mathsf{T}}$ is totally nonnegative.

*Proof.* The minor $M^{\mathsf{T}}[f, g]$ has the entries $M_{g(t), f(s)}$, so it is the transpose of $M[g, f]$. A matrix and its transpose have the same determinant, by Section 1. So $\det M^{\mathsf{T}}[f, g] = \det M[g, f] \ge 0$, since $g$ and $f$ are strictly increasing. $\square$

**Proposition (Conjugate transpose).** Let $R$ also have an involution $x \mapsto x^*$ that maps the nonnegative elements to nonnegative elements, as the conjugation of a star ordered ring does. If $M$ is totally nonnegative, then $M^*$ is totally nonnegative.

*Proof.* As for the transpose, $M^*[f, g] = (M[g, f])^*$. The determinant of a conjugate transpose is the conjugate of the determinant, so $\det M^*[f, g] = (\det M[g, f])^*$. This is the image of a nonnegative element, so it is nonnegative. $\square$

**Proposition (Submatrices).** Let $\kappa$ be a partially ordered set, $M$ totally nonnegative and $u, v : \kappa \to \iota$ strictly increasing. Then the submatrix $M[u, v]$, indexed by $\kappa$, is totally nonnegative.

*Proof.* Let $f, g : \{1, \dots, k\} \to \kappa$ be strictly increasing. The minor $M[u, v][f, g]$ is $M[u \circ f, v \circ g]$. A composite of strictly increasing maps is strictly increasing, so its determinant is nonnegative. $\square$

The closure under submatrices is the reason for the form of the definition. A condition on all minors with increasing indices passes to each submatrix with increasing indices, so total nonnegativity is a hereditary property.

#### Irreducible matrices and powers

In this part, $R$ is an ordered ring with a linear order in which the product of two positive elements is positive, and $0 < 1$. The rings $\mathbb{Z}$, $\mathbb{Q}$ and $\mathbb{R}$ are examples. The index set $N$ is finite, and $A$ is a square matrix over $R$ indexed by $N$ with $A_{ij} \ge 0$ for all $i, j$.

A sum of nonnegative elements is positive if and only if one of its terms is positive. The entries of each power $A^k$ are nonnegative, by induction on $k$, since they are sums of products of nonnegative entries. Mathlib states this as `Matrix.pow_apply_nonneg`.

**Lemma (Powers and paths).** For each $k \ge 0$ and all $i, j \in N$, the entry $(A^k)_{ij}$ is positive if and only if the graph of $A$ has a path of length $k$ from $i$ to $j$.

*Proof.* Use induction on $k$. For $k = 0$, $A^0 = I$, and $I_{ij} > 0$ if and only if $i = j$, which is the condition for a path of length $0$. For the step, $(A^{k+1})_{ij} = \sum_{l} (A^k)_{il} A_{lj}$, a sum of nonnegative terms. So it is positive if and only if $(A^k)_{il} A_{lj} > 0$ for some $l$. For two nonnegative factors, the product is positive if and only if both factors are positive. By the induction hypothesis, this means a path of length $k$ from $i$ to some $l$ and an arrow from $l$ to $j$, that is, a path of length $k + 1$ from $i$ to $j$. $\square$

::: mathlib
`Matrix.pow_apply_pos_iff_nonempty_path` · `Mathlib.LinearAlgebra.Matrix.Irreducible.Defs`

The statement `0 < (A ^ k) i j ↔ Nonempty {p : Path i j // p.length = k}` with the quiver `Matrix.toQuiver A`, for a matrix with nonnegative entries. The hypotheses on $R$ are `IsOrderedRing R`, `PosMulStrictMono R` and `Nontrivial R`.

<?decl Matrix.pow_apply_pos_iff_nonempty_path?>
:::

**Theorem (Irreducibility by powers).** The nonnegative matrix $A$ is irreducible if and only if, for all $i, j \in N$, there is an integer $k > 0$ with $(A^k)_{ij} > 0$.

*Proof.* The entries of $A$ are nonnegative by hypothesis, so $A$ is irreducible if and only if, for all $i, j$, there is a path of positive length from $i$ to $j$.

Assume that $A$ is irreducible, and let $i, j \in N$. There is a path from $i$ to $j$ of some length $k > 0$. By the lemma on powers and paths, $(A^k)_{ij} > 0$.

Conversely, let $i, j \in N$, and let $k > 0$ with $(A^k)_{ij} > 0$. By the lemma, there is a path of length $k$ from $i$ to $j$. Its length is positive. As $i$ and $j$ are arbitrary, $A$ is irreducible. $\square$

The theorem replaces a condition on the graph with a condition that a computer can test: compute $A, A^2, A^3, \dots$ and collect the positions of the positive entries. A path of positive length from $i$ to $j$ can be shortened to a path of length at most $|N|$, by the removal of cycles, so the powers up to $A^{|N|}$ are sufficient (Exercise 6). A primitive matrix has one power with all entries positive, so the theorem shows at once that it is irreducible, `Matrix.IsPrimitive.isIrreducible`.

::: mathlib
`Matrix.isIrreducible_iff_exists_pow_pos` · `Mathlib.LinearAlgebra.Matrix.Irreducible.Defs`

The statement `IsIrreducible A ↔ ∀ i j, ∃ k > 0, 0 < (A ^ k) i j` under the hypothesis `∀ i j, 0 ≤ A i j`, over a linearly ordered ring with `IsOrderedRing R`, `PosMulStrictMono R` and `Nontrivial R`. The index type is finite and has decidable equality, since the powers are sums over the indices.

<?decl Matrix.isIrreducible_iff_exists_pow_pos?>
:::

**Proposition (Transpose of an irreducible matrix).** If $A$ is irreducible, then $A^{\mathsf{T}}$ is irreducible.

*Proof.* The entries of $A^{\mathsf{T}}$ are the entries of $A$, so they are nonnegative. The graph of $A^{\mathsf{T}}$ has an arrow from $j$ to $i$ exactly when the graph of $A$ has an arrow from $i$ to $j$, since $(A^{\mathsf{T}})_{ji} = A_{ij}$. So a path $i_0, \dots, i_k$ in the graph of $A$ gives the path $i_k, \dots, i_0$ of the same length in the graph of $A^{\mathsf{T}}$. A path of positive length from $j$ to $i$ in the graph of $A$ thus gives one from $i$ to $j$ in the graph of $A^{\mathsf{T}}$. $\square$

This proof does not need the finiteness of $N$ or the conditions on the product, and Mathlib states it for each index type.

### Examples

**Example (A totally nonnegative matrix of size 2).** Let $M = \begin{pmatrix} 1 & 1 \\ 1 & 2 \end{pmatrix}$ over $\mathbb{Z}$, indexed by $\{1, 2\}$ with the usual order. The minors of size $1$ are the entries, which are positive. The only minor of size $2$ with increasing indices is $M$, with $\det M = 2 - 1 = 1$. The empty minor has the determinant $1$. So $M$ is totally nonnegative. The matrix $\begin{pmatrix} 1 & 2 \\ 1 & 1 \end{pmatrix}$ has the determinant $-1$, so it is not totally nonnegative, although its entries are positive.

**Example (A minor of a diagonal matrix).** Let $D$ be the diagonal matrix with the diagonal $(2, 0, 3)$, indexed by $\{1, 2, 3\}$. Take $f = (1, 3)$ and $g = (1, 2)$. The images differ, and $f(2) = 3$ is not a value of $g$. The minor is $D[f, g] = \begin{pmatrix} 2 & 0 \\ 0 & 0 \end{pmatrix}$, with the zero row $2$ and the determinant $0$, as in the proof.

**Example (A cyclic matrix).** Let $C$ be the $3 \times 3$ matrix over $\mathbb{Z}$ with $C_{12} = C_{23} = C_{31} = 1$ and all other entries $0$. Its graph is the cycle $1 \to 2 \to 3 \to 1$. The power $C^2$ has the entries $1$ at $(1, 3)$, $(2, 1)$ and $(3, 2)$, and $C^3 = I$. Each pair $(i, j)$ has a positive entry in $C$, $C^2$ or $C^3$, so $C$ is irreducible by the theorem. Each power of $C$ is $C$, $C^2$ or $I$, and each of them has zero entries. So $C$ is not primitive: an irreducible matrix need not be primitive.

**Counterexample (A reducible matrix).** Let $A = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ over $\mathbb{Z}$. By induction, $A^k = \begin{pmatrix} 1 & k \\ 0 & 1 \end{pmatrix}$, so the entry $(2, 1)$ of each power is $0$. By the theorem, $A$ is not irreducible. In the graph, the arrows are $1 \to 1$, $1 \to 2$ and $2 \to 2$, and no path goes from $2$ to $1$. The matrix is upper triangular, and a block triangular form with more than one block is the typical obstruction to irreducibility.

### The library around it

The three modules of this section are `Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg`, `Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular` and `Mathlib.LinearAlgebra.Matrix.Irreducible.Defs`. Section 5 of this chapter describes the rest of their content. The statements of this section are these.

- `Matrix.IsTotallyNonneg.nonneg`: a totally nonnegative matrix has `0 ≤ M i j` for all `i` and `j`.
- `Matrix.IsTotallyNonneg.zero`: the zero matrix is totally nonnegative.
- `Matrix.IsTotallyNonneg.diagonal`: `diagonal f` is totally nonnegative when `0 ≤ f`. The converse is part of `Matrix.isTotallyNonneg_diagonal_iff`.
- `Matrix.IsTotallyNonneg.one`: the identity matrix is totally nonnegative.
- `Matrix.IsTotallyNonneg.smul`: `c • M` is totally nonnegative when `M` is and `0 ≤ c`. Over a strictly ordered ring, `Matrix.isTotallyNonneg_smul_iff` gives the converse for `0 < c`.
- `Matrix.IsTotallyNonneg.transpose`: the transpose of a totally nonnegative matrix is totally nonnegative, and `Matrix.isTotallyNonneg_transpose_iff` is the equivalence.
- `Matrix.IsTotallyNonneg.conjTranspose`: the same for the conjugate transpose, over a ring with `StarRing R` and `StarOrderedRing R`.
- `Matrix.IsTotallyNonneg.submatrix`: `M.submatrix f g` is totally nonnegative for strictly monotone `f` and `g`.
- `Matrix.IsTotallyUnimodular.apply`: each entry of a totally unimodular matrix is in `Set.range SignType.cast`, the image of $\{-1, 0, 1\}$ in the ring.
- `Matrix.IsIrreducible.transpose`: the transpose of an irreducible matrix is irreducible, for each index type.

In Mathlib, the index type of a totally nonnegative matrix needs only a partial order, and the ring needs only a partial order for the closure under the transpose and under submatrices. The examples with the zero, the identity and the diagonal matrices use `IsOrderedRing R`, because the empty minor has the determinant $1$ and the proof needs $0 \le 1$.

### Exercises

1. (A) Decide whether $\begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix}$ and $\begin{pmatrix} 1 & 3 \\ 1 & 2 \end{pmatrix}$ over $\mathbb{Z}$ are totally nonnegative.
2. (A) Show that the $3 \times 3$ matrix of Pascal, with the rows $(1, 1, 1)$, $(1, 2, 3)$ and $(1, 3, 6)$, has nonnegative minors of size $1$ and $2$ with increasing indices, and determinant $1$.
3. (B) Let $M$ be totally nonnegative and let $P$ be the matrix of the permutation that reverses the order of $\{1, \dots, n\}$. Show that $P M P$ is totally nonnegative.
4. (B) Show that the incidence matrix of the directed graph with the vertices $1, 2, 3$ and the edges $1 \to 2$ and $2 \to 3$ is totally unimodular. Its rows are the vertices, and its column for the edge $u \to v$ has $1$ at $u$, $-1$ at $v$ and $0$ elsewhere.
5. (B) Let $A$ be a nonnegative $n \times n$ matrix. Show that $A$ is irreducible if and only if $A^{\mathsf{T}}$ is irreducible, and deduce the version of the theorem on powers with the columns in place of the rows.
6. (B) Let $A$ be a nonnegative $n \times n$ matrix. Show that $A$ is irreducible if and only if each entry of $A + A^2 + \dots + A^n$ is positive. Use the removal of cycles from a path.
7. (C) Let $A$ be nonnegative and irreducible of size $n \ge 2$. Show that each row of $A$ has a positive entry. Then show that $(I + A)^{n-1}$ has all its entries positive, so that $I + A$ is primitive.

### Notes and history

Totally nonnegative matrices, also named totally positive matrices in the older texts, appear in the theory of oscillations of Gantmacher and Krein and in the book of Karlin on total positivity. The product of two totally nonnegative matrices is totally nonnegative, by the formula of Cauchy and Binet for the minors of a product. Totally unimodular matrices are the subject of the theorem of Hoffman and Kruskal: a linear program with a totally unimodular constraint matrix and an integer right side has integer vertices. Irreducible and primitive matrices are the setting of the theorem of Perron and Frobenius, on the positive eigenvector of a nonnegative matrix. The Mathlib module follows the definitions of the book of Seneta on nonnegative matrices and Markov chains.

### Reference

<?reference?>
