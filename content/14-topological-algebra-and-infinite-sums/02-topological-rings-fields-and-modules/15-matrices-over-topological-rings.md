---
title: Matrices over topological rings
kind: theory
modules:
  - Mathlib.Topology.Instances.Matrix
explains:
  E2: [IsOpen.matrix, IsCompact.matrix, Continuous.matrix_adjugate, Matrix.transpose_tsum, Matrix.diagonal_tsum, Matrix.blockDiagonal_tsum, Matrix.blockDiagonal'_tsum]
  E1: auto
lower:
  IsOpen.matrix: "item 2 of Proposition (Sets of matrices), a finite intersection of open sets"
  IsCompact.matrix: "item 1 of Proposition (Sets of matrices), a direct use of the theorem of Tychonoff"
  Continuous.matrix_adjugate: "the continuity of the cofactors, a direct consequence of the continuity of polynomial maps"
  Matrix.transpose_tsum: "the case of the transpose of Theorem (Sums of matrices), from the lemma on maps with a left inverse"
  Matrix.diagonal_tsum: "the case of the diagonal map of Theorem (Sums of matrices), from the lemma on maps with a left inverse"
  Matrix.blockDiagonal_tsum: "the case of the block diagonal map of Theorem (Sums of matrices), from the lemma on maps with a left inverse"
  Matrix.blockDiagonal'_tsum: "the form of Matrix.blockDiagonal_tsum for blocks of different sizes, with the same proof"
families: []
requires: [V06, V07, V13.C01, V13.C04, V13.C05, V14.C01]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Matrices over topological rings

### Overview

Section 1 gives the matrices $M_n(R)$ over a topological ring $R$ the product topology of the entries, and it proves that $M_n(R)$ is a topological ring and that the determinant is continuous. This section collects the supporting results of the module `Mathlib.Topology.Instances.Matrix`. They are of three kinds. First, sets of matrices with entries in a fixed set: such a set is compact when the set of entries is compact, and it is open when the set of entries is open and the matrices are finite. Second, the adjugate matrix is continuous, which gives the continuity of the inverse matrix through Cramer's rule. Third, infinite sums: the transpose, the diagonal map and the block diagonal maps commute with infinite sums. All these results come from one principle. A matrix is a family of entries, and the topology of matrices is the topology of the family. A statement about matrices thus reduces to a statement about each entry.

The results on sums use a small lemma that has independent interest. An additive continuous map with an additive continuous left inverse keeps summability in both directions, and it commutes with infinite sums when the target is Hausdorff. The examples apply the results to the orthogonal group, to positive matrices and to the exponential of a diagonal matrix.

### Definitions

**Definition (The topology on matrices).** Let $R$ be a topological space and $m$, $n$ index types. A matrix $A \in R^{m \times n}$ is a function $(i, j) \mapsto A_{ij}$. The topology on $R^{m \times n}$ is the product topology. So a map $A : X \to R^{m \times n}$ is continuous if and only if each entry $x \mapsto A(x)_{ij}$ is continuous.

**Definition (Matrices with entries in a set).** Let $S \subseteq R$. The set $S^{m \times n}$ is the set of the matrices $A$ with $A_{ij} \in S$ for all $i$ and $j$. In Mathlib this is `Set.matrix`.

**Definition (Diagonal and block diagonal matrices).** Let $R$ have a zero. For $d : n \to R$, the diagonal matrix $\operatorname{diag}(d)$ has the entry $d_i$ at $(i, i)$ and $0$ at the other places. For a family $(B_k)_{k \in p}$ of matrices in $R^{m \times n}$, the block diagonal matrix $\operatorname{blockdiag}(B)$ is the matrix in $R^{(m \times p) \times (n \times p)}$ with the entry $(B_k)_{ij}$ at $((i, k), (j, k))$ and $0$ at $((i, k), (j, k'))$ for $k \ne k'$. When the blocks have different sizes $m_k \times n_k$, the rows and columns are indexed by pairs $(k, i)$ with $i \in m_k$. In Mathlib these are `Matrix.diagonal`, `Matrix.blockDiagonal` and `Matrix.blockDiagonal'`.

**Definition (The adjugate).** Let $R$ be a commutative ring and $A \in M_n(R)$. The adjugate $\operatorname{adj}(A)$ is the matrix with the entry $(-1)^{i + j} \det A^{(j, i)}$ at $(i, j)$, where $A^{(j, i)}$ is $A$ without row $j$ and column $i$. It satisfies $A \operatorname{adj}(A) = \operatorname{adj}(A) A = (\det A) I$. In Mathlib it is `Matrix.adjugate`, and the identity is `Matrix.mul_adjugate`.

**Definition (Sums of a family).** Let $M$ be a commutative monoid with a topology and $f : I \to M$ a family. The family has the sum $a$ if the finite partial sums $\sum_{i \in F} f(i)$ converge to $a$ as the finite set $F \subseteq I$ grows. The family is summable if it has a sum. The value $\sum'_i f(i)$ is a chosen sum when $f$ is summable, and it is $0$ when $f$ is not summable. Chapter 4 studies these sums in detail.

### Theorems and proofs

**Proposition (Sets of matrices).** Let $R$ be a topological space and $S \subseteq R$.

1. If $S$ is compact, then $S^{m \times n}$ is compact.
2. If $S$ is open and $m$ and $n$ are finite, then $S^{m \times n}$ is open.

*Proof.* (1) The set $S^{m \times n}$ is the product $\prod_{(i, j)} S$ in the product space $R^{m \times n}$. By the theorem of Tychonoff (Volume 13, Chapter 5), a product of compact sets is compact. (2) The set $S^{m \times n}$ is the intersection of the sets $\{A : A_{ij} \in S\}$ for $(i, j) \in m \times n$. Each of them is the preimage of $S$ under the continuous map $A \mapsto A_{ij}$, so it is open. There are finitely many of them, so the intersection is open. $\square$

Item 2 is false for infinite $m$ or $n$. A basic open set of a product restricts only finitely many coordinates, so it is not inside $S^{m \times n}$ when $S \ne R$. Item 1 needs no finiteness, because the theorem of Tychonoff holds for all products.

::: mathlib
`IsCompact.matrix` · `Mathlib.Topology.Instances.Matrix`

For `S : Set R` with `IsCompact S`, the compactness of `Set.matrix S`, with no hypothesis on the index types `m` and `n`. The open form `IsOpen.matrix` takes `[Finite m] [Finite n]` and `IsOpen S`. The proofs use `isCompact_univ_pi` and the finite intersection of open sets.

<?decl IsCompact.matrix?>
:::

**Proposition (The adjugate is continuous).** Let $R$ be a commutative topological ring and $A : X \to M_n(R)$ a continuous map. Then the map $x \mapsto \operatorname{adj}(A(x))$ is continuous.

*Proof.* By the definition of the topology on matrices, it is sufficient to prove that each entry is continuous. The entry at $(i, j)$ is $(-1)^{i + j} \det A(x)^{(j, i)}$. This determinant is a polynomial in the entries of $A(x)$, so it is continuous by Proposition (Polynomials) of Section 1, composed with the continuous entries $x \mapsto A(x)_{kl}$. $\square$

::: mathlib
`Continuous.matrix_adjugate` · `Mathlib.Topology.Instances.Matrix`

For `[CommRing R] [IsTopologicalRing R]`, a finite type `n` with decidable equality, and `A : X → Matrix n n R` with `Continuous A`, the result `Continuous fun x ↦ (A x).adjugate`. It is a lemma in the style of `Continuous.matrix_mul` and `Continuous.matrix_transpose`: the hypothesis is a continuous family, not a fixed matrix, so the lemma composes with other continuity lemmas.

<?decl Continuous.matrix_adjugate?>
:::

**Lemma (Maps with a left inverse).** Let $M$ and $N$ be commutative monoids with topologies. Let $\varphi : M \to N$ and $\psi : N \to M$ be continuous additive maps with $\psi \circ \varphi = \mathrm{id}_M$. Let $f : I \to M$ be a family.

1. The family $f$ is summable if and only if $\varphi \circ f$ is summable. If $f$ has the sum $a$, then $\varphi \circ f$ has the sum $\varphi(a)$.
2. If $N$ is Hausdorff, then $\varphi(\sum'_i f(i)) = \sum'_i \varphi(f(i))$.

*Proof.* (1) Let $f$ have the sum $a$. The map $\varphi$ is additive, so it maps the partial sum of $f$ over $F$ to the partial sum of $\varphi \circ f$ over $F$. It is continuous, so these partial sums converge to $\varphi(a)$. Conversely, let $\varphi \circ f$ have the sum $b$. The same argument for $\psi$ shows that $\psi \circ \varphi \circ f = f$ has the sum $\psi(b)$.

(2) First let $f$ be summable. By definition $f$ has the sum $a = \sum'_i f(i)$, so $\varphi \circ f$ has the sum $\varphi(a)$ by (1). The family $\varphi \circ f$ is summable, so it also has the sum $\sum'_i \varphi(f(i))$. A limit in the Hausdorff space $N$ is unique, so the two sums are equal. Now let $f$ be not summable. By (1), $\varphi \circ f$ is not summable. Then both sides are $0$, because $\varphi(0) = 0$. $\square$

The lemma needs no continuity of the addition. It also needs no hypothesis on $M$ in item 2, because $\sum'_i f(i)$ is a sum of $f$ by definition when $f$ is summable.

**Theorem (Sums of matrices).** Let $R$ be a commutative monoid with a Hausdorff topology. Let $(A_x)$ be a family of matrices in $R^{m \times n}$, $(d_x)$ a family of functions $n \to R$, and $(B_x)$ a family of families of matrices $(B_{x, k})_{k \in p}$. Then

$$\Big(\sum'_x A_x\Big)^T = \sum'_x A_x^T, \qquad \operatorname{diag}\Big(\sum'_x d_x\Big) = \sum'_x \operatorname{diag}(d_x), \qquad \operatorname{blockdiag}\Big(\sum'_x B_x\Big) = \sum'_x \operatorname{blockdiag}(B_x).$$

The same holds for block diagonal matrices with blocks of different sizes.

*Proof.* Each identity is item 2 of the lemma for a pair $(\varphi, \psi)$ of continuous additive maps. In each case the target is a space of matrices over $R$, which is Hausdorff as a product of Hausdorff spaces. For the transpose, $\varphi = \psi = (\cdot)^T$. Each entry of $A^T$ is an entry of $A$, so the transpose is continuous, and $(A^T)^T = A$. For the diagonal, $\varphi = \operatorname{diag}$ and $\psi(A) = (A_{ii})_i$. Each entry of $\operatorname{diag}(d)$ is an entry of $d$ or the constant $0$, so $\varphi$ is continuous, and $\psi(\operatorname{diag}(d)) = d$. For the block diagonal map, $\psi$ takes the diagonal blocks: $\psi(C)_k$ has the entry $C_{(i, k), (j, k)}$ at $(i, j)$. Again each entry of $\varphi(B)$ is an entry of $B$ or $0$, each entry of $\psi(C)$ is an entry of $C$, and $\psi \circ \varphi = \mathrm{id}$. The maps are additive, since addition of matrices is entrywise. For blocks of different sizes, the same choice of $\psi$ works with the pairs $(k, i)$ as indices. $\square$

The theorem holds for all families, summable or not. This is the reason for the use of the left inverse: without it, the value $0$ of a sum that does not converge on one side could differ from the other side.

::: mathlib
`Matrix.transpose_tsum` · `Mathlib.Topology.Instances.Matrix`

For `[AddCommMonoid R] [TopologicalSpace R] [T2Space R]` and `f : X → Matrix m n R`, the result `(∑'[L] x, f x).transpose = ∑'[L] x, (f x).transpose`. The statements use a summation filter $L$ of Chapter 4, and the lemma holds for each $L$ with the same proof. The other cases are `Matrix.diagonal_tsum`, `Matrix.blockDiagonal_tsum` and `Matrix.blockDiagonal'_tsum`, with decidable equality on the index of the diagonal or of the blocks. The summability halves are `summable_matrix_transpose`, `summable_matrix_diagonal` and `summable_matrix_blockDiagonal`, stated as equivalences, and the sums with a given value are `HasSum.matrix_transpose`, `HasSum.matrix_diagonal` and `HasSum.matrix_blockDiagonal`.

<?decl Matrix.transpose_tsum?>
:::

### Examples

**Example (The orthogonal group is compact).** Let $O(n)$ be the set of real matrices $A$ with $A^T A = I$. The map $A \mapsto A^T A$ is continuous, since its entries are polynomials, and $\{I\}$ is closed. So $O(n)$ is closed in $M_n(\mathbb{R})$. The columns of $A \in O(n)$ are unit vectors, so $|A_{ij}| \le 1$ for all $i$ and $j$. So $O(n) \subseteq [-1, 1]^{n \times n}$, and this set is compact by item 1 of Proposition (Sets of matrices). A closed subset of a compact set is compact, so $O(n)$ is compact. The same argument shows that the unitary group $U(n)$ is compact, with the closed disc in place of $[-1, 1]$.

**Example (Positive matrices form an open set).** Let $P$ be the set of real $n \times n$ matrices with all entries strictly positive. Then $P = S^{n \times n}$ with $S = (0, \infty)$, which is open in $\mathbb{R}$. By item 2 of Proposition (Sets of matrices), $P$ is open in $M_n(\mathbb{R})$. So a small change of a positive matrix gives a positive matrix, which is the start of the perturbation theory of the Perron eigenvalue. The set of matrices with entries in $[0, \infty)$ is closed but not open, since $0$ can change to a negative entry.

**Example (The inverse of a matrix).** Let $R$ be a commutative topological ring. On the set of invertible matrices, Cramer's rule gives $A^{-1} = (\det A)^{-1} \operatorname{adj}(A)$. The adjugate is continuous by Proposition (The adjugate is continuous), and $\det$ is continuous. So $A \mapsto A^{-1}$ is continuous on the invertible matrices if the inversion of $R^\times$ is continuous. For a topological field this is the last part of Theorem (Matrices) of Section 1. For the ring $\mathbb{Z}_p$ of Chapter 3, the units are open and the inversion of units is continuous, so the inverse of matrices over $\mathbb{Z}_p$ is continuous too.

**Example (The exponential of a diagonal matrix).** Let $d = (d_1, \dots, d_n) \in \mathbb{R}^n$ and $D = \operatorname{diag}(d)$. Then $D^k = \operatorname{diag}(d^k)$ with $d^k = (d_1^k, \dots, d_n^k)$. By Theorem (Sums of matrices),
$$\exp(D) = \sum_{k \ge 0} \frac{D^k}{k!} = \sum_{k \ge 0} \operatorname{diag}\Big(\frac{d^k}{k!}\Big) = \operatorname{diag}\Big(\sum_{k \ge 0} \frac{d^k}{k!}\Big) = \operatorname{diag}(e^{d_1}, \dots, e^{d_n}).$$
The last sum is computed in each coordinate of $\mathbb{R}^n$. In the same way, $\exp(A^T) = \exp(A)^T$ for each real matrix $A$, because $(A^T)^k = (A^k)^T$, and the exponential of a block diagonal matrix is the block diagonal matrix of the exponentials of the blocks.

**Remark (Common errors).** A first error is to use item 2 of Proposition (Sets of matrices) for infinite index types. A second error is to think that the identities of Theorem (Sums of matrices) need summability. They do not, but the identity for the trace does: in `Matrix.trace_tsum` the hypotheses are `ContinuousAdd R` and `Summable f L`. The trace has no additive left inverse, so the lemma on maps with a left inverse does not apply.

### The library around it

The module `Mathlib.Topology.Instances.Matrix` has a continuity lemma for most operations on matrices. The basic lemmas are `continuous_matrix`, which proves continuity entry by entry, and `Continuous.matrix_elem`, which gives the continuity of one entry. With them come `Continuous.matrix_mul`, `Continuous.matrix_transpose`, `Continuous.matrix_diagonal`, `Continuous.matrix_blockDiagonal` and `Continuous.matrix_adjugate`. A map $f : R \to S$ acts on matrices entry by entry, and `Topology.IsOpenEmbedding.matrix_map` states that an open embedding $f$ gives an open embedding of matrices with finite index types.

For sums, there are three forms of each result: the sum with a given value (`HasSum.matrix_diagonal`), the summability (`Summable.matrix_diagonal`, and the equivalence `summable_matrix_diagonal`) and the value of `tsum` (`Matrix.diagonal_tsum`). The conjugate transpose has the same results under `ContinuousStar R`, for example `Matrix.conjTranspose_tsum`. The inverse maps of the theorem also commute with sums: `HasSum.matrix_diag` and `Summable.matrix_blockDiag` take the diagonal and the diagonal blocks. These lemmas are the base of the results on Hermitian matrices, for example `Matrix.IsHermitian.tsum`.

The groups of matrices are in `Mathlib.Topology.Algebra.Group.Matrix`, with `Matrix.SpecialLinearGroup.isTopologicalGroup`. The exponential of a matrix is a case of `NormedSpace.exp` of Volume 16.

### Exercises

1. (A) Show that the set of real $n \times n$ matrices with all entries in $[0, 1]$ is compact, and that the set of matrices with all entries in $(0, 1)$ is open.
2. (A) Show that the set of stochastic matrices, the matrices with entries in $[0, 1]$ and with the sum $1$ in each row, is compact.
3. (B) Let $R^{\mathbb{N} \times \mathbb{N}}$ have the product topology and $S = (0, 1) \subseteq \mathbb{R}$. Show that $S^{\mathbb{N} \times \mathbb{N}}$ is not open.
4. (B) Let $A$ be a real $n \times n$ matrix. Show that $\operatorname{adj}(A)$ is the limit of $\det(A + tI)(A + tI)^{-1}$ as $t \to 0$ with $t \ne 0$. *Hint:* $A + tI$ is invertible for all small $t \ne 0$.
5. (B) Let $(A_k)$ be a family of real matrices. Show that $\operatorname{tr}(\sum'_k A_k) = \sum'_k \operatorname{tr}(A_k)$ if the family is summable. Give a family of $2 \times 2$ matrices that is not summable but whose traces are summable.
6. (C) Let $M$ and $N$ be commutative monoids with topologies and $\varphi : M \to N$ an additive topological embedding with closed image. Show that $\varphi(\sum'_i f(i)) = \sum'_i \varphi(f(i))$ when $N$ is Hausdorff, with no left inverse.

### Notes and history

The topology of entries on matrices is the topology of the norms on $M_n(\mathbb{R})$, and all norms on this space of finite dimension give it, by Section 3 of this chapter. The compactness of the orthogonal and unitary groups is the start of the theory of compact Lie groups, and the theory of the representations of these groups uses it. The exponential of a matrix, and its computation for diagonal and block diagonal matrices through the Jordan form, is the classical method to solve linear systems of differential equations.

### Reference

<?reference?>
