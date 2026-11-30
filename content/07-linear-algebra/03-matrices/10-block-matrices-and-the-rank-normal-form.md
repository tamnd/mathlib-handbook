---
title: Block matrices and the rank normal form
kind: theory
modules:
  - Mathlib.Data.Matrix.Block
  - Mathlib.LinearAlgebra.Matrix.Rank
  - Mathlib.LinearAlgebra.Matrix.Kronecker
explains:
  E3: [Matrix.exists_rank_normal_form]
  E2: [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.blockDiagonal, Matrix.blockDiag, Matrix.blockDiagonal', Matrix.blockDiag', Matrix.blockDiagonalRingHom, Matrix.blockDiagonal'RingHom, Matrix.kroneckerMapBilinear]
  E1: auto
lower:
  Matrix.toBlocks₁₁: "the API of the definition Matrix.fromBlocks: it extracts the upper left block, see Matrix.toBlocks_fromBlocks₁₁"
  Matrix.toBlocks₁₂: "the API of the definition Matrix.fromBlocks: it extracts the upper right block"
  Matrix.toBlocks₂₁: "the API of the definition Matrix.fromBlocks: it extracts the lower left block"
  Matrix.toBlocks₂₂: "the API of the definition Matrix.fromBlocks: it extracts the lower right block, see Matrix.toBlocks_fromBlocks₂₂"
  Matrix.blockDiagonal: "a construction of block matrices whose main rule is the product formula Matrix.blockDiagonal_mul"
  Matrix.blockDiag: "the left inverse of Matrix.blockDiagonal, see Matrix.blockDiag_blockDiagonal"
  Matrix.blockDiagonal': "a variant of Matrix.blockDiagonal for blocks of different sizes"
  Matrix.blockDiag': "the left inverse of Matrix.blockDiagonal', see Matrix.blockDiag'_blockDiagonal'"
  Matrix.blockDiagonalRingHom: "the ring map form of Matrix.blockDiagonal, from the product formula Matrix.blockDiagonal_mul"
  Matrix.blockDiagonal'RingHom: "the ring map form of Matrix.blockDiagonal', a variant of Matrix.blockDiagonalRingHom for blocks of different sizes"
  Matrix.kroneckerMapBilinear: "the bilinear form of Matrix.kroneckerMap, for a bilinear map of the entries"
families: []
requires: [V07.C02, V03]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Block matrices and the rank normal form

### Overview

A large matrix often has a structure that is clear only when it is cut into pieces. Cut the rows into two groups and the columns into two groups. Then the matrix becomes a $2 \times 2$ table of smaller matrices, the blocks. Many computations work block by block: the product of two block matrices has the same form as the product of two $2 \times 2$ matrices. A matrix whose blocks off the diagonal are zero is block diagonal. It describes a linear map that splits into independent maps on the pieces of a direct sum.

This section defines the blocks of a matrix and the block diagonal matrices, and it proves their rules for products. The main theorem is the rank normal form. Each matrix $A$ of rank $r$ over a field becomes, after multiplication by invertible matrices on the left and on the right, the block matrix
$$\begin{pmatrix} I_r & 0 \\ 0 & 0 \end{pmatrix}.$$
So the rank is the only invariant of a matrix under the equivalence $A \sim P A Q$. The proof combines the row reduction of Section 3 with the same reduction on the columns.

Section 5 introduced the block matrix `Matrix.fromBlocks`. This section adds the maps that cut a matrix into blocks, and the block diagonal constructions.

### Definitions

In this section the rows of a block matrix have the index set $n \sqcup o$ and the columns the index set $l \sqcup m$. Mathlib writes these disjoint unions as the sum types `n ⊕ o` and `l ⊕ m`.

**Definition (The four blocks).** Let $M$ be a matrix with the rows indexed by $n \sqcup o$ and the columns by $l \sqcup m$. Its four blocks are the matrices
$$M_{11} = (M_{i j})_{i \in n, j \in l}, \quad M_{12} = (M_{i j})_{i \in n, j \in m}, \quad M_{21} = (M_{i j})_{i \in o, j \in l}, \quad M_{22} = (M_{i j})_{i \in o, j \in m}.$$
So $M_{11}$ is the upper left block, $M_{12}$ the upper right block, $M_{21}$ the lower left block, and $M_{22}$ the lower right block. These four maps are inverse to the construction $\operatorname{fromBlocks}$ of Section 5.

::: mathlib
`Matrix.toBlocks₁₁` · `Mathlib.Data.Matrix.Block`

The upper left block `M.toBlocks₁₁ : Matrix n l α` of `M : Matrix (n ⊕ o) (l ⊕ m) α`. The other three blocks are `Matrix.toBlocks₁₂`, `Matrix.toBlocks₂₁` and `Matrix.toBlocks₂₂`. The lemma `Matrix.fromBlocks_toBlocks` says that the four blocks give back the matrix.

<?decl Matrix.toBlocks₁₁?>
:::

**Definition (Block diagonal matrix).** Let $(M_k)_{k \in o}$ be a family of $m \times n$ matrices. The block diagonal matrix $\operatorname{diag}(M_k)_{k \in o}$ has the rows indexed by $m \times o$ and the columns by $n \times o$, with the entries
$$\operatorname{diag}(M_k)_{(i, k), (j, k')} = \begin{cases} (M_k)_{i j} & \text{if } k = k', \\ 0 & \text{otherwise.} \end{cases}$$
The block number $k$ sits on the diagonal at the place $k$. All blocks have the same size.

::: mathlib
`Matrix.blockDiagonal` · `Mathlib.Data.Matrix.Block`

The matrix `Matrix.blockDiagonal M : Matrix (m × o) (n × o) α` for `M : o → Matrix m n α`. Note the order: the index of the block is the second component of the pair. The entries are `Matrix.blockDiagonal_apply`.

<?decl Matrix.blockDiagonal?>
:::

**Definition (Diagonal blocks).** For a matrix $M$ with the rows indexed by $m \times o$ and the columns by $n \times o$, the diagonal block $k$ is the $m \times n$ matrix $(M_{(i, k), (j, k)})_{i, j}$. The family of the diagonal blocks forgets all entries off the diagonal blocks.

::: mathlib
`Matrix.blockDiag` · `Mathlib.Data.Matrix.Block`

The family `M.blockDiag : o → Matrix m n α`. It is additive (`Matrix.blockDiag_add`) and commutes with the transpose (`Matrix.blockDiag_transpose`).

<?decl Matrix.blockDiag?>
:::

**Definition (Blocks of different sizes).** Let $(M_k)_{k \in o}$ be a family of matrices, where $M_k$ has the size $m_k \times n_k$. The block diagonal matrix has the rows indexed by the pairs $(k, i)$ with $i \in m_k$, and the columns by the pairs $(k, j)$ with $j \in n_k$. Its entry is $(M_k)_{i j}$ when the two pairs have the same first component $k$, and $0$ otherwise.

::: mathlib
`Matrix.blockDiagonal'` · `Mathlib.Data.Matrix.Block`

The matrix `Matrix.blockDiagonal' M` for `M : (i : o) → Matrix (m' i) (n' i) α`, indexed by the dependent pairs `(i : o) × m' i`. The index of the block is the first component here.

<?decl Matrix.blockDiagonal'?>
:::

**Definition (Diagonal blocks of different sizes).** For a matrix indexed by the pairs $(k, i)$ with $i \in m_k$ and $(k, j)$ with $j \in n_k$, the diagonal block $k$ is the $m_k \times n_k$ matrix of the entries at $((k, i), (k, j))$.

::: mathlib
`Matrix.blockDiag'` · `Mathlib.Data.Matrix.Block`

The family `M.blockDiag' : (k : o) → Matrix (m' k) (n' k) α`. The bundled additive map is `Matrix.blockDiag'AddMonoidHom`.

<?decl Matrix.blockDiag'?>
:::

**Definition (Kronecker map as a bilinear map).** Let $f : \alpha \times \beta \to \gamma$ be bilinear. For matrices $A$ of size $l \times m$ and $B$ of size $n \times p$, the Kronecker map of Section 8 gives the matrix with the entry $f(A_{i_1 j_1}, B_{i_2 j_2})$ at $((i_1, i_2), (j_1, j_2))$. The map $(A, B) \mapsto$ this matrix is bilinear. With $f$ the product, it is the Kronecker product $A \otimes B$, which is the block matrix with the blocks $A_{i j} B$.

::: mathlib
`Matrix.kroneckerMapBilinear` · `Mathlib.LinearAlgebra.Matrix.Kronecker`

For `f : α →ₗ[R] β →ₗ[S] γ`, the map `Matrix.kroneckerMapBilinear f : Matrix l m α →ₗ[R] Matrix n p β →ₗ[S] Matrix (l × n) (m × p) γ`. Its value is `Matrix.kroneckerMapBilinear_apply_apply`. The case of the product in an algebra is `Matrix.kroneckerBilinear`.

<?decl Matrix.kroneckerMapBilinear?>
:::

### Theorems and proofs

**Proposition (Blocks and block matrices).** For each matrix $M$ indexed by $(n \sqcup o) \times (l \sqcup m)$, $M = \operatorname{fromBlocks}(M_{11}, M_{12}, M_{21}, M_{22})$. For four matrices $A, B, C, D$ of the right sizes, the four blocks of $\operatorname{fromBlocks}(A, B, C, D)$ are $A$, $B$, $C$ and $D$.

*Proof.* An index of the rows lies either in $n$ or in $o$, and an index of the columns either in $l$ or in $m$. In each of the four cases, the two sides have the same entry by the definitions. $\square$

**Proposition (Products of block diagonal matrices).** Let $(M_k)$ be a family of $m \times n$ matrices and $(N_k)$ a family of $n \times p$ matrices, both indexed by a finite set $o$. Then
$$\operatorname{diag}(M_k) \, \operatorname{diag}(N_k) = \operatorname{diag}(M_k N_k).$$
Also $\operatorname{diag}(M_k) + \operatorname{diag}(M'_k) = \operatorname{diag}(M_k + M'_k)$, and the block diagonal matrix of the identity matrices is the identity.

*Proof.* The entry of the product at $((i, k), (s, k''))$ is $\sum_{(j, k')} \operatorname{diag}(M)_{(i, k), (j, k')} \operatorname{diag}(N)_{(j, k'), (s, k'')}$. A term is zero unless $k' = k$ and $k' = k''$. So the entry is $0$ for $k \ne k''$, and $\sum_j (M_k)_{i j} (N_k)_{j s} = (M_k N_k)_{i s}$ for $k = k''$. The sum and the identity are clear entry by entry. $\square$

**Corollary.** Let $m$ and $o$ be finite. The map $(M_k)_{k \in o} \mapsto \operatorname{diag}(M_k)$ is an injective ring map from the product ring $\prod_{k \in o} \operatorname{Mat}_m(R)$ to $\operatorname{Mat}_{m \times o}(R)$. The family of the diagonal blocks is a left inverse.

*Proof.* The proposition gives that the map keeps sums, products and the unit. The diagonal blocks of $\operatorname{diag}(M_k)$ are the matrices $M_k$, by the definition. So the map has a left inverse and is injective. $\square$

::: mathlib
`Matrix.blockDiagonalRingHom` · `Mathlib.Data.Matrix.Block`

The ring map `Matrix.blockDiagonalRingHom m o α : (o → Matrix m m α) →+* Matrix (m × o) (m × o) α`. The product rule behind it is `Matrix.blockDiagonal_mul`, and the left inverse is `Matrix.blockDiag_blockDiagonal`.

<?decl Matrix.blockDiagonalRingHom?>
:::

**Corollary.** For finite sets $m_k$, the map $(M_k)_{k \in o} \mapsto$ the block diagonal matrix with the blocks $M_k$ of the sizes $m_k \times m_k$ is an injective ring map from $\prod_k \operatorname{Mat}_{m_k}(R)$ to the square matrices indexed by the pairs $(k, i)$, $i \in m_k$.

*Proof.* The proof of the proposition works without change when the blocks have different sizes: a term of the product is zero unless the three pairs have the same first component. $\square$

::: mathlib
`Matrix.blockDiagonal'RingHom` · `Mathlib.Data.Matrix.Block`

The ring map `Matrix.blockDiagonal'RingHom m' α` for blocks of the sizes `m' i`. The product rule is `Matrix.blockDiagonal'_mul`, and the left inverse is `Matrix.blockDiag'_blockDiagonal'`.

<?decl Matrix.blockDiagonal'RingHom?>
:::

A block diagonal matrix has the determinant $\prod_k \det M_k$ (`Matrix.det_blockDiagonal`), by Chapter 4. The Kronecker product $A \otimes I$ is the block diagonal matrix with all blocks equal to $A$ (`Matrix.kronecker_one`).

The rank normal form needs one more fact on block matrices.

**Lemma.** The matrix $J_r = \begin{pmatrix} I_r & 0 \\ 0 & 0 \end{pmatrix}$ of size $m \times n$, with $r \le \min(m, n)$, has the rank $r$.

*Proof.* The first $r$ columns of $J_r$ are the standard vectors $e_1, \dots, e_r$ of $K^m$, and the other columns are zero. The vectors $e_1, \dots, e_r$ are independent, so the column space has the dimension $r$. $\square$

**Theorem (Rank normal form).** Let $K$ be a field and $A$ an $m \times n$ matrix over $K$ of rank $r$. There are an invertible $m \times m$ matrix $P$ and an invertible $n \times n$ matrix $Q$ with
$$P A Q = \begin{pmatrix} I_r & 0 \\ 0 & 0 \end{pmatrix}.$$

*Idea of the proof.* Row operations bring $A$ to a reduced echelon form, where each pivot column is a standard vector. Then column operations clear the other columns, and a permutation of the columns moves the pivot columns to the front.

*Proof.* Step 1: a reduced echelon form. By the theorem on row reduction of Section 3, there is an invertible $P_1$ such that $E = P_1 A$ is in row echelon form. It has $r$ nonzero rows, with the pivots in the columns $j_1 < \dots < j_r$, where $r = \operatorname{rank} A$. Multiply each row $i \le r$ by the inverse of its pivot. Then each pivot is $1$. Next, for $i = 1, \dots, r$ in this order, and for each row $h < i$, subtract $E_{h j_i}$ times the row $i$ from the row $h$. This makes the entry $(h, j_i)$ zero. The row $i$ is zero in the columns left of $j_i$, so it is zero in the columns $j_1, \dots, j_{i-1}$, and these columns do not change. At the end, the column $j_i$ is the standard vector $e_i$ for each $i$. Each step is an elementary row operation, which is the product on the left with an invertible matrix. So the result is $E' = P_2 A$ with $P_2$ invertible.

Step 2: clear the other columns. The rows $r + 1, \dots, m$ of $E'$ are zero. So a column $k$ that is not a pivot column is $E'_{\cdot k} = \sum_{i=1}^r E'_{i k} e_i = \sum_{i=1}^r E'_{i k} E'_{\cdot j_i}$. Let $N$ be the $n \times n$ matrix with the entry $E'_{i k}$ at $(j_i, k)$ for each $i \le r$ and each non-pivot column $k$, and $0$ elsewhere. The column $k$ of $E' N$ is $\sum_i E'_{i k} E'_{\cdot j_i}$ for a non-pivot $k$, and $0$ for a pivot column. So $E'(I - N)$ has the pivot columns of $E'$ and zero in all other columns. The nonzero entries of $N$ lie in pivot rows and non-pivot columns. A product $N_{a b} N_{b c}$ needs $b$ to be a non-pivot column and a pivot row index at the same time, which is impossible. So $N^2 = 0$, and $(I - N)(I + N) = I$. So $Q_1 = I - N$ is invertible.

Step 3: move the pivot columns. Let $Q_2$ be the permutation matrix that moves the column $j_i$ to the place $i$ for $i \le r$, and the other columns to the places $r + 1, \dots, n$. It is invertible, with the inverse $Q_2^{\mathsf{T}}$. The matrix $E' Q_1 Q_2$ has the columns $e_1, \dots, e_r$ in the first $r$ places and zero columns after them. This is the block matrix $J_r$.

So $P = P_2$ and $Q = Q_1 Q_2$ satisfy $P A Q = J_r$. The size $r$ of the identity block is the rank of $A$, by Step 1. The lemma confirms this: the rank does not change under the products with $P$ and $Q$, by Section 3, and $J_r$ has the rank $r$. $\square$

**Corollary (Equivalence of matrices).** Two $m \times n$ matrices $A$ and $B$ over a field satisfy $B = P A Q$ for some invertible $P$ and $Q$ if and only if $\operatorname{rank} A = \operatorname{rank} B$.

*Proof.* If $B = P A Q$, then the ranks agree by Section 3. Conversely, if both ranks are $r$, then $P A Q = J_r = P' B Q'$ for invertible matrices by the theorem. So $B = P'^{-1} P A Q Q'^{-1}$. $\square$

::: mathlib
`Matrix.exists_rank_normal_form` · `Mathlib.LinearAlgebra.Matrix.Rank`

Mathlib states the theorem for a square matrix `M : Matrix m m R` over a field. It gives `V`, `U` with `IsUnit V` and `IsUnit U`, and an equivalence `e : m ≃ Fin M.rank ⊕ Fin (Fintype.card m - M.rank)`, with `V * M * U = (fromBlocks 1 0 0 0).submatrix e e`. The equivalence `e` is needed because the index type `m` is not a sum type. The proof starts from `Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec`, which writes `M` as a product of transvections, a diagonal matrix and transvections, and then scales the nonzero diagonal entries to $1$.

<?decl Matrix.exists_rank_normal_form?>
:::

### Examples

**Example (A rank normal form).** Let
$$A = \begin{pmatrix} 1 & 2 & 3 \\ 4 & 5 & 6 \\ 7 & 8 & 9 \end{pmatrix}$$
over $\mathbb{Q}$. Section 3 reduces it to the echelon form with the rows $(1, 2, 3)$, $(0, -3, -6)$ and $(0, 0, 0)$, so $\operatorname{rank} A = 2$. Multiply the row $2$ by $-1/3$: it becomes $(0, 1, 2)$. Subtract twice the row $2$ from the row $1$: it becomes $(1, 0, -1)$. The reduced form is
$$E' = \begin{pmatrix} 1 & 0 & -1 \\ 0 & 1 & 2 \\ 0 & 0 & 0 \end{pmatrix} = P A, \qquad P = \begin{pmatrix} -5/3 & 2/3 & 0 \\ 4/3 & -1/3 & 0 \\ 1 & -2 & 1 \end{pmatrix}.$$
Check the first row: $-\tfrac{5}{3}(1, 2, 3) + \tfrac{2}{3}(4, 5, 6) = (1, 0, -1)$. The third row of $P$ gives $(1, 2, 3) - 2(4, 5, 6) + (7, 8, 9) = 0$. The pivot columns are $1$ and $2$. The column $3$ is $-e_1 + 2 e_2$, so $N$ has the entries $-1$ at $(1, 3)$ and $2$ at $(2, 3)$, and
$$Q = I - N = \begin{pmatrix} 1 & 0 & 1 \\ 0 & 1 & -2 \\ 0 & 0 & 1 \end{pmatrix}.$$
The column $3$ of $E' Q$ is $E'(1, -2, 1)^{\mathsf{T}} = (1 - 1, -2 + 2, 0) = 0$. So $P A Q = \operatorname{diag}(1, 1, 0) = J_2$. The determinant of $P$ is $\det \begin{pmatrix} -5/3 & 2/3 \\ 4/3 & -1/3 \end{pmatrix} = \tfrac{5}{9} - \tfrac{8}{9} = -\tfrac{1}{3} \ne 0$, so $P$ is invertible.

**Example (Powers of a block diagonal matrix).** Let $B_1 = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ and $B_2 = (2)$. The block diagonal matrix with these blocks of the sizes $2$ and $1$ is
$$M = \begin{pmatrix} 1 & 1 & 0 \\ 0 & 1 & 0 \\ 0 & 0 & 2 \end{pmatrix}.$$
The ring map of blocks of different sizes gives $M^k = \operatorname{diag}(B_1^k, B_2^k)$. Since $B_1^k = \begin{pmatrix} 1 & k \\ 0 & 1 \end{pmatrix}$ by induction, $M^k$ has the rows $(1, k, 0)$, $(0, 1, 0)$ and $(0, 0, 2^k)$.

**Example (The order of the indices).** Let $A = \begin{pmatrix} 1 & 2 \\ 3 & 4 \end{pmatrix}$. The Kronecker product $A \otimes I_2$ has the entry $A_{i_1 j_1} \delta_{i_2 j_2}$ at $((i_1, i_2), (j_1, j_2))$. In the order $(1,1), (1,2), (2,1), (2,2)$ of the pairs, it is
$$A \otimes I_2 = \begin{pmatrix} 1 & 0 & 2 & 0 \\ 0 & 1 & 0 & 2 \\ 3 & 0 & 4 & 0 \\ 0 & 3 & 0 & 4 \end{pmatrix}.$$
This matrix is not block diagonal in this order. In the order $(1,1), (2,1), (1,2), (2,2)$, where the second component changes last, it is $\operatorname{diag}(A, A)$. This is why `Matrix.blockDiagonal` puts the index of the block in the second component of the pair: then `Matrix.kronecker_one` holds with no reindexing.

**Counterexample (The field is needed).** Over $\mathbb{Z}$, the $1 \times 1$ matrix $(2)$ is not equivalent to $(1)$ or to $(0)$. The invertible $1 \times 1$ integer matrices are $(1)$ and $(-1)$, so $P (2) Q = (\pm 2)$.

### The library around it

The constructions are in `Mathlib.Data.Matrix.Block`, and the rank normal form is in `Mathlib.LinearAlgebra.Matrix.Rank`.

- `Matrix.toBlocks₁₂`: the upper right block `Matrix n m α` of a matrix indexed by `(n ⊕ o) × (l ⊕ m)`.
- `Matrix.toBlocks₂₁`: the lower left block `Matrix o l α`.
- `Matrix.toBlocks₂₂`: the lower right block `Matrix o m α`, with `Matrix.toBlocks_fromBlocks₂₂`.
- `Matrix.toBlock`: the submatrix on the rows and the columns that satisfy two predicates, a block for any partition.
- `Matrix.blockDiagonal_transpose`, `Matrix.blockDiagonal_pow` and `Matrix.blockDiagonal_diagonal`: the transpose, the powers and the diagonal case of a block diagonal matrix.
- `Matrix.det_blockDiagonal` and `Matrix.det_fromBlocks_zero₂₁`: the determinants of block diagonal and block triangular matrices, from Chapter 4.

### Exercises

1. (A) Find invertible $P$ and $Q$ with $P A Q = J_1$ for $A = \begin{pmatrix} 1 & 2 \\ 2 & 4 \end{pmatrix}$ over $\mathbb{Q}$.
2. (A) Write the four blocks of the $3 \times 3$ matrix $A$ of the first example for the partition of the rows and of the columns into $\{1\}$ and $\{2, 3\}$.
3. (B) Show that a block diagonal matrix $\operatorname{diag}(M_k)$ of square blocks is invertible if and only if each block $M_k$ is invertible. Hint: use the ring map and its left inverse.
4. (B) Show that an $m \times n$ matrix over a field has the rank $r$ if and only if it is a sum of $r$ matrices of rank $1$ and not a sum of fewer. Hint: $J_r = E_{11} + \dots + E_{rr}$.
5. (B) Show that each $m \times n$ matrix $A$ of rank $r$ over a field is a product $A = B C$ with $B$ of size $m \times r$ and $C$ of size $r \times n$, both of rank $r$. Hint: factor $J_r$.
6. (B) Show that two $n \times n$ matrices over a field with $A B = 0$ satisfy $\operatorname{rank} A + \operatorname{rank} B \le n$. Hint: bring $A$ to the normal form and look at the rows of $Q^{-1} B$.
7. (C) Show that over $\mathbb{Z}$ the matrix $\operatorname{diag}(2, 3)$ is equivalent to $\operatorname{diag}(1, 6)$, but not to $\operatorname{diag}(1, 1)$. Hint: for the first claim, use $3 - 2 = 1$; for the second, use the determinant.

### Notes and history

The rank normal form is also the canonical form of a matrix under equivalence. It shows that a linear map between two finite dimensional spaces is determined, up to the choice of bases in the source and in the target, by its rank. The similarity relation $A \sim P^{-1} A P$ uses the same basis on both sides, and it has many more classes. Chapter 5 studies them through the eigenvalues. Over a principal ideal domain, the analogue of the rank normal form is the Smith normal form. Chapter 7 treats the related structure theorem for finitely generated modules.

### Reference

<?reference?>
