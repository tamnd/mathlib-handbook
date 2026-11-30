---
title: Submatrices, reindexing and matrices of matrices
kind: theory
modules:
  - Mathlib.LinearAlgebra.Matrix.Defs
  - Mathlib.Data.Matrix.Composition
  - Mathlib.LinearAlgebra.Matrix.Unique
  - Mathlib.LinearAlgebra.Matrix.Ideal
  - Mathlib.LinearAlgebra.Matrix.Module
  - Mathlib.LinearAlgebra.Matrix.Circulant
  - Mathlib.Data.Matrix.Reflection
explains:
  E2: [Matrix.submatrix, Matrix.reindex, Set.matrix, Matrix.comp, Matrix.compAddEquiv, Matrix.compLinearEquiv, Matrix.compAlgEquiv, Matrix.uniqueAlgEquiv, TwoSidedIdeal.orderIsoMatrix, LinearMap.mapMatrixModule, Matrix.circulant_mul, Matrix.etaExpand, Matrix.transposeᵣ, Matrix.dotProductᵣ, Matrix.mulᵣ, Matrix.mulVecᵣ, Matrix.vecMulᵣ]
  E1: auto
lower:
  Matrix.submatrix: "a basic construction whose content is the rule Matrix.submatrix_apply, an entry of the submatrix is an entry of the matrix"
  Matrix.reindex: "the special case of Matrix.submatrix for two equivalences of the index types, see Matrix.reindex_apply"
  Set.matrix: "a notation for the set of matrices with all entries in a given set, characterized by Set.mem_matrix"
  Matrix.comp: "a change of the index types with no mathematical content beyond the formula Matrix.comp_apply"
  Matrix.compAddEquiv: "the additive form of the equivalence Matrix.comp, true because addition is entrywise"
  Matrix.compLinearEquiv: "the linear form of the equivalence Matrix.comp, true because scalar multiplication is entrywise"
  Matrix.compAlgEquiv: "the algebra form of the ring equivalence Matrix.compRingEquiv"
  Matrix.uniqueAlgEquiv: "the algebra form of Matrix.uniqueRingEquiv: a matrix with one entry is its entry"
  TwoSidedIdeal.orderIsoMatrix: "an order version of the bijection TwoSidedIdeal.equivMatrix between the ideals of a ring and of its matrix ring"
  LinearMap.mapMatrixModule: "the map of columns induced by a linear map, linear for the action Matrix.Module.matrixModule"
  Matrix.circulant_mul: "a short computation with a change of the summation index; the main consequence Matrix.circulant_mul_comm is lowered with it"
  Matrix.etaExpand: "a tool for proofs by unfolding, used only through Matrix.etaExpand_eq"
  Matrix.transposeᵣ: "a copy of Matrix.transpose that unfolds on explicit matrices, used only through Matrix.transposeᵣ_eq"
  Matrix.dotProductᵣ: "a copy of dotProduct that unfolds on explicit vectors, used only through Matrix.dotProductᵣ_eq"
  Matrix.mulᵣ: "a copy of the matrix product that unfolds on explicit matrices, used only through Matrix.mulᵣ_eq"
  Matrix.mulVecᵣ: "a copy of Matrix.mulVec that unfolds on explicit matrices, used only through Matrix.mulVecᵣ_eq"
  Matrix.vecMulᵣ: "a copy of Matrix.vecMul that unfolds on explicit matrices, used only through Matrix.vecMulᵣ_eq"
families: []
requires: [V07.C01, V06]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Submatrices, reindexing and matrices of matrices

### Overview

A matrix in Mathlib is a function of two indices. So the usual operations on the shape of a matrix are compositions of functions. Delete a row, repeat a column, or put the rows in a new order: each operation composes the matrix with a map of the row indices and a map of the column indices. This one construction is the submatrix. When the two maps are bijections, the result is a reindexing, and it does not lose information.

A second change of shape is the passage from a matrix of matrices to one large matrix. An $I \times J$ matrix whose entries are $K \times L$ matrices has $|I| |J| |K| |L|$ entries in total. They form an $(I \times K) \times (J \times L)$ matrix. For square matrices, this equivalence respects the product, so $\operatorname{M}_I(\operatorname{M}_J(R)) \cong \operatorname{M}_{I \times J}(R)$ as rings. Section 5 introduced it as `Matrix.compRingEquiv`. This section gives its other forms and two applications: the ideals of a matrix ring, and the modules of columns over a matrix ring.

The section ends with two topics that also change the form of a matrix and not its value. The product of two circulant matrices is circulant. And for the explicit matrices of `Fin m` by `Fin n`, Mathlib has copies of the product, the transpose and the dot product that unfold to explicit formulas.

### Definitions

**Definition (Submatrix).** Let $A$ be an $m \times n$ matrix with entries in $\alpha$, and let $r : l \to m$ and $c : o \to n$ be maps. The submatrix $A[r, c]$ is the $l \times o$ matrix with the entry $A_{r(i), c(j)}$ at $(i, j)$.

The maps $r$ and $c$ need not be injective. So a submatrix can repeat a row or a column. With an injective $r$ and $c$ it is a submatrix in the usual sense, a choice of some rows and some columns. With $r = \mathrm{id}$ and $c = \mathrm{id}$ it is $A$ (`Matrix.submatrix_id_id`).

::: mathlib
`Matrix.submatrix` · `Mathlib.LinearAlgebra.Matrix.Defs`

`A.submatrix r c` is the matrix `fun i j => A (r i) (c j)`. The rule `Matrix.submatrix_apply` states this formula, and `Matrix.submatrix_submatrix` composes two submatrices.

<?decl Matrix.submatrix?>
:::

**Definition (Reindexing).** For equivalences $e_m : m \simeq l$ and $e_n : n \simeq o$, the reindexing sends an $m \times n$ matrix $A$ to the $l \times o$ matrix $A[e_m^{-1}, e_n^{-1}]$. Its entry at $(i, j)$ is $A_{e_m^{-1}(i), e_n^{-1}(j)}$.

::: mathlib
`Matrix.reindex` · `Mathlib.LinearAlgebra.Matrix.Defs`

`Matrix.reindex eₘ eₙ : Matrix m n α ≃ Matrix l o α` is an equivalence of types. By `Matrix.reindex_apply`, it is `M.submatrix eₘ.symm eₙ.symm`. Section 6 gives its linear form `Matrix.reindexLinearEquiv`.

<?decl Matrix.reindex?>
:::

**Definition (Matrices with entries in a set).** For a set $S \subseteq \alpha$, the set $\operatorname{M}_{m \times n}(S)$ contains the $m \times n$ matrices with all entries in $S$.

::: mathlib
`Set.matrix` · `Mathlib.LinearAlgebra.Matrix.Defs`

`S.matrix : Set (Matrix m n α)`. The rule `Set.mem_matrix` states `M ∈ S.matrix ↔ ∀ i j, M i j ∈ S`.

<?decl Set.matrix?>
:::

**Definition (Matrix of matrices as one matrix).** Let $M$ be an $I \times J$ matrix whose entries $M_{ij}$ are $K \times L$ matrices over $R$. The $(I \times K) \times (J \times L)$ matrix $\operatorname{comp}(M)$ has the entry $(M_{ij})_{kl}$ at $((i, k), (j, l))$.

The inverse map cuts an $(I \times K) \times (J \times L)$ matrix $N$ into the blocks $(N_{(i, k), (j, l)})_{k, l}$. So $\operatorname{comp}$ is a bijection.

::: mathlib
`Matrix.comp` · `Mathlib.Data.Matrix.Composition`

`Matrix.comp I J K L R : Matrix I J (Matrix K L R) ≃ Matrix (I × K) (J × L) R`. The formula for an entry is `Matrix.comp_apply`.

<?decl Matrix.comp?>
:::

**Definition (Copies that unfold).** For matrices indexed by `Fin m` and `Fin n`, Mathlib defines `Matrix.transposeᵣ`, `Matrix.dotProductᵣ`, `Matrix.mulᵣ`, `Matrix.mulVecᵣ` and `Matrix.vecMulᵣ`. They have the same values as the transpose, the dot product, the product, and the products with a column and with a row. They differ only in their definition: a recursion on the length of the vectors, in place of a sum over a finite type. The definition `Matrix.etaExpand A` writes the matrix $A$ again as the explicit table of its entries $A_{ij}$.

::: mathlib
`Matrix.etaExpand` · `Mathlib.Data.Matrix.Reflection`

`Matrix.etaExpand A` is the matrix `!![A 0 0, A 0 1, ...; ...]` of the entries of `A`. The rule `Matrix.etaExpand_eq` states `A.etaExpand = A`.

<?decl Matrix.etaExpand?>
:::

### Theorems and proofs

**Proposition (Rules for submatrices).** Let $A$ be an $m \times n$ matrix.

1. $A[r_1, c_1][r_2, c_2] = A[r_1 \circ r_2, c_1 \circ c_2]$.
2. $A[r, c]^{\mathsf{T}} = A^{\mathsf{T}}[c, r]$.
3. Let $M$ be $m \times n$ and $N$ be $n \times p$. If $e : o \to n$ is a bijection, then $M[e_1, e] \, N[e, e_3] = (M N)[e_1, e_3]$.

*Proof.* The first two rules hold entry by entry: both sides of the first have the entry $A_{r_1(r_2(i)), c_1(c_2(j))}$, and both sides of the second have the entry $A_{r(j), c(i)}$ at $(i, j)$. For the third, the entry of the left side at $(i, j)$ is $\sum_{k \in o} M_{e_1(i), e(k)} N_{e(k), e_3(j)}$. Since $e$ is a bijection, the substitution $k' = e(k)$ turns this sum into $\sum_{k' \in n} M_{e_1(i), k'} N_{k', e_3(j)} = (M N)_{e_1(i), e_3(j)}$. $\square$

In Mathlib these are `Matrix.submatrix_submatrix`, `Matrix.transpose_submatrix` and `Matrix.submatrix_mul`. The third rule fails without the bijection: if $e$ misses a value $k'$, the term of $k'$ is absent from the sum.

**Proposition (Reindexing is an equivalence).** The reindexing by $e_m$ and $e_n$ has the inverse the reindexing by $e_m^{-1}$ and $e_n^{-1}$. For square matrices and the same equivalence $e$ on both sides, it respects the product and the identity.

*Proof.* By the first rule for submatrices, the two reindexings in sequence give $A[e_m^{-1} \circ e_m, e_n^{-1} \circ e_n] = A[\mathrm{id}, \mathrm{id}] = A$. The product rule is the third rule for submatrices with the bijection $e^{-1}$ in the middle. $\square$

The inverse is `Matrix.reindex_symm`. The product rule gives the algebra equivalence `Matrix.reindexAlgEquiv` of Section 6.

**Proposition (Additive and linear forms).** The map $\operatorname{comp}$ respects addition. If a semiring $R_0$ acts on $R$, it respects the multiplication by the scalars of $R_0$.

*Proof.* The sum and the scalar multiple of matrices are computed entry by entry, both for the outer and for the inner matrices. So the entry of $\operatorname{comp}(M + M')$ at $((i, k), (j, l))$ is $(M_{ij})_{kl} + (M'_{ij})_{kl}$, and similarly for $a M$. $\square$

::: mathlib
`Matrix.compAddEquiv` · `Mathlib.Data.Matrix.Composition`

`Matrix.compAddEquiv I J K L R : Matrix I J (Matrix K L R) ≃+ Matrix (I × K) (J × L) R` is `Matrix.comp` as an additive equivalence. It needs only an addition on `R`.

<?decl Matrix.compAddEquiv?>
:::

::: mathlib
`Matrix.compLinearEquiv` · `Mathlib.Data.Matrix.Composition`

`Matrix.compLinearEquiv I J K L R R₀` is `Matrix.comp` as an `R₀`-linear equivalence, for an `R₀`-module `R`.

<?decl Matrix.compLinearEquiv?>
:::

**Theorem (Matrices of matrices).** Let $K$ be a commutative semiring, $R$ a $K$-algebra, and $I$ and $J$ finite types. Then $\operatorname{comp}$ is an isomorphism of $K$-algebras $\operatorname{M}_I(\operatorname{M}_J(R)) \cong \operatorname{M}_{I \times J}(R)$.

*Proof.* The product of $M$ and $N$ in $\operatorname{M}_I(\operatorname{M}_J(R))$ has at $(i, i')$ the block $\sum_{i''} M_{i i''} N_{i'' i'}$. Its entry at $(j, j')$ is $\sum_{i''} \sum_{j''} (M_{i i''})_{j j''} (N_{i'' i'})_{j'' j'}$. This is the sum over the pairs $(i'', j'')$ that defines the entry of $\operatorname{comp}(M) \operatorname{comp}(N)$ at $((i, j), (i', j'))$. So $\operatorname{comp}$ respects the product. It sends the identity to the identity (`Matrix.comp_one`), because the block $1_{ii'}$ is $I_J$ for $i = i'$ and $0$ otherwise. It is $K$-linear by the previous proposition, so it respects the scalars $c \cdot 1$. $\square$

::: mathlib
`Matrix.compAlgEquiv` · `Mathlib.Data.Matrix.Composition`

`Matrix.compAlgEquiv I J R K : Matrix I I (Matrix J J R) ≃ₐ[K] Matrix (I × J) (I × J) R`. Its ring part is `Matrix.compRingEquiv` of Section 5.

<?decl Matrix.compAlgEquiv?>
:::

**Corollary (A matrix with one entry).** If $m$ has exactly one element $\ast$, then $M \mapsto M_{\ast \ast}$ is an isomorphism of $R$-algebras $\operatorname{M}_m(A) \cong A$.

*Proof.* The map is bijective. The entry of $M N$ at $(\ast, \ast)$ is a sum with the single term $M_{\ast \ast} N_{\ast \ast}$. The identity matrix has the entry $1$, and $c \cdot 1$ has the entry $c \cdot 1$. $\square$

::: mathlib
`Matrix.uniqueAlgEquiv` · `Mathlib.LinearAlgebra.Matrix.Unique`

`Matrix.uniqueAlgEquiv : Matrix m m A ≃ₐ[R] A` for `[Unique m]`. By `Matrix.uniqueAlgEquiv_apply` it sends `M` to `M default`. Section 6 gives the ring form `Matrix.uniqueRingEquiv`.

<?decl Matrix.uniqueAlgEquiv?>
:::

**Theorem (Ideals of a matrix ring).** Let $R$ be a ring and $n$ a nonempty finite type. The map $I \mapsto \operatorname{M}_n(I)$ is an isomorphism of ordered sets from the two-sided ideals of $R$ to the two-sided ideals of $\operatorname{M}_n(R)$.

*Proof idea.* Let $E_{ij}$ be the matrix units of Section 5. For a matrix $A$, the product $E_{ki} A E_{jl}$ is $A_{ij} E_{kl}$. So a two-sided ideal $\mathfrak{J}$ of $\operatorname{M}_n(R)$ that contains $A$ contains $A_{ij} E_{kl}$ for all $k$ and $l$. Let $I$ be the set of the entries of the members of $\mathfrak{J}$. It is a two-sided ideal of $R$, and $\mathfrak{J} = \operatorname{M}_n(I)$, because each matrix is the sum of its entries times the matrix units. For the order, take for $x \in I$ the matrix with all entries $x$. It is in $\operatorname{M}_n(I')$ only if $x \in I'$. $\square$

::: mathlib
`TwoSidedIdeal.orderIsoMatrix` · `Mathlib.LinearAlgebra.Matrix.Ideal`

`TwoSidedIdeal.orderIsoMatrix : TwoSidedIdeal R ≃o TwoSidedIdeal (Matrix n n R)` for a `NonAssocRing R` and a nonempty `Fintype n`. Its bijection is `TwoSidedIdeal.equivMatrix` of Section 9.

<?decl TwoSidedIdeal.orderIsoMatrix?>
:::

**Proposition (Columns of elements of a module).** Let $f : M \to N$ be an $R$-linear map. The map $f^\iota : M^\iota \to N^\iota$ that applies $f$ to each entry of a column is linear over the ring $\operatorname{M}_\iota(R)$. It sends the identity to the identity and respects composition.

*Proof.* The matrix $A$ acts on a column $v$ by $(A v)_i = \sum_j A_{ij} v_j$ (Section 9). By the $R$-linearity of $f$, $f\big(\sum_j A_{ij} v_j\big) = \sum_j A_{ij} f(v_j)$, which is $(A f^\iota(v))_i$. The other two rules hold entry by entry. $\square$

::: mathlib
`LinearMap.mapMatrixModule` · `Mathlib.LinearAlgebra.Matrix.Module`

`f.mapMatrixModule ι : (ι → M) →ₗ[Matrix ι ι R] ι → N` is `LinearMap.compLeft f ι` with this stronger linearity. The rules `LinearMap.mapMatrixModule_id` and `LinearMap.mapMatrixModule_comp` make it a functor from the $R$-modules to the modules over `Matrix ι ι R`.

<?decl LinearMap.mapMatrixModule?>
:::

**Proposition (Products of circulant matrices).** Let $n$ be a finite additive group, and let $\operatorname{circ}(v)$ be the matrix with the entry $v(i - j)$ at $(i, j)$. Then $\operatorname{circ}(v) \operatorname{circ}(w) = \operatorname{circ}(\operatorname{circ}(v) w)$.

*Proof.* The entry of the left side at $(i, j)$ is $\sum_{k \in n} v(i - k) \, w(k - j)$. The map $k \mapsto k - j$ is a bijection of $n$. Put $k' = k - j$. Then $i - k = (i - j) - k'$, so the sum is $\sum_{k'} v((i - j) - k') \, w(k')$. This is the entry of the column $\operatorname{circ}(v) w$ at $i - j$, which is the entry of $\operatorname{circ}(\operatorname{circ}(v) w)$ at $(i, j)$. $\square$

::: mathlib
`Matrix.circulant_mul` · `Mathlib.LinearAlgebra.Matrix.Circulant`

`circulant v * circulant w = circulant (circulant v *ᵥ w)` for `[AddGroup n]`. The version for `Fin n`, which is not an additive group for `n = 0`, is `Matrix.Fin.circulant_mul`.

<?decl Matrix.circulant_mul?>
:::

**Proposition (The copies agree).** For matrices and vectors indexed by `Fin m` and `Fin n`, the copies that unfold have the same values as the usual operations: the transpose, the dot product, and the three products.

*Proof idea.* Each copy is defined by recursion on the number of rows or on the length of the vector. The proof is an induction that uses the splitting of a sum over `Fin (k + 1)` into the first term and a sum over `Fin k`. $\square$

::: mathlib
`Matrix.mulᵣ` · `Mathlib.Data.Matrix.Reflection`

`A.mulᵣ B` for `A : Matrix (Fin l) (Fin m) α` and `B : Matrix (Fin m) (Fin n) α`. The rule `Matrix.mulᵣ_eq` states `A.mulᵣ B = A * B`. On an explicit matrix written with `!![...]`, the left side unfolds by definition to the table of the entries.

<?decl Matrix.mulᵣ?>
:::

### Examples

**Example (A minor).** Let $A$ be a $3 \times 3$ matrix indexed by `Fin 3`. The map $\sigma_1 : \{0, 1\} \to \{0, 1, 2\}$ with $\sigma_1(0) = 0$ and $\sigma_1(1) = 2$ skips the value $1$. In Lean it is `(1 : Fin 3).succAbove`. The submatrix $A[\sigma_1, \sigma_1]$ deletes the row $1$ and the column $1$:
$$A = \begin{pmatrix} a & b & c \\ d & e & f \\ g & h & k \end{pmatrix}, \qquad A[\sigma_1, \sigma_1] = \begin{pmatrix} a & c \\ g & k \end{pmatrix}.$$
Chapter 4 uses these submatrices in the expansion of a determinant along a row.

**Example (Repeated rows).** Let $r : \{0, 1, 2\} \to \{0, 1\}$ be the map with the values $0, 0, 1$, and let $c = \mathrm{id}$. For $A = \begin{pmatrix} 1 & 2 \\ 3 & 4 \end{pmatrix}$, the submatrix $A[r, c]$ is the $3 \times 2$ matrix with the rows $(1, 2)$, $(1, 2)$ and $(3, 4)$. It has rank $2$ and three rows, so a submatrix can be larger than the matrix.

**Example (A $2 \times 2$ matrix of $2 \times 2$ matrices).** Let $I = J = \{1, 2\}$ and
$$M = \begin{pmatrix} X & Y \\ Z & W \end{pmatrix}, \qquad X = \begin{pmatrix} 1 & 2 \\ 3 & 4 \end{pmatrix}, \; Y = Z = 0, \; W = \begin{pmatrix} 5 & 6 \\ 7 & 8 \end{pmatrix}.$$
In the order $(1,1), (1,2), (2,1), (2,2)$ of the pairs of an outer and an inner index, the matrix $\operatorname{comp}(M)$ is
$$\begin{pmatrix} 1 & 2 & 0 & 0 \\ 3 & 4 & 0 & 0 \\ 0 & 0 & 5 & 6 \\ 0 & 0 & 7 & 8 \end{pmatrix}.$$
The outer index is the first component, so the blocks are in their usual places. Compare with `Matrix.blockDiagonal` of Section 10, where the index of the block is the second component.

**Example (Circulant matrices of size 3).** Let $n = \mathbb{Z}/3$, $v = (v_0, v_1, v_2)$ and $w = (1, 0, 0)$. Then $\operatorname{circ}(w)$ has the entry $1$ where $i - j = 0$, so it is the identity. The formula gives $\operatorname{circ}(v) \operatorname{circ}(w) = \operatorname{circ}(\operatorname{circ}(v) w)$, and $\operatorname{circ}(v) w$ is the first column $(v_0, v_1, v_2)$ of $\operatorname{circ}(v)$. So the formula gives $\operatorname{circ}(v)$ again, as it must. With $w = (0, 1, 0)$, the column $\operatorname{circ}(v) w$ is $(v_2, v_0, v_1)$, the second column of $\operatorname{circ}(v)$.

**Example (A product by unfolding).** In Lean, the statement `!![a, b; c, d] * !![e, f; g, h] = !![a * e + b * g, a * f + b * h; c * e + d * g, c * f + d * h]` follows from `(Matrix.mulᵣ_eq _ _).symm`. The left side of `Matrix.mulᵣ_eq` unfolds by definition to the right side of the statement, so no computation with sums over `Fin 2` is necessary.

### The library around it

- `Matrix.transposeᵣ`: the copy of the transpose that unfolds, with `Matrix.transposeᵣ_eq`.
- `Matrix.dotProductᵣ`: the copy of the dot product that unfolds, with `Matrix.dotProductᵣ_eq`.
- `Matrix.mulVecᵣ`: the copy of the product of a matrix and a column, with `Matrix.mulVecᵣ_eq`.
- `Matrix.vecMulᵣ`: the copy of the product of a row and a matrix, with `Matrix.vecMulᵣ_eq`.
- `Matrix.forall_iff` and `Matrix.exists_iff`: a statement for all matrices of `Fin m` by `Fin n` is a statement for all choices of $m n$ entries.
- `Matrix.submatrix_one_equiv`: the identity matrix reindexed by one equivalence on both sides is the identity.
- `Matrix.det_submatrix_equiv_self`: the determinant does not change under the same reindexing of rows and columns.
- `Matrix.circulant_mul_comm`: circulant matrices over a commutative ring commute, for a commutative group $n$.

### Exercises

1. (A) Write the submatrix $A[r, c]$ of the $3 \times 3$ matrix $A$ of the first example for $r = c$ the map $\{0, 1\} \to \{0, 1, 2\}$ with the values $1, 2$.
2. (A) Show that $A[r, c] + B[r, c] = (A + B)[r, c]$ and $(a A)[r, c] = a \, A[r, c]$.
3. (A) Compute $\operatorname{circ}(v) \operatorname{circ}(v)$ for $v = (0, 1, 0)$ over $\mathbb{Z}/3$, and check that it is $\operatorname{circ}(0, 0, 1)$.
4. (B) Give $3 \times 3$ matrices $M$, $N$ and a map $e : \{0, 1\} \to \{0, 1, 2\}$ such that $M[\mathrm{id}, e] \, N[e, \mathrm{id}] \ne M N$.
5. (B) Let $P$ be the $n \times n$ identity matrix reindexed by a permutation $\sigma$ on the rows and by the identity on the columns. Show that $P A = A[\sigma^{-1}, \mathrm{id}]$, so $P$ permutes the rows of $A$.
6. (B) Use the theorem on ideals to show that $\operatorname{M}_n(K)$ is a simple ring for a field $K$ and $n \ge 1$.
7. (B) Show that the two-sided ideal of $\operatorname{M}_2(\mathbb{Z})$ generated by $\begin{pmatrix} 2 & 0 \\ 0 & 0 \end{pmatrix}$ is $\operatorname{M}_2(2 \mathbb{Z})$.
8. (C) Show that the circulant matrices over a commutative ring, for a finite commutative group $n$, form a commutative subring of $\operatorname{M}_n(R)$ isomorphic to the group ring of $n$. Hint: send $\operatorname{circ}(v)$ to $\sum_k v(k) [k]$.

### Notes and history

The isomorphism $\operatorname{M}_I(\operatorname{M}_J(R)) \cong \operatorname{M}_{I \times J}(R)$ is the reason why block matrices multiply like matrices. With the theorem on ideals, it gives that $\operatorname{M}_n(D)$ is simple for a division ring $D$. The Wedderburn and Artin theorem states the converse for the simple rings that satisfy the descending chain condition on left ideals. The functor $M \mapsto M^n$ from the $R$-modules to the $\operatorname{M}_n(R)$-modules is an equivalence of categories, the first example of a Morita equivalence.

The copies that unfold are a device of the formal library, not of the mathematics. A proof assistant checks an equality by definition through the unfolding of definitions. A sum over a finite type does not unfold to an explicit sum in this way, but a recursion on the length of a vector does. So the copies turn a statement about explicit matrices into a check by definition.

### Reference

<?reference?>
