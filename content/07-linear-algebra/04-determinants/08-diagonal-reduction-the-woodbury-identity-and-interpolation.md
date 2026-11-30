---
title: Reduction to diagonal form, the Woodbury identity and Lagrange interpolation
kind: theory
modules:
  - Mathlib.LinearAlgebra.Matrix.Transvection
  - Mathlib.LinearAlgebra.Matrix.Invertible
  - Mathlib.LinearAlgebra.Lagrange
explains:
  E3: [Matrix.Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal, Matrix.invOf_add_mul_mul, Lagrange.interpolate]
  E2: [Matrix.invertibleConjTranspose, Matrix.isUnit_transpose, Matrix.isUnit_conjTranspose]
  E1: auto
lower:
  Matrix.invertibleConjTranspose: "an instance whose two equations follow from the conjugate transpose of a product"
  Matrix.isUnit_transpose: "a two-line consequence of Matrix.invertibleTranspose and the double transpose"
  Matrix.isUnit_conjTranspose: "the same argument as Matrix.isUnit_transpose with the conjugate transpose"
families: []
requires: [V07.C03, V06, V03]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Reduction to diagonal form, the Woodbury identity and Lagrange interpolation

### Overview

Sections 3, 4 and 7 of this chapter describe three tools of the library with proof sketches. This section gives the full proofs. The first tool reduces each square matrix over a field to a diagonal matrix by transvections, the row and column operations that add a multiple of one row or column to another. It gives a second way to compute a determinant and a principle of induction on matrices. The second tool is the Woodbury identity, a formula for the inverse of a matrix after a change of low rank. The third is the interpolation polynomial of Lagrange, the polynomial of least degree with given values at given points.

The three results share one theme: an explicit formula that the determinant theory of Sections 1 and 2 makes possible. The reduction to diagonal form uses that a transvection has determinant $1$. The Woodbury identity is a computation in the ring of matrices. Lagrange interpolation inverts the evaluation map, whose matrix is the Vandermonde matrix of Section 2.

### Definitions

The transvection $T_{ij}(c)$, for indices $i \neq j$ and a scalar $c$, is the matrix $I + c E_{ij}$, where $E_{ij}$ is the matrix unit of Chapter 3, as in Section 3. The two rules of multiplication are these. The product $T_{ij}(c) M$ is $M$ with $c$ times the row $j$ added to the row $i$. The product $M T_{ij}(c)$ is $M$ with $c$ times the column $i$ added to the column $j$. Both rules come from $(E_{ij} M)_{kl} = \delta_{ki} M_{jl}$ and $(M E_{ij})_{kl} = M_{ki} \delta_{jl}$. Also $T_{ij}(c) T_{ij}(-c) = I$, since $E_{ij} E_{ij} = 0$ for $i \neq j$.

**Definition (Lagrange interpolation).** Let $F$ be a field, $s$ a finite set of indices and $v : s \to F$ injective, the nodes. For $i \in s$, the Lagrange basis polynomial is
$$L_i = \prod_{j \in s,\, j \neq i} \frac{X - v_j}{v_i - v_j}.$$
For values $r = (r_i)_{i \in s}$ in $F$, the interpolation polynomial is $\operatorname{interp}(r) = \sum_{i \in s} r_i L_i$.

The motivation is to find a polynomial with prescribed values $r_i$ at the nodes $v_i$, with a formula that needs no linear system. The first properties: the denominators $v_i - v_j$ are not zero, since $v$ is injective. Each $L_i$ has degree $|s| - 1$, as a product of $|s| - 1$ factors of degree $1$. The value $L_i(v_j)$ is $0$ for $j \neq i$, since the factor $X - v_j$ vanishes, and $L_i(v_i) = 1$, since each factor is $1$ at $v_i$. The map $r \mapsto \operatorname{interp}(r)$ is linear in $r$.

::: mathlib
`Lagrange.interpolate` · `Mathlib.LinearAlgebra.Lagrange`

The linear map `Lagrange.interpolate s v : (ι → F) →ₗ[F] F[X]` for a finite set `s : Finset ι` and nodes `v : ι → F`. The value is `Lagrange.interpolate_apply`, the sum of `C (r i) * Lagrange.basis s v i` over `s`. The injectivity of the nodes is not part of the definition; the lemmas ask for `Set.InjOn v s`.

<?decl Lagrange.interpolate?>
:::

### Theorems and proofs

**Theorem (Reduction to diagonal form).** Let $K$ be a field and $M$ an $n \times n$ matrix over $K$. There are products $L$ and $L'$ of transvections and a diagonal matrix $D$ with $L M L' = D$.

*Proof.* Induction on $n$. For $n \le 1$, $M$ is diagonal, and $L = L' = I$, the empty products. Let $n \ge 2$, and assume the claim for the size $n - 1$. Write $d = M_{nn}$ for the corner entry.

Step 1: make the corner entry nonzero, if the last row or the last column of $M$ has a nonzero entry. If $d \neq 0$, there is nothing to do. If $d = 0$ and $M_{in} \neq 0$ for some $i < n$, replace $M$ by $T_{ni}(1) M$. This adds the row $i$ to the row $n$, and the new corner entry is $0 + M_{in} \neq 0$. If $d = 0$ and the last column is zero, but $M_{nj} \neq 0$ for some $j < n$, replace $M$ by $M T_{jn}(1)$. This adds the column $j$ to the column $n$, and the new corner entry is $0 + M_{nj} \neq 0$. If the last row and the last column are zero, go to Step 3 with $N$ the upper left block of size $n - 1$ and $d = 0$.

Step 2: clear the last column and the last row. Now $d = M_{nn} \neq 0$. For each $i < n$, multiply on the left by $T_{in}(-M_{in}/d)$. This subtracts $M_{in}/d$ times the row $n$ from the row $i$, so the entry $(i, n)$ becomes $M_{in} - (M_{in}/d) d = 0$, and the row $n$ does not change. After these steps the last column is zero above the corner. For each $j < n$, multiply on the right by $T_{nj}(-M_{nj}/d)$. This subtracts $M_{nj}/d$ times the column $n$ from the column $j$. The entry $(n, j)$ becomes $0$, and the entries $(i, j)$ with $i < n$ do not change, since the column $n$ is zero there. The column $n$ does not change. The result has the block form
$$\begin{pmatrix} N & 0 \\ 0 & d \end{pmatrix}$$
with an $(n - 1) \times (n - 1)$ matrix $N$.

Step 3: apply the induction to $N$. There are products $L_0$ and $L_0'$ of transvections of size $n - 1$ and a diagonal $D_0$ with $L_0 N L_0' = D_0$. A transvection $T_{ij}(c)$ of size $n - 1$ gives the transvection $T_{ij}(c)$ of size $n$ with the same $i, j < n$, and this matrix has the block form $\begin{pmatrix} T_{ij}(c) & 0 \\ 0 & 1 \end{pmatrix}$. Block diagonal matrices multiply block by block, so
$$\begin{pmatrix} L_0 & 0 \\ 0 & 1 \end{pmatrix} \begin{pmatrix} N & 0 \\ 0 & d \end{pmatrix} \begin{pmatrix} L_0' & 0 \\ 0 & 1 \end{pmatrix} = \begin{pmatrix} D_0 & 0 \\ 0 & d \end{pmatrix},$$
a diagonal matrix. The matrices on the left and on the right are products of transvections of size $n$. Collect all the left factors of the three steps into $L$ and all the right factors into $L'$. $\square$

::: mathlib
`Matrix.Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal` · `Mathlib.LinearAlgebra.Matrix.Transvection`

The statement `∃ L L' D, (L.map toMatrix).prod * M * (L'.map toMatrix).prod = diagonal D` for a square matrix `M` over a field, indexed by any finite type with decidable equality. The lists `L` and `L'` have elements of `Matrix.TransvectionStruct`, and `Matrix.TransvectionStruct.toMatrix` gives the matrix of each. The proof first reindexes `M` by `Fin r ⊕ Unit`, so the last index is the element of `Unit`, as in the induction above.

<?decl Matrix.Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal?>
:::

**Corollary (Transvections, a diagonal matrix, transvections).** Over a field, each square matrix is $M = P D Q$ with $P$ and $Q$ products of transvections and $D$ diagonal, and $\det M = \det D$.

*Proof.* From $L M L' = D$, $M = L^{-1} D L'^{-1}$. The inverse of $T_{ij}(c)$ is $T_{ij}(-c)$, so the inverse of a product of transvections is the product of the inverses in the reverse order, again a product of transvections. A transvection is triangular with the diagonal entries $1$, so its determinant is $1$ by the theorem on triangular matrices of Section 1. By multiplicativity, Section 2, $\det M = \det P \det D \det Q = \det D$. $\square$

The form $M = P D Q$ is `Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec`, and Section 3 states the principle of induction that it gives.

**Theorem (Woodbury identity).** Let $R$ be a ring, not necessarily commutative. Let $A$ be an invertible $n \times n$ matrix, $C$ an invertible $m \times m$ matrix, $U$ an $n \times m$ matrix and $V$ an $m \times n$ matrix over $R$. Assume that $K = C^{-1} + V A^{-1} U$ is invertible. Then $A + U C V$ is invertible, and
$$(A + U C V)^{-1} = A^{-1} - A^{-1} U K^{-1} V A^{-1}.$$

*Proof.* Let $B = A^{-1} - A^{-1} U K^{-1} V A^{-1}$. The key identities are
$$I + C V A^{-1} U = C K, \qquad I + V A^{-1} U C = K C,$$
which follow from $C K = C C^{-1} + C V A^{-1} U$ and $K C = C^{-1} C + V A^{-1} U C$. Expand the product on the right:
$$(A + U C V) B = I - U K^{-1} V A^{-1} + U C V A^{-1} - U C V A^{-1} U K^{-1} V A^{-1}.$$
The second and the fourth terms combine to $-U (I + C V A^{-1} U) K^{-1} V A^{-1} = -U C K K^{-1} V A^{-1} = -U C V A^{-1}$. This cancels the third term, so $(A + U C V) B = I$. Expand the product on the left:
$$B (A + U C V) = I + A^{-1} U C V - A^{-1} U K^{-1} V - A^{-1} U K^{-1} V A^{-1} U C V.$$
The third and the fourth terms combine to $-A^{-1} U K^{-1} (I + V A^{-1} U C) V = -A^{-1} U K^{-1} K C V = -A^{-1} U C V$, which cancels the second term. So $B (A + U C V) = I$. The matrix $B$ is a two-sided inverse of $A + U C V$. $\square$

The proof never uses that $R$ is commutative: each step keeps the order of the factors.

::: mathlib
`Matrix.invOf_add_mul_mul` · `Mathlib.LinearAlgebra.Matrix.Invertible`

The identity `⅟(A + U * C * V) = ⅟A - ⅟A * U * ⅟(⅟C + V * ⅟A * U) * V * ⅟A` over a ring, with instances `Invertible A`, `Invertible C`, `Invertible (⅟C + V * ⅟A * U)` and `Invertible (A + U * C * V)`. The last instance can come from `Matrix.invertibleAddMulMul`, the first part of the theorem. The form with `IsUnit` and the inverse `⁻¹` over a commutative ring is `Matrix.add_mul_mul_inv_eq_sub`.

<?decl Matrix.invOf_add_mul_mul?>
:::

The identity often meets the transpose, for example in the form $(A + u w^{\mathsf{T}})^{\mathsf{T}} = A^{\mathsf{T}} + w u^{\mathsf{T}}$. Section 4 of this chapter gives the instance `Matrix.invertibleTranspose`. The two results below complete it.

**Proposition (Transpose and units).** Let $R$ be a commutative semiring and $A$ a square matrix over $R$. Then $A^{\mathsf{T}}$ is a unit if and only if $A$ is a unit. Let $S$ be a semiring with an involution $x \mapsto x^*$ that preserves sums and reverses products, and $A$ a square matrix over $S$. Then the conjugate transpose $A^*$ is a unit if and only if $A$ is a unit, and $(A^{-1})^*$ is the inverse of $A^*$.

*Proof.* Over $R$, the transpose reverses products, $(B C)^{\mathsf{T}} = C^{\mathsf{T}} B^{\mathsf{T}}$, since the entries commute. So $A B = B A = I$ gives $B^{\mathsf{T}} A^{\mathsf{T}} = A^{\mathsf{T}} B^{\mathsf{T}} = I$. The converse applies this to $A^{\mathsf{T}}$, since $(A^{\mathsf{T}})^{\mathsf{T}} = A$. Over $S$, the conjugate transpose reverses products, $(B C)^* = C^* B^*$, without commutativity, since $(x y)^* = y^* x^*$, and the same two steps apply. $\square$

::: mathlib
`Matrix.isUnit_transpose` · `Mathlib.LinearAlgebra.Matrix.Invertible`

The equivalence `IsUnit Aᵀ ↔ IsUnit A` over a commutative semiring. The version for the conjugate transpose over a semiring with `StarRing` is `Matrix.isUnit_conjTranspose`. The instance `Matrix.invertibleConjTranspose` gives `Invertible Aᴴ` from `Invertible A`, with the inverse `(⅟A)ᴴ`, and `Matrix.conjTranspose_invOf` states this formula.

<?decl Matrix.isUnit_transpose?>
:::

**Theorem (Lagrange interpolation).** Let $F$ be a field, $s$ a finite set with $|s| = n \ge 1$ and $v : s \to F$ injective. For each $r$, the polynomial $p = \operatorname{interp}(r)$ has degree less than $n$ and $p(v_i) = r_i$ for each $i \in s$. It is the only polynomial with these two properties.

*Proof.* The degree: each $L_i$ has degree $n - 1$, so the combination $p = \sum_i r_i L_i$ has degree at most $n - 1 < n$. The values: by the first properties of the definition, $p(v_j) = \sum_i r_i L_i(v_j) = r_j L_j(v_j) = r_j$.

Uniqueness: let $q$ have degree less than $n$ with $q(v_i) = r_i$ for each $i$. Then $p - q$ has degree less than $n$ and vanishes at the $n$ distinct points $v_i$. A nonzero polynomial of degree $d$ over a field has at most $d$ roots, by the root bound of Volume 6, Chapter 5, Section 2. So $p - q = 0$. $\square$

**Corollary (Interpolation as an isomorphism).** Let $P_{< n}$ be the space of the polynomials of degree less than $n$ over $F$. The evaluation map $\operatorname{ev} : P_{< n} \to F^s$, $f \mapsto (f(v_i))_{i \in s}$, is a linear isomorphism with the inverse $\operatorname{interp}$. So $\dim P_{< n} = n$.

*Proof.* The map $\operatorname{ev}$ is linear, since evaluation at a point is linear. By the theorem, $\operatorname{interp}$ maps $F^s$ into $P_{< n}$, and $\operatorname{ev}(\operatorname{interp}(r)) = r$. For $f \in P_{< n}$, the polynomial $f$ has degree less than $n$ and the values $\operatorname{ev}(f)$, so the uniqueness gives $\operatorname{interp}(\operatorname{ev}(f)) = f$. So the two maps are inverse to each other, and $\dim P_{< n} = \dim F^s = n$. $\square$

::: mathlib
`Lagrange.eval_interpolate_at_node` · `Mathlib.LinearAlgebra.Lagrange`

The value at a node: `eval (v i) (interpolate s v r) = r i` for `Set.InjOn v s` and `i ∈ s`. The bound on the degree is `Lagrange.degree_interpolate_lt`, and the isomorphism of the corollary is `Lagrange.funEquivDegreeLT`, with the space `Polynomial.degreeLT F s.card`.

<?decl Lagrange.eval_interpolate_at_node?>
:::

### Examples

**Example (A reduction of a $2 \times 2$ matrix).** Let $M = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ over $\mathbb{Q}$. The corner entry is $0$, and the last column has $M_{12} = 1$. Step 1: $T_{21}(1) M = \begin{pmatrix} 0 & 1 \\ 1 & 1 \end{pmatrix}$, with the corner $1$. Step 2: $T_{12}(-1)$ on the left subtracts the row $2$ from the row $1$ and gives $\begin{pmatrix} -1 & 0 \\ 1 & 1 \end{pmatrix}$. Then $T_{21}(-1)$ on the right subtracts the column $2$ from the column $1$ and gives $D = \begin{pmatrix} -1 & 0 \\ 0 & 1 \end{pmatrix}$. So $T_{12}(-1) T_{21}(1) M T_{21}(-1) = D$, and $\det M = \det D = -1$, as the formula $0 \cdot 0 - 1 \cdot 1$ gives.

**Example (The formula of Sherman and Morrison).** Take $m = 1$ and $C = (1)$, so $U = u$ is a column and $V = w^{\mathsf{T}}$ is a row. Then $K = 1 + w^{\mathsf{T}} A^{-1} u$ is a scalar, and the identity reads $(A + u w^{\mathsf{T}})^{-1} = A^{-1} - \frac{A^{-1} u w^{\mathsf{T}} A^{-1}}{1 + w^{\mathsf{T}} A^{-1} u}$. For $A = I$, $u = (1, 1)$ and $w = (1, 0)$, $u w^{\mathsf{T}} = \begin{pmatrix} 1 & 0 \\ 1 & 0 \end{pmatrix}$ and $K = 2$, so
$$\begin{pmatrix} 2 & 0 \\ 1 & 1 \end{pmatrix}^{-1} = I - \frac{1}{2} \begin{pmatrix} 1 & 0 \\ 1 & 0 \end{pmatrix} = \begin{pmatrix} \frac{1}{2} & 0 \\ -\frac{1}{2} & 1 \end{pmatrix}.$$
The product of the two matrices is $I$. The identity inverts only the $1 \times 1$ matrix $K$.

**Example (A parabola through three points).** Take the nodes $-1, 0, 1$ in $\mathbb{Q}$ with the values $2, 1, 2$. The basis polynomials are $L_{-1} = \frac{X (X - 1)}{2}$, $L_0 = -(X + 1)(X - 1) = 1 - X^2$ and $L_1 = \frac{X (X + 1)}{2}$. So
$$\operatorname{interp}(r) = (X^2 - X) + (1 - X^2) + (X^2 + X) = X^2 + 1.$$
Check: the values at $-1, 0, 1$ are $2, 1, 2$. By the uniqueness, $X^2 + 1$ is the only polynomial of degree less than $3$ with these values.

**Counterexample (Equal nodes).** If two nodes are equal, $v_i = v_j$ with $i \neq j$, then no polynomial takes different values $r_i \neq r_j$ there, and the factor $\frac{1}{v_i - v_j}$ of the formula has no meaning. In Mathlib the definition still gives a polynomial, since the inverse of $0$ is $0$ in a field, but the lemmas on the values ask for `Set.InjOn v s`.

### The library around it

The reduction to diagonal form is in `Mathlib.LinearAlgebra.Matrix.Transvection`, in the namespace `Matrix.Pivot`. The steps of the proof above are separate lemmas there: `Matrix.Pivot.exists_isTwoBlockDiagonal_list_transvec_mul_mul_list_transvec` gives the block form of Step 2, and `Matrix.Pivot.reindex_exists_list_transvec_mul_mul_list_transvec_eq_diagonal` moves the result along a bijection of the index types. Section 3 of this chapter states the principle of induction `Matrix.diagonal_transvection_induction` that comes from the corollary.

The Woodbury identity is in `Mathlib.LinearAlgebra.Matrix.Invertible`, together with the lemma `Matrix.add_mul_mul_invOf_mul_eq_one` for the product on the right and the binomial inverse theorem `Matrix.invOf_add_mul_mul'`, which does not ask for an invertible $C$. Section 4 of this chapter describes the class `Invertible` that these statements use. Lagrange interpolation is in `Mathlib.LinearAlgebra.Lagrange`, and Section 7 of this chapter describes the rest of the module: the nodal polynomial, the barycentric weights and the recursive formulas.

### Exercises

1. (A) Reduce $\begin{pmatrix} 1 & 2 \\ 3 & 4 \end{pmatrix}$ over $\mathbb{Q}$ to a diagonal matrix by transvections, following the proof, and check that the determinants agree.
2. (A) Use the formula of Sherman and Morrison to invert $I + u w^{\mathsf{T}}$ in $\mathbb{Q}^{3 \times 3}$ for $u = (1, 0, 0)$ and $w = (0, 1, 1)$.
3. (A) Find the polynomial of degree less than $3$ over $\mathbb{Q}$ with the values $0, 0, 2$ at the nodes $1, 2, 3$.
4. (B) Let $s$ have at least two elements. Show that $\sum_{i \in s} L_i = 1$ and $\sum_{i \in s} v_i L_i = X$. Hint: use the uniqueness in the theorem.
5. (B) Over a field, let $A$ be invertible and $u, w$ columns with $1 + w^{\mathsf{T}} A^{-1} u = 0$. Show that $A + u w^{\mathsf{T}}$ is not invertible. Hint: compute $(A + u w^{\mathsf{T}}) A^{-1} u$.
6. (B) Let $F$ be a finite field with $q$ elements. Show that each function $F \to F$ is the function of exactly one polynomial of degree less than $q$.
7. (C) Show that over a field each matrix of determinant $1$ is a product of transvections. Hint: by the corollary, reduce to a diagonal matrix of determinant $1$, and write $\operatorname{diag}(a, a^{-1})$ as a product of transvections of size $2$.

### Notes and history

The interpolation formula carries the name of Lagrange, and the formula for the inverse after a change of rank $1$ carries the names of Sherman and Morrison. The identity for a change of higher rank carries the name of Woodbury. In numerical linear algebra, the identity updates the inverse of a large matrix after a small change, for example in the filters that update an estimate when a new measurement arrives. The reduction by transvections is the core of Gaussian elimination, with the row and the column operations used together.

In Mathlib, the reduction to diagonal form uses lists of `Matrix.TransvectionStruct` so that the products are explicit data, and the proof follows the induction on the size with the last index split off as `Unit`.

### Reference

<?reference?>
