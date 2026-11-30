---
title: Echelon forms, pivots and echelon certificates
kind: theory
modules:
  - Mathlib.LinearAlgebra.Matrix.Echelon.Basic
  - Mathlib.LinearAlgebra.Matrix.Echelon.Pivot
  - Mathlib.LinearAlgebra.Matrix.Echelon.Decomposition
  - Mathlib.LinearAlgebra.Matrix.Permutation
explains:
  E3: [Matrix.IsReducedRowEchelon]
  E2: [Matrix.IsLeadingEntry, Matrix.IsPivotedBy, Matrix.isPivotedBy_iff, Matrix.IsPivotedBy.unique, Matrix.IsPivotedBy.rank_eq, Echelon.Decomposition.rank_eq, Echelon.Decomposition.prod_diag_mul_det, Matrix.det_permutation, Matrix.trace_permutation]
  E1: auto
lower:
  Matrix.IsLeadingEntry: "a helper definition for Matrix.IsReducedRowEchelon and Matrix.IsPivotedBy"
  Matrix.IsPivotedBy: "Matrix.IsRowEchelon with the pivot columns as data, a form for computation"
  Matrix.isPivotedBy_iff: "a reformulation of Matrix.IsPivotedBy by a monotone pivot map"
  Matrix.IsPivotedBy.unique: "a consequence of the uniqueness of the leading entry of each row"
  Matrix.IsPivotedBy.rank_eq: "the Mathlib form of the rank part of the theorem on row reduction of Chapter 3, Section 3"
  Echelon.Decomposition.rank_eq: "Matrix.IsPivotedBy.rank_eq moved along an invertible triangular factor and a row permutation"
  Echelon.Decomposition.prod_diag_mul_det: "a consequence of Matrix.det_mul, Matrix.det_permute and the formula for triangular determinants"
  Matrix.det_permutation: "the case of the identity matrix of Matrix.det_permute"
  Matrix.trace_permutation: "a count of the diagonal entries of Equiv.Perm.permMatrix"
families: []
requires: [V07.C03, V05.C07]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Echelon forms, pivots and echelon certificates

### Overview

Gaussian elimination ends with a matrix in row echelon form. Section 3 of Chapter 3 proves that the elimination always succeeds over a field, and that the rank is the number of the nonzero rows of the result. This section looks at the end product of the elimination more closely. It defines the leading entry of a row and the reduced row echelon form, which is the normal form that a student computes by hand. It then records the positions of the leading entries as a function, the pivot map, and proves that a matrix has at most one pivot map.

The pivot map gives the rank directly: the rank is the number of the rows with a pivot. The determinant of a square echelon matrix is the product of its diagonal entries, by Section 1. These two facts let a computer program do the elimination and give a proof only for its result. The program returns a lower triangular matrix $L$, a permutation $\sigma$ of the rows and a pivot map, and the proof checks that $L$ times the permuted matrix is pivoted by the map. Mathlib calls this data an echelon certificate. The rank of the matrix and its determinant then follow from the certificate, by the last two theorems of this section. The permutation brings in the permutation matrices of Section 3, and this section also proves their determinant and their trace.

### Definitions

In this section $A$ is an $m \times n$ matrix over a ring $R$, and the row indices and the column indices are linearly ordered, as $\{1, \dots, m\}$ and $\{1, \dots, n\}$.

**Definition (Leading entry).** A column $c$ is the leading position of the row $i$ of $A$ if $A_{ij} = 0$ for each $j < c$ and $A_{ic} \neq 0$. The entry $A_{ic}$ is then the leading entry of the row.

A zero row has no leading position. A nonzero row has exactly one: the least column with a nonzero entry. The leading entries are the places where the elimination divides, so each later definition refers to them.

::: mathlib
`Matrix.IsLeadingEntry` · `Mathlib.LinearAlgebra.Matrix.Echelon.Basic`

`A.IsLeadingEntry i c` is the conjunction of `∀ j < c, A i j = 0` and `A i c ≠ 0`. Only an order on the columns is needed. The existence of a leading position for a nonzero row is `Matrix.row_ne_zero_iff_exists_isLeadingEntry`.

<?decl Matrix.IsLeadingEntry?>
:::

The row echelon form is the definition `Matrix.IsRowEchelon` of Section 3: for rows $i_1 < i_2$ and a column $j_2$, if the row $i_1$ is zero in all the columns $j_1 < j_2$, then $A_{i_2 j_2} = 0$. In words, each row starts strictly to the right of the row above it, and the rows below a zero row are zero.

**Definition (Reduced row echelon form).** A matrix $A$ is in reduced row echelon form if

1. $A$ is in row echelon form,
2. each leading entry of $A$ is $1$, and
3. if $c$ is the leading position of the row $i_2$ and $i_1 < i_2$, then $A_{i_1 c} = 0$.

The motivation is a normal form. Over a field, each matrix is row equivalent to exactly one matrix in reduced row echelon form, and from this form the solutions of $A x = 0$ can be read off: the columns without a pivot give the free variables. The reduced form also shows the pivot columns as columns of the identity matrix.

The first property: in a column $c$ that holds a leading entry $A_{i_2 c} = 1$, all the other entries are $0$. Above the pivot this is the condition 3. Below the pivot, take $i_1 > i_2$. The row $i_2$ is zero in all the columns $j < c$, so the echelon condition gives $A_{i_1 c} = 0$. So a pivot column of a reduced matrix is a standard basis vector $e_{i_2}$. A second property: the zero matrix is in reduced row echelon form, since it has no leading entries, and so is the identity matrix.

::: mathlib
`Matrix.IsReducedRowEchelon` · `Mathlib.LinearAlgebra.Matrix.Echelon.Basic`

A structure with three fields: `isRowEchelon`, then `eq_one` (each leading entry is `1`) and `eq_zero` (an entry above a leading entry is `0`). Mathlib states the conditions with `Matrix.IsLeadingEntry` and asks for an order only through `LT` on the two index types. It does not state the uniqueness of the reduced form.

<?decl Matrix.IsReducedRowEchelon?>
:::

The elimination also records where the leading entries are. Let $\overline{n} = \{1, \dots, n\} \cup \{\top\}$, with $\top$ larger than each column.

**Definition (Pivot map).** A matrix $A$ is pivoted by a map $l : \{1, \dots, m\} \to \overline{n}$ if $A$ is in row echelon form and for each row $i$: the entries $A_{ij}$ with $j < l(i)$ are zero, and $A_{i, l(i)} \neq 0$ when $l(i) \neq \top$.

So $l(i)$ is the leading position of the row $i$ when the row is not zero, and $l(i) = \top$ when the row is zero. The value $\top$ is the only value that the condition "all entries left of $l(i)$ are zero" allows for a zero row.

::: mathlib
`Matrix.IsPivotedBy` · `Mathlib.LinearAlgebra.Matrix.Echelon.Pivot`

`A.IsPivotedBy l` for `l : m → WithTop n`, a structure with the fields `isRowEchelon` and `isPivotEntry`. The type `WithTop n` adds the element `⊤` to `n`. For finite types with decidable equality of the entries, the predicate is decidable, so `decide` can check a concrete certificate.

<?decl Matrix.IsPivotedBy?>
:::

Last, recall from Section 3 the permutation matrix $P_\sigma$ of a permutation $\sigma$ of $\{1, \dots, m\}$: its entry $(i, j)$ is $1$ if $\sigma(i) = j$ and $0$ otherwise. So $P_\sigma$ is the identity matrix with its rows permuted, and $P_\sigma A$ is $A$ with the row $\sigma(i)$ in the place $i$.

### Theorems and proofs

**Proposition.** Over a commutative ring, $\det P_\sigma = \operatorname{sgn} \sigma$.

*Proof.* The entry $(i, j)$ of $P_\sigma$ is the entry $(\sigma(i), j)$ of the identity matrix $I$. So $P_\sigma$ is $I$ with its rows permuted by $\sigma$. A permutation $\sigma$ of the rows multiplies the determinant by $\operatorname{sgn} \sigma$, by the corollary on row operations of Section 1. So $\det P_\sigma = \operatorname{sgn} \sigma \det I = \operatorname{sgn} \sigma$. $\square$

::: mathlib
`Matrix.det_permutation` · `Mathlib.LinearAlgebra.Matrix.Permutation`

The statement `det (σ.permMatrix R) = Perm.sign σ`, with the sign, a unit of `ℤ`, cast into `R`. The proof uses `Matrix.det_permute`, which says `(M.submatrix σ id).det = Perm.sign σ * M.det`.

<?decl Matrix.det_permutation?>
:::

**Proposition.** The trace of $P_\sigma$ is the number of the fixed points of $\sigma$.

*Proof.* The diagonal entry $(i, i)$ of $P_\sigma$ is $1$ if $\sigma(i) = i$ and $0$ otherwise. The trace is the sum of these entries, so it counts the $i$ with $\sigma(i) = i$. $\square$

::: mathlib
`Matrix.trace_permutation` · `Mathlib.LinearAlgebra.Matrix.Permutation`

The statement `trace (σ.permMatrix R) = (Function.fixedPoints σ).ncard`, over each additive monoid with a one. The number of fixed points is the cardinality of a set, cast into `R`.

<?decl Matrix.trace_permutation?>
:::

**Lemma.** A row has at most one leading position.

*Proof.* Let $c_1$ and $c_2$ be leading positions of the row $i$, and suppose $c_1 < c_2$. Since $c_2$ is a leading position, the entries left of $c_2$ are zero, so $A_{i c_1} = 0$. This contradicts $A_{i c_1} \neq 0$. By symmetry $c_2 < c_1$ is also false, so $c_1 = c_2$. $\square$

**Proposition (Uniqueness of the pivot map).** If $A$ is pivoted by $l$ and by $l'$, then $l = l'$.

*Proof.* Fix a row $i$. If the row is zero, then $l(i) = \top$: a value $c \neq \top$ needs $A_{ic} \neq 0$. The same holds for $l'$. If the row is not zero, then $l(i) \neq \top$, since the value $\top$ makes all the entries of the row zero. So $l(i)$ is a leading position of the row $i$, and so is $l'(i)$. By the lemma, $l(i) = l'(i)$. $\square$

::: mathlib
`Matrix.IsPivotedBy.unique` · `Mathlib.LinearAlgebra.Matrix.Echelon.Pivot`

From `A.IsPivotedBy l` and `A.IsPivotedBy l'` it gives `l = l'`, with a linear order on the columns. The lemma for one row is `Matrix.IsLeadingEntry.unique`.

<?decl Matrix.IsPivotedBy.unique?>
:::

The next result replaces the echelon condition by conditions on the map $l$ alone. This form is easier to check, because it only compares the values of $l$.

**Proposition (Pivot maps by monotonicity).** The matrix $A$ is pivoted by $l$ if and only if the three conditions hold: (a) $l$ is monotone; (b) $l(i_1) < l(i_2)$ when $i_1 < i_2$ and $l(i_1) \neq \top$; (c) for each row $i$, $A_{ij} = 0$ for $j < l(i)$, and $A_{i, l(i)} \neq 0$ when $l(i) \neq \top$.

*Proof.* Suppose that $A$ is pivoted by $l$. The condition (c) is part of the definition. For (b), let $i_1 < i_2$ with $l(i_1) \neq \top$, and suppose $l(i_2) \le l(i_1)$. Then $l(i_2) = c$ is a column, and the row $i_1$ is zero in all the columns $j < c$. The echelon condition gives $A_{i_2 c} = 0$, a contradiction. For (a), if $l(i_1) = \top$, then the row $i_1$ is zero, so the row $i_2$ is zero too, and $l(i_2) = \top$. Conversely, suppose (a), (b) and (c), and let $i_1 < i_2$ and $j_2$ be such that the row $i_1$ is zero left of $j_2$. If $l(i_2) = \top$, the row $i_2$ is zero. Otherwise $l(i_1) \neq \top$ by (a), and its leading position $c_1 = l(i_1)$ satisfies $j_2 \le c_1$, since $A_{i_1 c_1} \neq 0$. By (b), $c_1 < l(i_2)$, so $j_2 < l(i_2)$ and $A_{i_2 j_2} = 0$ by (c). $\square$

::: mathlib
`Matrix.isPivotedBy_iff` · `Mathlib.LinearAlgebra.Matrix.Echelon.Pivot`

The statement `A.IsPivotedBy l ↔ Monotone l ∧ StrictMonoOn l {i | l i ≠ ⊤} ∧ ∀ i, ...`, with the condition (c) as the last part. The variant `Matrix.isPivotedBy_iff'` writes (c) with `Matrix.IsLeadingEntry`.

<?decl Matrix.isPivotedBy_iff?>
:::

**Theorem (Rank of a pivoted matrix).** Let $R$ be an integral domain. If $A$ is pivoted by $l$, then $\operatorname{rank} A$ is the number of the rows $i$ with $l(i) \neq \top$.

*Proof idea.* This is the rank part of the theorem on row reduction of Chapter 3, Section 3: the rank of an echelon matrix is the number of its nonzero rows, and these are the rows with $l(i) \neq \top$. Over a domain, Mathlib proves it with a minor. Let $r$ be the number of the nonzero rows. Each column of $A$ is zero outside these $r$ rows, so the rank is at most $r$. The $r \times r$ submatrix on the nonzero rows and the columns $l(i)$ is upper triangular, since $l$ is strictly increasing on these rows, and its diagonal entries are not zero. So its determinant is not zero, and its rank $r$ is at most the rank of $A$. $\square$

::: mathlib
`Matrix.IsPivotedBy.rank_eq` · `Mathlib.LinearAlgebra.Matrix.Echelon.Pivot`

The statement `A.rank = #{i | l i ≠ ⊤}` over a commutative ring that is a domain. The steps of the proof are `Matrix.rank_le_card_of_support_subset`, `Matrix.rank_of_det_ne_zero` and `Matrix.rank_submatrix_le`.

<?decl Matrix.IsPivotedBy.rank_eq?>
:::

An echelon certificate for $A$ is a triple $(L, \sigma, l)$: $L$ is a lower triangular $m \times m$ matrix with nonzero diagonal entries, $\sigma$ is a permutation of the rows, and $L A_\sigma$ is pivoted by $l$, where $A_\sigma$ is $A$ with the row $\sigma(i)$ in the place $i$. This is the structure `Echelon.Decomposition` of Section 3.

**Proposition (Rank from a certificate).** Over an integral domain, if $(L, \sigma, l)$ is an echelon certificate for $A$, then $\operatorname{rank} A$ is the number of the rows $i$ with $l(i) \neq \top$.

*Proof idea.* By the theorem, the number of these rows is $\operatorname{rank}(L A_\sigma)$. The matrix $L$ has the determinant $\prod_i L_{ii} \neq 0$. Over the field of fractions this determinant is a unit, so the product with $L$ keeps the rank, by the corollary on products of Chapter 3, Section 3. A permutation of the rows keeps the rank too, so $\operatorname{rank}(L A_\sigma) = \operatorname{rank} A$. $\square$

::: mathlib
`Echelon.Decomposition.rank_eq` · `Mathlib.LinearAlgebra.Matrix.Echelon.Decomposition`

For `cert : Echelon.Decomposition A L σ pivot`: `A.rank = #{i | pivot i ≠ ⊤}`. The step for `L` is `Matrix.rank_mul_eq_right_of_isLowerTriangular`.

<?decl Echelon.Decomposition.rank_eq?>
:::

**Proposition (Determinant from a certificate).** Let $A$ be square, over a commutative ring, with an echelon certificate $(L, \sigma, l)$. Then
$$\Big(\prod_i L_{ii}\Big) \operatorname{sgn} \sigma \det A = \prod_i (L A_\sigma)_{ii}.$$

*Proof.* The left side is $\det L \cdot \det A_\sigma$: the matrix $L$ is lower triangular, so $\det L = \prod_i L_{ii}$ by Section 1, and $\det A_\sigma = \operatorname{sgn} \sigma \det A$ by the corollary on row operations. By multiplicativity (Section 2), this is $\det(L A_\sigma)$. The square matrix $L A_\sigma$ is in row echelon form, so it is upper triangular, and its determinant is the product of its diagonal entries. $\square$

Over a domain, the factor $\prod_i L_{ii}$ is not zero, so the equation determines $\det A$.

::: mathlib
`Echelon.Decomposition.prod_diag_mul_det` · `Mathlib.LinearAlgebra.Matrix.Echelon.Decomposition`

The statement `(∏ i, L i i) * (Perm.sign σ * A.det) = ∏ i, (L * A.submatrix σ id) i i`. The proof combines `Matrix.det_of_isLowerTriangular`, `Matrix.IsRowEchelon.det_eq`, `Matrix.det_mul` and `Matrix.det_permute`.

<?decl Echelon.Decomposition.prod_diag_mul_det?>
:::

### Examples

**Example (A reduced matrix and its pivots).** Over $\mathbb{Q}$, let
$$A = \begin{pmatrix} 1 & 2 & 0 & 3 \\ 0 & 0 & 1 & 4 \\ 0 & 0 & 0 & 0 \end{pmatrix}.$$
The leading positions are the column $1$ for the row $1$ and the column $3$ for the row $2$. The row $3$ is zero. The matrix is in row echelon form, the two leading entries are $1$, and the entry above the leading entry of the row $2$ is $A_{13} = 0$. So $A$ is in reduced row echelon form. The pivot map is $l = (1, 3, \top)$, and the theorem on the rank gives $\operatorname{rank} A = 2$. The pivot columns $1$ and $3$ are $e_1$ and $e_2$. The system $A x = 0$ has the free variables $x_2$ and $x_4$, and its solutions are $x_1 = -2 x_2 - 3 x_4$, $x_3 = -4 x_4$.

**Example (An echelon matrix that is not reduced).** Over $\mathbb{Q}$, let
$$B = \begin{pmatrix} 1 & 2 & 1 \\ 0 & 0 & 2 \end{pmatrix}.$$
It is in row echelon form with the pivot map $l = (1, 3)$. It is not reduced, for two reasons: the leading entry of the row $2$ is $2$, and the entry $B_{13} = 1$ lies above this leading entry. Divide the row $2$ by $2$, then subtract it from the row $1$. The result $\begin{pmatrix} 1 & 2 & 0 \\ 0 & 0 & 1 \end{pmatrix}$ is in reduced row echelon form, with the same pivot map.

**Example (A certificate for a $2 \times 2$ determinant).** Let $A = \begin{pmatrix} 0 & 2 \\ 3 & 1 \end{pmatrix}$ over $\mathbb{Z}$. The corner entry is $0$, so the elimination swaps the rows. Take the transposition $\sigma = (1\ 2)$, so that $A_\sigma = \begin{pmatrix} 3 & 1 \\ 0 & 2 \end{pmatrix}$, and take $L = I$. The matrix $L A_\sigma$ is pivoted by $l = (1, 2)$. The proposition gives $1 \cdot (-1) \cdot \det A = 3 \cdot 2$, so $\det A = -6$. The formula $0 \cdot 1 - 2 \cdot 3 = -6$ agrees. The rank is $2$, the number of the rows with a pivot.

**Example (A permutation matrix).** Let $\sigma$ be the transposition of $1$ and $2$ in $S_3$. Then
$$P_\sigma = \begin{pmatrix} 0 & 1 & 0 \\ 1 & 0 & 0 \\ 0 & 0 & 1 \end{pmatrix}.$$
Its trace is $1$, the one fixed point $3$ of $\sigma$, and its determinant is $-1 = \operatorname{sgn} \sigma$.

**Counterexample (Rank over a ring with zero divisors).** The theorem on the rank needs an integral domain. Over $\mathbb{Z}/6$, the matrix $(2)$ of size $1 \times 1$ is pivoted by $l = (1)$, since $2 \neq 0$. But $3 \cdot 2 = 0$, so the column $(2)$ is not linearly independent, and the span of the columns has no basis of one element. The count of the pivots does not measure the span here.

### The library around it

The three modules of this section are short. `Mathlib.LinearAlgebra.Matrix.Echelon.Basic` has the definitions, and the facts that a square echelon matrix is upper triangular (`Matrix.IsRowEchelon.isUpperTriangular`) and that its determinant is the product of the diagonal (`Matrix.IsRowEchelon.det_eq`). `Mathlib.LinearAlgebra.Matrix.Echelon.Pivot` has the pivot maps, with `Matrix.IsPivotedBy.monotone` and `Matrix.IsPivotedBy.strictMonoOn` for the two halves of the forward direction of the monotonicity criterion. `Mathlib.LinearAlgebra.Matrix.Echelon.Decomposition` has the certificates. Mathlib does not contain an algorithm that computes a certificate: the design separates the search, which can run outside Lean, from the check, which is a proof.

The permutation matrices are in `Mathlib.LinearAlgebra.Matrix.Permutation`. The rule `Matrix.permMatrix_mulVec` says $P_\sigma v = v \circ \sigma$.

### Exercises

1. (A) Decide which of the matrices $\begin{pmatrix} 1 & 0 & 2 \\ 0 & 1 & 3 \end{pmatrix}$, $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ are in reduced row echelon form. Give the pivot map of each matrix that is in row echelon form.
2. (A) Compute the reduced row echelon form of $\begin{pmatrix} 2 & 4 & 2 \\ 1 & 3 & 2 \end{pmatrix}$ over $\mathbb{Q}$, and read off the rank.
3. (A) Compute the trace and the determinant of $P_\sigma$ for the cycle $\sigma = (1\ 2\ 3)$ in $S_3$.
4. (B) Show that a square matrix in reduced row echelon form with no zero row is the identity matrix.
5. (B) Show that in a matrix pivoted by $l$, the number of the rows $i$ with $l(i) \neq \top$ is at most the number of the columns.
6. (B) Find an echelon certificate $(L, \sigma, l)$ with $L$ not the identity for $A = \begin{pmatrix} 2 & 1 \\ 4 & 5 \end{pmatrix}$ over $\mathbb{Z}$, and use it to compute $\det A$ without division.
7. (C) Show that over a field, two matrices in reduced row echelon form that are row equivalent are equal. Hint: the rows of each are a basis of the same row space, and the pivot columns are determined by this space.

### Notes and history

The method of elimination is named after Gauss in most textbooks, and the reduced form is often called the form of Gauss and Jordan. The word pivot comes from numerical analysis, where the choice of the pivot rows controls the rounding errors. The idea of a certificate is common in computer algebra: a result that is expensive to find but cheap to verify is returned together with its proof data.

### Reference

<?reference?>
