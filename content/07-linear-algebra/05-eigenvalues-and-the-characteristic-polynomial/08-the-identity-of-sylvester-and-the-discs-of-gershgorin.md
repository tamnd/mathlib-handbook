---
title: The determinant identity of Sylvester and the discs of Gershgorin
kind: theory
modules:
  - Mathlib.LinearAlgebra.Matrix.SchurComplement
  - Mathlib.LinearAlgebra.Matrix.Gershgorin
  - Mathlib.LinearAlgebra.Matrix.PosDef
explains:
  E3: [Matrix.det_one_add_mul_comm, eigenvalue_mem_ball]
  E2: [Matrix.isUnit_fromBlocks_zero₂₁, Matrix.isUnit_fromBlocks_zero₁₂, Matrix.invOf_fromBlocks_zero₂₁_eq, Matrix.invOf_fromBlocks_zero₁₂_eq, Matrix.det_fromBlocks₂₂, Matrix.PosSemidef.dotProduct_mulVec_zero_iff, Matrix.PosDef.isUnit]
  E1: auto
lower:
  Matrix.isUnit_fromBlocks_zero₂₁: "a consequence of the determinant of a block triangular matrix and of the criterion for units by the determinant"
  Matrix.isUnit_fromBlocks_zero₁₂: "the lower triangular form of Matrix.isUnit_fromBlocks_zero₂₁, with the same proof"
  Matrix.invOf_fromBlocks_zero₂₁_eq: "a formula for an inverse that a product of block matrices checks"
  Matrix.invOf_fromBlocks_zero₁₂_eq: "the lower triangular form of Matrix.invOf_fromBlocks_zero₂₁_eq, checked by the same product"
  Matrix.det_fromBlocks₂₂: "the form of Matrix.det_fromBlocks₁₁ for an invertible lower right block, used here only as a step to the identity of Sylvester"
  Matrix.PosSemidef.dotProduct_mulVec_zero_iff: "a lemma on the kernel of a positive semidefinite form whose proof is one choice of a test vector"
  Matrix.PosDef.isUnit: "a corollary in two lines of the definition of a positive definite matrix and of the criterion for injective matrices"
families: []
requires: [V07.C04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The determinant identity of Sylvester and the discs of Gershgorin

### Overview

This section proves two facts about square matrices that need only the determinant and an eigenvector. They answer two different questions.

The first question: how does a determinant change when the size of the matrix changes? Let $A$ be an $m \times n$ matrix and $B$ an $n \times m$ matrix. Then $A B$ is $m \times m$ and $B A$ is $n \times n$. The identity of Sylvester, also called the identity of Weinstein and Aronszajn, says that $\det(1 + A B) = \det(1 + B A)$. When $n = 1$, the right side is a $1 \times 1$ determinant, so a large determinant becomes a number. The identity also shows that $A B$ and $B A$ have the same nonzero eigenvalues.

The second question: where are the eigenvalues of a matrix, without a computation of the characteristic polynomial? The theorem of Gershgorin puts each eigenvalue in a disc around a diagonal entry, with the sum of the sizes of the other entries of the row as the radius. A matrix whose diagonal entries are large compared with the rest of the row is thus invertible.

Section 5 of this chapter states both results among the facts on block matrices and on the location of eigenvalues. This section proves them in full, with the facts on block triangular matrices and on the Schur complement that the first proof uses, and two facts on positive semidefinite matrices.

### Definitions

In this part $R$ is a commutative ring. For finite index sets $m$ and $n$, an $m \times n$ matrix has the rows indexed by $m$ and the columns indexed by $n$. The identity matrix of each size is $1$.

A block matrix $\begin{pmatrix} P & Q \\ S & T \end{pmatrix}$, with $P$ of size $m \times m$, $Q$ of size $m \times n$, $S$ of size $n \times m$ and $T$ of size $n \times n$, is the square matrix indexed by the disjoint union of $m$ and $n$ with these four blocks. Block matrices multiply as $2 \times 2$ matrices, with the products of the blocks in the order of the factors:
$$\begin{pmatrix} P & Q \\ S & T \end{pmatrix} \begin{pmatrix} P' & Q' \\ S' & T' \end{pmatrix} = \begin{pmatrix} P P' + Q S' & P Q' + Q T' \\ S P' + T S' & S Q' + T T' \end{pmatrix}.$$
This follows from the definition of the product, since the sum over the disjoint union of $m$ and $n$ is the sum over $m$ plus the sum over $n$.

For the second result, $K$ is a field with an absolute value $\|\cdot\|$: a map to the real numbers with $\|x\| \ge 0$, $\|x\| = 0$ only for $x = 0$, $\|x y\| = \|x\| \|y\|$ and $\|x + y\| \le \|x\| + \|y\|$. The examples are $\mathbb{R}$ and $\mathbb{C}$ with the usual absolute value.

**Definition (Discs of Gershgorin).** Let $A$ be an $n \times n$ matrix over $K$. For each index $k$, the disc of Gershgorin of the row $k$ is the closed disc
$$D_k = \Big\{ z \in K : \|z - A_{kk}\| \le r_k \Big\}, \qquad r_k = \sum_{j \ne k} \|A_{kj}\|.$$
The matrix $A$ is strictly diagonally dominant when $r_k < \|A_{kk}\|$ for each $k$.

### Theorems and proofs

**Theorem (Identity of Sylvester).** Let $A$ be an $m \times n$ matrix and $B$ an $n \times m$ matrix over $R$. Then $\det(1 + A B) = \det(1 + B A)$.

*Proof.* Consider the three square matrices, indexed by the disjoint union of $m$ and $n$,
$$M = \begin{pmatrix} 1 & -A \\ B & 1 \end{pmatrix}, \qquad L = \begin{pmatrix} 1 & 0 \\ -B & 1 \end{pmatrix}.$$
The rule for the products of block matrices gives
$$L M = \begin{pmatrix} 1 & -A \\ -B + B & B A + 1 \end{pmatrix} = \begin{pmatrix} 1 & -A \\ 0 & 1 + B A \end{pmatrix}, \qquad M L = \begin{pmatrix} 1 + A B & -A \\ B - B & 1 \end{pmatrix} = \begin{pmatrix} 1 + A B & -A \\ 0 & 1 \end{pmatrix}.$$
The matrix $L$ is lower triangular with all the diagonal entries equal to $1$. By the theorem on triangular matrices of Chapter 4 Section 1, $\det L = 1$. By the theorem on block triangular matrices of the same section, $\det(L M) = \det 1 \cdot \det(1 + B A) = \det(1 + B A)$ and $\det(M L) = \det(1 + A B) \det 1 = \det(1 + A B)$. By the multiplicativity of Chapter 4 Section 2, $\det(L M) = \det L \det M = \det M$ and $\det(M L) = \det M \det L = \det M$. So $\det(1 + B A) = \det M = \det(1 + A B)$. $\square$

The proof does not divide, so the identity holds over each commutative ring, for example over $\mathbb{Z}$ or over a ring of polynomials. The replacement of $A$ by $-A$ gives $\det(1 - A B) = \det(1 - B A)$.

::: mathlib
`Matrix.det_one_add_mul_comm` · `Mathlib.LinearAlgebra.Matrix.SchurComplement`

The statement `(1 + A * B).det = (1 + B * A).det` for `A : Matrix m n α` and `B : Matrix n m α` over a commutative ring. The proof in Mathlib computes the determinant of `Matrix.fromBlocks 1 (-A) B 1` with the two Schur complements, `Matrix.det_fromBlocks_one₂₂` and `Matrix.det_fromBlocks_one₁₁`. The variants are `Matrix.det_one_sub_mul_comm` and `Matrix.det_mul_add_one_comm`.

<?decl Matrix.det_one_add_mul_comm?>
:::

**Theorem (Nonzero eigenvalues of $A B$ and $B A$).** Let $K$ be a field, $A$ an $m \times n$ matrix and $B$ an $n \times m$ matrix over $K$, and $\mu \ne 0$ in $K$. Then $\det(\mu - A B) = \mu^{m - n} \det(\mu - B A)$, where $\mu^{m-n}$ means $\mu^{-(n - m)}$ if $n > m$. In particular $\mu$ is a root of the characteristic polynomial of $A B$ if and only if it is a root of the characteristic polynomial of $B A$.

*Proof.* For an $m \times m$ matrix $C$, $\det(\mu C) = \mu^m \det C$, since each of the $m$ factors in each term of the formula of Leibniz gets the factor $\mu$. So
$$\det(\mu - A B) = \mu^m \det\big(1 - (\mu^{-1} A) B\big) = \mu^m \det\big(1 - B (\mu^{-1} A)\big) = \mu^m \mu^{-n} \det(\mu - B A),$$
by the identity of Sylvester with $-\mu^{-1} A$ in place of $A$. Since $\mu \ne 0$, one side is $0$ if and only if the other side is $0$. $\square$

**Theorem (Gershgorin).** Let $A$ be an $n \times n$ matrix over $K$ and $\mu \in K$ an eigenvalue of $A$, that is, $A v = \mu v$ for some $v \ne 0$ in $K^n$. Then $\mu$ lies in some disc of Gershgorin: there is an index $k$ with $\|\mu - A_{kk}\| \le \sum_{j \ne k} \|A_{kj}\|$.

*Proof.* Choose an index $k$ where $\|v_k\|$ is the largest of the values $\|v_1\|, \dots, \|v_n\|$. Since $v \ne 0$, some entry is nonzero, so $\|v_k\| > 0$. The row $k$ of $A v = \mu v$ reads $\sum_j A_{kj} v_j = \mu v_k$, that is,
$$(\mu - A_{kk}) v_k = \sum_{j \ne k} A_{kj} v_j.$$
Take the absolute value of both sides. The left side gives $\|\mu - A_{kk}\| \|v_k\|$. By the triangle inequality and the choice of $k$, the right side is at most
$$\sum_{j \ne k} \|A_{kj}\| \|v_j\| \le \Big( \sum_{j \ne k} \|A_{kj}\| \Big) \|v_k\|.$$
Divide by $\|v_k\| > 0$. $\square$

The proof gives more: the eigenvalue is in the disc of each row $k$ where the eigenvector has an entry of the largest size.

::: mathlib
`eigenvalue_mem_ball` · `Mathlib.LinearAlgebra.Matrix.Gershgorin`

For `A : Matrix n n K` over a normed field, `Module.End.HasEigenvalue (Matrix.toLin' A) μ` implies `∃ k, μ ∈ Metric.closedBall (A k k) (∑ j ∈ Finset.univ.erase k, ‖A k j‖)`. The name has no namespace. The closed ball is the disc $D_k$, and `Finset.univ.erase k` is the set of the indices $j \ne k$.

<?decl eigenvalue_mem_ball?>
:::

**Theorem (Diagonally dominant matrices).** A strictly diagonally dominant matrix $A$ over $K$ has $\det A \ne 0$.

*Proof.* Suppose $\det A = 0$. By the theorem on singular matrices of Chapter 4 Section 2, $A v = 0$ for some $v \ne 0$, so $0$ is an eigenvalue of $A$. By the theorem of Gershgorin, $\|0 - A_{kk}\| \le r_k$ for some $k$. This contradicts $r_k < \|A_{kk}\|$. $\square$

**Proposition (Block triangular units).** Let $A$ be $m \times m$, $D$ be $n \times n$ and $B$ be $m \times n$ over $R$. Then $\begin{pmatrix} A & B \\ 0 & D \end{pmatrix}$ is a unit if and only if $A$ and $D$ are units. In this case its inverse is
$$\begin{pmatrix} A^{-1} & -A^{-1} B D^{-1} \\ 0 & D^{-1} \end{pmatrix}.$$
The same holds for $\begin{pmatrix} A & 0 \\ C & D \end{pmatrix}$, with the inverse $\begin{pmatrix} A^{-1} & 0 \\ -D^{-1} C A^{-1} & D^{-1} \end{pmatrix}$.

*Proof.* By Chapter 4 Section 1, the determinant is $\det A \det D$. By the theorem on invertibility of Chapter 4 Section 2, a square matrix over $R$ is a unit if and only if its determinant is a unit of $R$. In a commutative ring, a product $a d$ is a unit if and only if $a$ and $d$ are units. For the inverse, the rule for the products of block matrices gives the product $\begin{pmatrix} A A^{-1} & -A A^{-1} B D^{-1} + B D^{-1} \\ 0 & D D^{-1} \end{pmatrix} = 1$. The lower triangular case is the transpose of the upper triangular case. $\square$

**Theorem (Schur complement of the lower right block).** Let $D$ be invertible. Then
$$\det \begin{pmatrix} A & B \\ C & D \end{pmatrix} = \det D \cdot \det(A - B D^{-1} C).$$

*Proof.* The rule for the products of block matrices gives
$$\begin{pmatrix} A & B \\ C & D \end{pmatrix} = \begin{pmatrix} 1 & B D^{-1} \\ 0 & 1 \end{pmatrix} \begin{pmatrix} A - B D^{-1} C & 0 \\ 0 & D \end{pmatrix} \begin{pmatrix} 1 & 0 \\ D^{-1} C & 1 \end{pmatrix}.$$
The two outer factors are block triangular with the diagonal blocks $1$, so their determinants are $1$. The middle factor has the determinant $\det(A - B D^{-1} C) \det D$. The determinant is multiplicative. $\square$

The matrix $A - B D^{-1} C$ is the Schur complement of $D$. Section 5 states the form for an invertible block $A$.

::: mathlib
`Matrix.det_fromBlocks₂₂` · `Mathlib.LinearAlgebra.Matrix.SchurComplement`

The statement `(Matrix.fromBlocks A B C D).det = D.det * (A - B * ⅟D * C).det` with the instance `[Invertible D]`. A proof of `IsUnit D` gives the instance by `IsUnit.invertible`.

<?decl Matrix.det_fromBlocks₂₂?>
:::

Now $R$ is a commutative ring with a partial order and a star operation, where $\bar z z \ge 0$ for each $z$ and $\bar z z = 0$ only for $z = 0$. Examples are $\mathbb{R}$ and $\mathbb{C}$. For vectors $x$, $x^* A y$ is $\sum_{i,j} \overline{x_i} A_{ij} y_j$. Section 5 defines $A$ to be positive semidefinite when $A^* = A$ and $x^* A x \ge 0$ for each $x$, and positive definite when also $x^* A x > 0$ for each $x \ne 0$.

**Proposition (Kernel of a positive semidefinite form).** Let $A$ be positive semidefinite. Then $x^* A x = 0$ if and only if $A x = 0$.

*Proof.* If $A x = 0$, then $x^* A x = 0$. Conversely, let $x^* A x = 0$. Fix $y$, and let $z = x^* A y$ and $c = y^* A y \ge 0$. Since $A^* = A$, $y^* A x = \bar z$ and $\bar c = c$. Put $w = -(1 + c) x + \bar z y$. The expansion of $w^* A w$ with $x^* A x = 0$ gives
$$0 \le w^* A w = -2 (1 + c) \bar z z + c \bar z z = -(2 + c) \bar z z.$$
Since $\bar z z \ge 0$ and $c \ge 0$, this gives $\bar z z \le 0$, so $\bar z z = 0$ and $z = 0$. Thus $x^* A y = 0$ for each $y$. With $y = A x$ and $A^* = A$, this is $(A x)^* (A x) = 0$, a sum of terms $\bar u u \ge 0$, so each entry of $A x$ is $0$. $\square$

**Corollary (Positive definite matrices are invertible).** Over a field $K$ of this type, a positive definite matrix $A$ is a unit.

*Proof.* If $A x = 0$, then $x^* A x = 0$, so $x = 0$ by the definition. Thus $x \mapsto A x$ is injective, and an injective square matrix over a field is a unit, by the theorem on singular matrices of Chapter 4 Section 2. $\square$

### Examples

**Example (A rank one update).** Let $u = (1, 2)^{\mathsf{T}}$ and $v = (3, 4)^{\mathsf{T}}$ over $\mathbb{Q}$. Then $u v^{\mathsf{T}}$ is $2 \times 2$ and $v^{\mathsf{T}} u = 3 + 8 = 11$ is $1 \times 1$. Directly,
$$1 + u v^{\mathsf{T}} = \begin{pmatrix} 4 & 4 \\ 6 & 9 \end{pmatrix}, \qquad \det(1 + u v^{\mathsf{T}}) = 36 - 24 = 12.$$
The identity of Sylvester with $A = u$ and $B = v^{\mathsf{T}}$ gives the same value as $1 + v^{\mathsf{T}} u = 12$. For a column $u$ and a row $v^{\mathsf{T}}$ of length $N$, the identity replaces a determinant of size $N$ by one product of a row and a column.

**Example (The identity in the other order).** Let $A = \begin{pmatrix} 1 & 2 \end{pmatrix}$ and $B = \begin{pmatrix} 3 \\ 4 \end{pmatrix}$. Then $A B = (11)$, so $\det(1 + A B) = 12$. Also
$$B A = \begin{pmatrix} 3 & 6 \\ 4 & 8 \end{pmatrix}, \qquad \det(1 + B A) = \det \begin{pmatrix} 4 & 6 \\ 4 & 9 \end{pmatrix} = 36 - 24 = 12.$$
The characteristic polynomials are $X - 11$ for $A B$ and $X^2 - 11 X$ for $B A$. They have the same nonzero root $11$, and $B A$ has the extra root $0$, as the theorem on nonzero eigenvalues says: $X^2 - 11 X = X^{2 - 1} (X - 11)$.

**Example (Discs of a tridiagonal matrix).** Let
$$A = \begin{pmatrix} 4 & 1 & 0 \\ 1 & 5 & 1 \\ 0 & 1 & 6 \end{pmatrix}$$
over $\mathbb{R}$. The discs are the intervals $[3, 5]$, $[3, 7]$ and $[5, 7]$. So each real eigenvalue of $A$ lies in $[3, 7]$, and in particular $0$ is not an eigenvalue. The matrix is strictly diagonally dominant, since $1 < 4$, $2 < 5$ and $1 < 6$. So $\det A \ne 0$. Indeed, the expansion along the first row gives $\det A = 4 (30 - 1) - 1 (6 - 0) = 110$.

**Counterexample (A disc without an eigenvalue).** Let
$$A = \begin{pmatrix} 0 & 1 \\ 4 & 0 \end{pmatrix}$$
over $\mathbb{C}$. Its characteristic polynomial is $X^2 - 4$, with the roots $2$ and $-2$. The discs have the center $0$ and the radii $1$ and $4$. Both eigenvalues lie in the second disc, and the first disc contains no eigenvalue. So the theorem does not say that each disc contains an eigenvalue. The eigenvector $(1, 2)^{\mathsf{T}}$ for $2$ has its largest entry in the row $2$, as the proof predicts.

**Example (A dominant matrix that is not strictly dominant).** Let $A = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$ over $\mathbb{R}$. Here $r_k = \|A_{kk}\| = 1$ for both rows, so the strict inequality fails, and indeed $\det A = 0$. The eigenvalues are $0$ and $2$, both on the boundary of the disc with the center $1$ and the radius $1$. So the strict inequality in the theorem on diagonally dominant matrices cannot be weakened.

### The library around it

The file `Mathlib.LinearAlgebra.Matrix.SchurComplement` has the general determinant of a block matrix with an invertible block, `Matrix.det_fromBlocks₁₁`, and the matrix determinant lemma `Matrix.det_add_mul`: $\det(A + U V) = \det A \det(1 + V A^{-1} U)$ when $\det A$ is a unit. The case of a column times a row is `Matrix.det_one_add_replicateCol_mul_replicateRow`, which says $\det(1 + u v^{\mathsf{T}}) = 1 + v \cdot u$.

The equality of the characteristic polynomials of $A B$ and $B A$ for square matrices is `Matrix.charpoly_mul_comm`. For rectangular matrices, `Matrix.charpoly_mul_comm_of_le` gives the factor $X^{m - n}$ of the theorem on nonzero eigenvalues, as an identity of polynomials.

The file `Mathlib.LinearAlgebra.Matrix.Gershgorin` has the theorem on diagonally dominant matrices as `det_ne_zero_of_sum_row_lt_diag`, and the version with the sums over the columns as `det_ne_zero_of_sum_col_lt_diag`. The version for columns follows from the version for rows applied to the transpose, which has the same determinant.

A common error: `eigenvalue_mem_ball` speaks of an eigenvalue of the linear map `Matrix.toLin' A`, not of a root of `Matrix.charpoly A`. Over $\mathbb{R}$ a matrix can have complex roots of its characteristic polynomial, and the theorem says nothing about them unless the matrix is first viewed over $\mathbb{C}$.

- `Matrix.isUnit_fromBlocks_zero₂₁` and `Matrix.isUnit_fromBlocks_zero₁₂`: the two forms of the proposition on block triangular units.
- `Matrix.invOf_fromBlocks_zero₂₁_eq` and `Matrix.invOf_fromBlocks_zero₁₂_eq`: the two inverse formulas, with `⅟` and the instances `Invertible A`, `Invertible D` and `Invertible` of the block matrix.
- `Matrix.PosSemidef.dotProduct_mulVec_zero_iff`: the statement `star x ⬝ᵥ A *ᵥ x = 0 ↔ A *ᵥ x = 0`, under the classes `StarOrderedRing` and `IsProperStar`.
- `Matrix.PosDef.isUnit`: `M.PosDef → IsUnit M` over a field with a partial order and a star, by `Matrix.mulVec_injective_iff_isUnit`.

### Exercises

1. (A) Use the identity of Sylvester to compute $\det(1 + u v^{\mathsf{T}})$ for $u = (1, 1, 1)^{\mathsf{T}}$ and $v = (1, 2, 3)^{\mathsf{T}}$.
2. (A) Draw the discs of Gershgorin of $\begin{pmatrix} 2 & 1 \\ 1 & -2 \end{pmatrix}$ over $\mathbb{C}$, and check that the eigenvalues $\pm \sqrt{5}$ lie in their union.
3. (B) Let $u, v \in K^N$ with $1 + v^{\mathsf{T}} u \ne 0$. Show that $1 + u v^{\mathsf{T}}$ is invertible, with the inverse $1 - \tfrac{1}{1 + v^{\mathsf{T}} u} u v^{\mathsf{T}}$.
4. (B) Prove the version of the theorem of Gershgorin for columns: each eigenvalue $\mu$ of $A$ satisfies $\|\mu - A_{kk}\| \le \sum_{j \ne k} \|A_{jk}\|$ for some $k$. Hint: $A$ and $A^{\mathsf{T}}$ have the same characteristic polynomial.
5. (B) Let $A$ be a real symmetric matrix with $A_{kk} > \sum_{j \ne k} |A_{kj}|$ for each $k$. Show that each real eigenvalue of $A$ is positive.
6. (B) Show that the eigenvalue $\mu$ of the theorem of Gershgorin lies in the disc $D_k$ for each $k$ with $\|v_k\|$ largest, and find an example where two discs have this property.
7. (A) Compute $\det \begin{pmatrix} 1 & 2 \\ 3 & 5 \end{pmatrix}$ with the Schur complement of the lower right block $(5)$.
8. (C) Let $A$ be $m \times n$ and $B$ be $n \times m$ over a field. Show that $1 + A B$ is invertible if and only if $1 + B A$ is, and that then $(1 + B A)^{-1} = 1 - B (1 + A B)^{-1} A$.

### Notes and history

The identity of Sylvester is often used in the theory of perturbations, where $A B$ has a small rank and $B A$ is small. The theorem of Gershgorin is the simplest of many results that locate eigenvalues. A refinement says that, if the union of $k$ of the discs is disjoint from the other discs, then it contains exactly $k$ eigenvalues counted with multiplicity. Its proof uses the continuity of the roots of a polynomial in its coefficients, which is outside the subject of this volume, and Mathlib does not have it at this commit.

### Reference

<?reference?>
