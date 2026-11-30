---
title: The LDL decomposition and the Loewner order
kind: theory
modules:
  - Mathlib.Analysis.Matrix.LDL
  - Mathlib.Analysis.Matrix.PosDef
  - Mathlib.Analysis.Matrix.Order
  - Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
explains:
  E3: [LDL.lower_conj_diag]
  E2: [LDL.lowerInv, LDL.diag, LDL.lower, LDL.isLowerTriangular_lower, Matrix.toInnerProductSpace, Matrix.toMatrixInnerProductSpace, Matrix.instPartialOrder, Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc_eq, Matrix.IsHermitian.instContinuousFunctionalCalculus]
  E1: auto
lower:
  LDL.lowerInv: "the matrix of the Gram Schmidt vectors in the proof of LDL.lower_conj_diag"
  LDL.diag: "the diagonal factor of LDL.lower_conj_diag, the squared norms of the Gram Schmidt vectors"
  LDL.lower: "the triangular factor of LDL.lower_conj_diag, the inverse of LDL.lowerInv"
  LDL.isLowerTriangular_lower: "a step in the proof of LDL.lower_conj_diag, the inverse of a triangular matrix"
  Matrix.toInnerProductSpace: "the inner product of a positive definite matrix, a direct check of the axioms"
  Matrix.toMatrixInnerProductSpace: "the trace inner product of a positive definite matrix, a direct check of the axioms"
  Matrix.instPartialOrder: "the Loewner order, a partial order by a short polarization argument"
  Matrix.IsHermitian.cfc: "the formula for a function of a Hermitian matrix by the spectral theorem of Section 3"
  Matrix.IsHermitian.cfc_eq: "the agreement of Matrix.IsHermitian.cfc with the general functional calculus"
  Matrix.IsHermitian.instContinuousFunctionalCalculus: "an instance that connects Hermitian matrices to the general functional calculus of a later chapter"
families: []
requires: [V07, V13, V16.C01, V16.C02, V16.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The LDL decomposition and the Loewner order

### Overview

A positive definite matrix $S$ is the same thing as an inner product on $\mathbb{K}^n$: the product $\langle x, y \rangle_S = x^* S y$. This section uses that view three times.

The first use is the LDL decomposition. The Gram Schmidt process of Chapter 6, applied to the standard basis for the product $\langle \cdot, \cdot \rangle_S$, gives a lower triangular matrix $L$ with $1$ on the diagonal and a diagonal matrix $D$ with positive entries such that $S = L D L^*$. This is the main result of the section. It is the theory behind the Cholesky method of numerical linear algebra, which solves a linear system $S x = b$ with two triangular systems.

The second use is a partial order on Hermitian matrices, the Loewner order: $A \le B$ when $B - A$ is positive semidefinite. The third is the functional calculus: for a Hermitian matrix $A$ and a function $f : \mathbb{R} \to \mathbb{R}$, the spectral theorem of Section 3 defines a matrix $f(A)$.

Section 6 of this chapter lists the library around matrices. This section gives the proofs.

### Definitions

In this section, $\mathbb{K}$ is $\mathbb{R}$ or $\mathbb{C}$, $n$ is a finite index type, and vectors in $\mathbb{K}^n$ are columns. For a matrix $A$, $A^*$ is the conjugate transpose. A matrix $S$ is positive semidefinite if $S^* = S$ and $x^* S x \ge 0$ for all $x$, and positive definite if also $x^* S x > 0$ for $x \ne 0$, as in Volume 7.

**Definition (the inner product of a positive matrix).** Let $S$ be positive semidefinite. The inner product of $S$ on $\mathbb{K}^n$ is
$$\langle x, y \rangle_S = x^* S y.$$

It is linear in $y$, conjugate linear in $x$, Hermitian because $S^* = S$, and $\langle x, x \rangle_S \ge 0$. So it is a semi inner product, and an inner product when $S$ is positive definite. For $S = I$ it is the standard inner product.

::: mathlib
`Matrix.toInnerProductSpace` · `Mathlib.Analysis.Matrix.PosDef`

The definition `Matrix.toInnerProductSpace M hM` takes `hM : M.PosSemidef` and gives an `InnerProductSpace 𝕜 (n → 𝕜)` over the seminorm `Matrix.toSeminormedAddCommGroup M hM`. For a positive definite matrix, `Matrix.toNormedAddCommGroup` gives a norm. These are definitions, not instances, because `n → 𝕜` already has the sup norm.

<?decl Matrix.toInnerProductSpace?>
:::

**Definition (trace inner product).** Let $M$ be positive semidefinite of size $n$. The trace inner product of $M$ on the rectangular matrices $\mathbb{K}^{m \times n}$ is
$$\langle X, Y \rangle_M = \operatorname{tr}(Y M X^*).$$

It is a semi inner product, by the same checks, since $\operatorname{tr}(X M X^*) = \sum_i x_i M x_i^*$ over the rows $x_i$ of $X$. For $M = I$ it is the Frobenius inner product $\sum_{i, j} \overline{X_{i j}} Y_{i j}$. The library calls it `Matrix.toMatrixInnerProductSpace m M hM`.

**Definition (Loewner order).** For Hermitian matrices $A$ and $B$ of the same size, $A \le B$ if $B - A$ is positive semidefinite.

::: mathlib
`Matrix.instPartialOrder` · `Mathlib.Analysis.Matrix.Order`

The definition `Matrix.instPartialOrder` is an order on all of `Matrix n n 𝕜`, with `A ≤ B` defined as `(B - A).PosSemidef`, which includes that `B - A` is Hermitian. It is a scoped instance: `open scoped MatrixOrder` activates it. The lemma `Matrix.le_iff` unfolds it.

<?decl Matrix.instPartialOrder?>
:::

**Definition (function of a Hermitian matrix).** Let $A$ be Hermitian. By the spectral theorem of Section 3, $A = U \operatorname{diag}(\lambda_1, \dots, \lambda_n) U^*$ with $U$ unitary and $\lambda_i$ real. For $f : \mathbb{R} \to \mathbb{R}$, put
$$f(A) = U \operatorname{diag}(f(\lambda_1), \dots, f(\lambda_n)) U^*.$$

The matrix $f(A)$ does not depend on the choice of $U$, by the proposition on the functional calculus below.

::: mathlib
`Matrix.IsHermitian.cfc` · `Mathlib.Analysis.Matrix.HermitianFunctionalCalculus`

For `hA : A.IsHermitian`, the definition `hA.cfc f` is the formula of the definition, with `U = hA.eigenvectorUnitary` and the eigenvalues `hA.eigenvalues`. The instance `Matrix.IsHermitian.instContinuousFunctionalCalculus` makes `Matrix n n 𝕜` a `ContinuousFunctionalCalculus ℝ (Matrix n n 𝕜) IsSelfAdjoint`, and `Matrix.IsHermitian.cfc_eq` says that the general `cfc f A` is `hA.cfc f`.

<?decl Matrix.IsHermitian.cfc?>
<?decl Matrix.IsHermitian.cfc_eq?>
<?decl Matrix.IsHermitian.instContinuousFunctionalCalculus?>
:::

**Definition (the LDL factors).** Let $n$ be a finite linearly ordered index type and $S$ positive definite. Let $q_1, \dots, q_n$ be the Gram Schmidt vectors of the standard basis $e_1, \dots, e_n$ for the product $\langle \cdot, \cdot \rangle_S$. The matrix $P$ has the rows $q_i^*$. The matrix $D$ is diagonal with entries $D_{i i} = \langle q_i, q_i \rangle_S$, and $L = P^{-1}$.

::: mathlib
`LDL.lower` · `Mathlib.Analysis.Matrix.LDL`

The matrices are `LDL.lowerInv hS` for $P$, `LDL.diag hS` for $D$ and `LDL.lower hS` for $L$, with `hS : S.PosDef`. The library applies Gram Schmidt to the product of the transpose $S^{T}$, whose Gram Schmidt vectors are the conjugates $\overline{q_i}$, so that the rows of `LDL.lowerInv hS` are these vectors without a conjugate transpose. The instance `LDL.invertibleLowerInv` makes $P$ invertible.

<?decl LDL.lowerInv?>
<?decl LDL.diag?>
<?decl LDL.lower?>
:::

### Theorems and proofs

**Proposition (the Loewner order is a partial order).** The relation $A \le B$ is reflexive, transitive and antisymmetric on the Hermitian matrices of size $n$.

*Proof.* The zero matrix is positive semidefinite, and a sum of two positive semidefinite matrices is positive semidefinite, which gives the first two properties. Let $A \le B$ and $B \le A$, and put $H = B - A$. Then $H$ is Hermitian and $x^* H x = 0$ for all $x$. For a Hermitian matrix, the polarization identity gives
$$\mathrm{Re}(x^* H y) = \tfrac{1}{4} \big( (x + y)^* H (x + y) - (x - y)^* H (x - y) \big) = 0.$$
With $y = H x$, this gives $\|H x\|^2 = 0$ for all $x$, so $H = 0$ and $A = B$. $\square$

**Proposition (the functional calculus of a Hermitian matrix).** Let $A$ be Hermitian with eigenvalues $\lambda_1, \dots, \lambda_n$.

1. The matrix $f(A)$ does not depend on the choice of $U$. It is $p(A)$ for each polynomial $p$ with $p(\lambda_i) = f(\lambda_i)$ for all $i$.
2. $(f + g)(A) = f(A) + g(A)$, $(f g)(A) = f(A) g(A)$, $1(A) = I$, the identity function gives $A$, and $f(A)$ is Hermitian.
3. $f(A) = 0$ if and only if $f = 0$ on the set of eigenvalues.

*Proof.* Part 1: a polynomial $p$ with these values exists by Lagrange interpolation on the finite set of eigenvalues. As $U^* U = I$, $A^k = U \operatorname{diag}(\lambda_i^k) U^*$ for each $k$, so $p(A) = U \operatorname{diag}(p(\lambda_i)) U^* = f(A)$, and $p(A)$ does not depend on $U$. Part 2 holds for diagonal matrices, and conjugation by $U$ keeps sums and products. The matrix $\operatorname{diag}(f(\lambda_i))$ is real and diagonal, so $f(A)$ is Hermitian. Part 3 holds because $U$ is invertible. $\square$

So $f \mapsto f(A)$ is an injective homomorphism of algebras from the functions on the spectrum of $A$ to the matrices. In the language of a later chapter, this is the continuous functional calculus of the C* algebra of matrices.

**Theorem (LDL decomposition).** Let $n$ be a finite linearly ordered index type and $S$ a positive definite matrix indexed by $n$. Then there is a lower triangular matrix $L$ with $1$ on the diagonal and a diagonal matrix $D$ with positive entries such that
$$S = L D L^*.$$

*Proof.* Number the indices $1, \dots, n$ in their order. The product $\langle x, y \rangle_S = x^* S y$ is an inner product on $\mathbb{K}^n$, because $S$ is positive definite. Apply the Gram Schmidt process of Chapter 6 to the standard basis $e_1, \dots, e_n$ for this product:
$$q_i = e_i - \sum_{j < i} \frac{\langle q_j, e_i \rangle_S}{\langle q_j, q_j \rangle_S} \, q_j.$$
By induction on $i$, $q_i$ is $e_i$ plus a combination of $e_1, \dots, e_{i - 1}$. The vectors $q_i$ are pairwise orthogonal for $\langle \cdot, \cdot \rangle_S$, and $q_i \ne 0$ because its coordinate at $i$ is $1$.

Let $P$ be the matrix with rows $q_1^*, \dots, q_n^*$. The row $q_i^*$ has the entry $1$ at $i$ and the entry $0$ at each $j > i$, so $P$ is lower triangular with $1$ on the diagonal. Its determinant is $1$, so $P$ is invertible. The matrix $P^*$ has the columns $q_j$, so
$$(P S P^*)_{i j} = q_i^* S q_j = \langle q_i, q_j \rangle_S.$$
This is $0$ for $i \ne j$, by orthogonality, and $\langle q_i, q_i \rangle_S > 0$ for $i = j$. So $P S P^* = D$, a diagonal matrix with positive entries.

Let $L = P^{-1}$. The inverse of an invertible lower triangular matrix is lower triangular, as in Volume 7, and its diagonal entries are the inverses of the diagonal entries of $P$, which are $1$. Last, $P^*$ is invertible with inverse $L^*$, so
$$S = P^{-1} D (P^*)^{-1} = L D L^*. \qquad \square$$

::: mathlib
`LDL.lower_conj_diag` · `Mathlib.Analysis.Matrix.LDL`

The statement is `LDL.lower hS * LDL.diag hS * (LDL.lower hS)ᴴ = S`, for `hS : S.PosDef` on an index type with `[LinearOrder n] [LocallyFiniteOrderBot n] [Fintype n]`. The step $P S P^* = D$ is `LDL.diag_eq_lowerInv_conj`, the triangular forms are `LDL.isLowerTriangular_lowerInv` and `LDL.isLowerTriangular_lower`, and the orthogonality is `LDL.lowerInv_orthogonal`.

<?decl LDL.lower_conj_diag?>
<?decl LDL.isLowerTriangular_lower?>
:::

**Corollary (Cholesky factorization).** Each positive definite matrix $S$ is $C C^*$ with $C$ lower triangular with positive diagonal entries.

*Proof.* Take $C = L D^{1/2}$, where $D^{1/2}$ is the diagonal matrix of the positive square roots of the entries of $D$. Then $C C^* = L D^{1/2} D^{1/2} L^* = S$, and the diagonal entries of $C$ are those of $D^{1/2}$. $\square$

### Examples

**Example (a $2 \times 2$ decomposition).** Let $S = \begin{pmatrix} 4 & 2 \\ 2 & 3 \end{pmatrix}$, which is positive definite since $4 > 0$ and $\det S = 8 > 0$. Gram Schmidt gives $q_1 = e_1$ and $q_2 = e_2 - \frac{\langle e_1, e_2 \rangle_S}{\langle e_1, e_1 \rangle_S} e_1 = e_2 - \frac{1}{2} e_1$. So
$$P = \begin{pmatrix} 1 & 0 \\ -1/2 & 1 \end{pmatrix}, \quad L = \begin{pmatrix} 1 & 0 \\ 1/2 & 1 \end{pmatrix}, \quad D = \begin{pmatrix} 4 & 0 \\ 0 & 2 \end{pmatrix},$$
with $D_{2 2} = q_2^* S q_2 = 3 - 2 \cdot \frac{1}{2} \cdot 2 + \frac{1}{4} \cdot 4 = 2$. A direct product confirms $L D L^* = S$. The Cholesky factor is $C = \begin{pmatrix} 2 & 0 \\ 1 & \sqrt{2} \end{pmatrix}$.

**Example (a function of a matrix).** Let $A = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$, with eigenvalues $1$ and $3$ and unit eigenvectors $(1, -1)/\sqrt{2}$ and $(1, 1)/\sqrt{2}$. The polynomial $p$ with $p(1) = 1$ and $p(3) = \sqrt{3}$ is $p(t) = 1 + \frac{\sqrt{3} - 1}{2} (t - 1)$. So
$$\sqrt{A} = p(A) = \frac{1}{2} \begin{pmatrix} \sqrt{3} + 1 & \sqrt{3} - 1 \\ \sqrt{3} - 1 & \sqrt{3} + 1 \end{pmatrix},$$
and a direct product checks that $\sqrt{A}^2 = A$.

**Example (the Loewner order is not total).** The matrices $\operatorname{diag}(1, 0)$ and $\operatorname{diag}(0, 1)$ are not comparable: their difference $\operatorname{diag}(1, -1)$ is neither positive semidefinite nor negative semidefinite.

**Counterexample (squares do not keep the order).** Let $A = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$ and $B = \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix}$. Then $B - A = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$ is positive semidefinite, so $0 \le A \le B$. But $B^2 - A^2 = \begin{pmatrix} 4 & 3 \\ 3 & 2 \end{pmatrix}$ has determinant $-1$, so it is not positive semidefinite, and $A^2 \le B^2$ is false. The function $t \mapsto t^2$ is increasing on $[0, \infty)$, but it does not keep the Loewner order.

### The library around it

- `LDL.diag_eq_lowerInv_conj`: the step $P S P^* = D$ of the proof.
- `LDL.diagEntries`: the entries of $D$, as a function on the index type.
- `Matrix.le_iff`: $A \le B$ if and only if `(B - A).PosSemidef`, under `open scoped MatrixOrder`.
- `Matrix.nonneg_iff_posSemidef`: $0 \le A$ if and only if $A$ is positive semidefinite.
- `Matrix.toNormedAddCommGroup`: the norm $\sqrt{x^* S x}$ of a positive definite matrix $S$.
- `Matrix.IsHermitian.eigenvectorUnitary`: the unitary matrix $U$ of the spectral theorem.

### Exercises

1. (A) Compute the LDL decomposition of $\begin{pmatrix} 1 & 2 \\ 2 & 5 \end{pmatrix}$, and its Cholesky factor.
2. (A) Prove that the factors $L$ and $D$ of the theorem are unique: if $L_1 D_1 L_1^* = L_2 D_2 L_2^*$, then $L_2^{-1} L_1 = D_2 L_2^* (L_1^*)^{-1} D_1^{-1}$ is both lower and upper triangular.
3. (A) Prove that $\det S = \prod_i D_{i i}$, and deduce that $\det S > 0$ for $S$ positive definite.
4. (B) Prove that $D_{k k} = \det S_k / \det S_{k - 1}$, where $S_k$ is the upper left $k \times k$ block of $S$ and $\det S_0 = 1$.
5. (B) Let $0 \le A \le B$ with $A$ and $B$ Hermitian. Prove that $C^* A C \le C^* B C$ for each matrix $C$, and that $\operatorname{tr} A \le \operatorname{tr} B$.
6. (C) Let $0 \le A \le B$ with $A$ invertible. Prove that $B^{-1} \le A^{-1}$. Hint: reduce to $A = I$ with the matrix $A^{-1/2}$.

### Notes and history

The LDL decomposition is a symmetric form of Gaussian elimination: the matrix $P$ records the row operations, and $D$ holds the pivots. The Cholesky factorization is the form used in numerical work, and it needs about half the operations of a general LU factorization. The library proves the decomposition with Gram Schmidt, as in this section, and not with elimination.

The Loewner order is named after Charles Loewner, who studied the functions $f$ such that $A \le B$ implies $f(A) \le f(B)$ for matrices of all sizes, the operator monotone functions. The square root is operator monotone, and the square is not, as the counterexample shows.

### Reference

<?reference?>
