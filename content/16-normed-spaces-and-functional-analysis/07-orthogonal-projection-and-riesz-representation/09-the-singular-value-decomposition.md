---
title: Positive operators and the singular value decomposition
kind: theory
modules:
  - Mathlib.Analysis.InnerProductSpace.Positive
  - Mathlib.Analysis.InnerProductSpace.SingularValues
explains:
  E3: [ContinuousLinearMap.IsPositive, LinearMap.singularValues]
  E2: [ContinuousLinearMap.IsPositive.conj_adjoint, ContinuousLinearMap.isPositive_iff_complex, LinearMap.support_singularValues]
  E1: auto
lower:
  ContinuousLinearMap.IsPositive.conj_adjoint: "a closure property of ContinuousLinearMap.IsPositive with a one line proof"
  ContinuousLinearMap.isPositive_iff_complex: "a criterion for ContinuousLinearMap.IsPositive over the complex numbers, by polarization"
  LinearMap.support_singularValues: "the count of the nonzero values of LinearMap.singularValues, a step of the singular value decomposition"
families: []
requires: [V07, V13, V16.C01, V16.C02, V16.C03, V16.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Positive operators and the singular value decomposition

### Overview

A positive operator is the analogue of a nonnegative real number: a symmetric operator $T$ with $\langle T x, x \rangle \ge 0$ for all $x$. The operators $S^* S$ are the main examples, and in finite dimension each positive operator has this form. Positive operators give the Loewner order on operators, and they are the subject of the functional calculus of a later chapter.

The singular values of a linear map $T : E \to F$ between finite dimensional spaces are the square roots of the eigenvalues of the positive operator $T^* T$. The singular value decomposition says that $T$ maps an orthonormal basis of $E$ to an orthogonal family in $F$, with the singular values as the lengths:
$$T x = \sum_{i < r} \sigma_i \langle e_i, x \rangle f_i.$$
So each linear map between inner product spaces is diagonal in a good pair of orthonormal bases. This is the theorem behind low rank approximation, principal component analysis and the norm determinant of Chapter 6.

Section 4 of this chapter lists the library around positive operators and singular values. This section proves the main facts.

### Definitions

In this section, $\mathbb{K}$ is $\mathbb{R}$ or $\mathbb{C}$, $E$ and $F$ are inner product spaces over $\mathbb{K}$, and the inner product is conjugate linear in the first variable. An operator $T$ on $E$ is symmetric if $\langle T x, y \rangle = \langle x, T y \rangle$ for all $x, y$, as in Section 3.

**Definition (positive operator).** A bounded operator $T : E \to E$ is positive, written $T \ge 0$, if $T$ is symmetric and $\mathrm{Re} \langle T x, x \rangle \ge 0$ for all $x \in E$.

For a symmetric $T$, the number $\langle T x, x \rangle$ is real, because $\langle T x, x \rangle = \langle x, T x \rangle = \overline{\langle T x, x \rangle}$. So the real part in the definition is only a matter of form: a positive operator has $\langle T x, x \rangle \ge 0$. The symmetry is a real condition over $\mathbb{R}$. The rotation $T(x_1, x_2) = (-x_2, x_1)$ of $\mathbb{R}^2$ has $\langle T x, x \rangle = 0$ for all $x$, but it is not symmetric, so it is not positive.

::: mathlib
`ContinuousLinearMap.IsPositive` · `Mathlib.Analysis.InnerProductSpace.Positive`

The definition `ContinuousLinearMap.IsPositive T` for `T : E →L[𝕜] E` is `T.IsSymmetric ∧ ∀ x, 0 ≤ T.reApplyInnerSelf x`, where `T.reApplyInnerSelf x` is $\mathrm{Re} \langle T x, x \rangle$. The lemma `ContinuousLinearMap.isPositive_def` unfolds it. The predicate `LinearMap.IsPositive` is the same for linear maps that are not bounded, and `ContinuousLinearMap.isPositive_toLinearMap_iff` connects the two. On a Hilbert space, `0 ≤ T` in the Loewner order means `T.IsPositive`.

<?decl ContinuousLinearMap.IsPositive?>
:::

**Examples.** The identity is positive, since $\langle x, x \rangle = \|x\|^2$. An orthogonal projection $P$ is positive, since $\langle P x, x \rangle = \langle P x, P x \rangle = \|P x\|^2$. On $\ell^2(\mathbb{N})$, the diagonal operator $(x_n) \mapsto (a_n x_n)$ with a bounded sequence of reals $a_n$ is positive if and only if $a_n \ge 0$ for all $n$: the value of $\langle T x, x \rangle$ is $\sum_n a_n |x_n|^2$, and $x = e_n$ gives $a_n$. For each bounded $S : E \to F$ between Hilbert spaces, $S^* S$ is positive, by the proposition on closure properties below.

Let $T : E \to F$ be a linear map between finite dimensional inner product spaces, with $n = \dim E$. The operator $T^* T$ on $E$ is symmetric, and $\langle T^* T x, x \rangle = \|T x\|^2 \ge 0$, so it is positive. By the spectral theorem of Section 3, $E$ has an orthonormal basis $e_0, \dots, e_{n - 1}$ of eigenvectors of $T^* T$, with real eigenvalues $\lambda_0 \ge \lambda_1 \ge \dots \ge \lambda_{n - 1}$. Each $\lambda_i = \langle T^* T e_i, e_i \rangle = \|T e_i\|^2$ is $\ge 0$.

**Definition (singular values).** The singular values of $T$ are the numbers $\sigma_i = \sqrt{\lambda_i}$ for $i < n$, and $\sigma_i = 0$ for $i \ge n$.

So $\sigma_0 \ge \sigma_1 \ge \dots \ge 0$ is a decreasing sequence indexed by $\mathbb{N}$, with only finitely many nonzero terms. The singular values are determined by $T$, because the eigenvalues of $T^* T$, counted with multiplicity, are determined by $T^* T$.

::: mathlib
`LinearMap.singularValues` · `Mathlib.Analysis.InnerProductSpace.SingularValues`

The definition `LinearMap.singularValues T : ℕ →₀ ℝ` is a finitely supported function on `ℕ`. The index starts at $0$ for the largest value. The lemmas `LinearMap.singularValues_of_lt` and `LinearMap.sq_singularValues_of_lt` give $\sigma_i = \sqrt{\lambda_i}$ and $\sigma_i^2 = \lambda_i$ for $i < \dim E$, with the eigenvalues of `T.isSymmetric_adjoint_comp_self`. The lemma `LinearMap.singularValues_antitone` says that the sequence is decreasing.

<?decl LinearMap.singularValues?>
:::

**Examples.** Let $T$ be the map of $\mathbb{R}^2$ with $T e_0 = 2 e_1$ and $T e_1 = 0$, the matrix $\begin{pmatrix} 0 & 0 \\ 2 & 0 \end{pmatrix}$. Then $T^* T = \operatorname{diag}(4, 0)$, and the singular values are $2, 0, 0, \dots$. The eigenvalues of $T$ are both $0$: singular values and eigenvalues are different things. For a linear isometry $U$, $U^* U = 1$, so all the $n$ first singular values are $1$. For the diagonal map $\operatorname{diag}(a_0, \dots, a_{n - 1})$ of $\mathbb{K}^n$, the singular values are the numbers $|a_i|$ in decreasing order.

### Theorems and proofs

**Proposition (closure properties).** Let $E$ and $F$ be Hilbert spaces, $T, T'$ positive operators on $E$, $c \ge 0$ and $S : E \to F$ bounded. Then $T + T'$, $c T$ and $S T S^*$ are positive. If $T$ is a positive operator on $F$, then $S^* T S$ is positive. In particular $S^* S \ge 0$ and $S S^* \ge 0$.

*Proof.* Sums and nonnegative multiples keep both conditions. The adjoint of $S T S^*$ is $S^{**} T^* S^* = S T S^*$, because $T^* = T$ for a symmetric bounded operator on a Hilbert space. For $y \in F$, $\langle S T S^* y, y \rangle = \langle T (S^* y), S^* y \rangle$, whose real part is $\ge 0$. The case $S^* T S$ is the same with $S^*$ in place of $S$, and $T = 1$ gives $S^* S$ and $S S^*$. $\square$

::: mathlib
`ContinuousLinearMap.IsPositive.conj_adjoint` · `Mathlib.Analysis.InnerProductSpace.Positive`

The statement is `(S ∘L T ∘L S†).IsPositive` for `hT : T.IsPositive` and `S : E →L[𝕜] F`, with `S†` the adjoint, and both spaces complete. The other cases are `ContinuousLinearMap.IsPositive.adjoint_conj`, `ContinuousLinearMap.IsPositive.add` and `ContinuousLinearMap.IsPositive.smul_of_nonneg`.

<?decl ContinuousLinearMap.IsPositive.conj_adjoint?>
:::

Over $\mathbb{C}$, the symmetry in the definition comes for free.

**Proposition (positivity over the complex numbers).** Let $E$ be a complex inner product space and $T$ a bounded operator on $E$. Then $T$ is positive if and only if $\langle T x, x \rangle$ is a real number $\ge 0$ for each $x$.

*Proof.* A positive operator has this property, by the remark after the definition. For the converse, put $q(z) = \langle z, T z \rangle$, which is $\overline{\langle T z, z \rangle}$, so $q$ is real valued. Expand $q(x + i^k y)$ for $k = 0, 1, 2, 3$, multiply by $i^{-k}$ and add. The terms in $\langle x, T x \rangle$, $\langle y, T y \rangle$ and $\langle y, T x \rangle$ have the factors $\sum_k i^{-k} = 0$ and $\sum_k (-1)^k = 0$, which gives the polarization identity
$$\langle x, T y \rangle = \frac{1}{4} \sum_{k = 0}^{3} i^{-k} \, q(x + i^k y).$$
Now $\langle T x, y \rangle = \overline{\langle y, T x \rangle}$. Apply the identity to $\langle y, T x \rangle$, conjugate with $q$ real, and use $q(y + i^k x) = q(i^k (x + i^{-k} y)) = q(x + i^{-k} y)$. With the change of index $k \mapsto -k$ modulo $4$, the result is the right side of the identity. So $\langle T x, y \rangle = \langle x, T y \rangle$, and $T$ is symmetric. $\square$

The proposition is false over $\mathbb{R}$: the rotation of $\mathbb{R}^2$ after the definition has $\langle T x, x \rangle = 0$ for all $x$ and is not symmetric.

::: mathlib
`ContinuousLinearMap.isPositive_iff_complex` · `Mathlib.Analysis.InnerProductSpace.Positive`

The statement is `T.IsPositive ↔ ∀ x, (re ⟪T x, x⟫_ℂ : ℂ) = ⟪T x, x⟫_ℂ ∧ 0 ≤ re ⟪T x, x⟫_ℂ` for `T : E' →L[ℂ] E'`. The first condition says that the number is real. The version for linear maps is `LinearMap.isPositive_iff_complex`.

<?decl ContinuousLinearMap.isPositive_iff_complex?>
:::

**Theorem (singular value decomposition).** Let $T : E \to F$ be a linear map between finite dimensional inner product spaces, with $n = \dim E$ and $r = \operatorname{rank} T$. Let $e_0, \dots, e_{n - 1}$ be an orthonormal basis of eigenvectors of $T^* T$ with eigenvalues $\sigma_0^2 \ge \dots \ge \sigma_{n - 1}^2$. Then:

1. $\sigma_i > 0$ exactly for $i < r$;
2. the vectors $f_i = \sigma_i^{-1} T e_i$, for $i < r$, are orthonormal in $F$;
3. for all $x \in E$,
$$T x = \sum_{i < r} \sigma_i \langle e_i, x \rangle f_i.$$

*Proof.* For all $i, j$,
$$\langle T e_i, T e_j \rangle = \langle e_i, T^* T e_j \rangle = \sigma_j^2 \langle e_i, e_j \rangle.$$
So the vectors $T e_i$ are pairwise orthogonal, and $\|T e_i\| = \sigma_i$.

Part 1. The vectors $T e_i$ with $\sigma_i > 0$ are nonzero and orthogonal, so they are linearly independent. The vectors with $\sigma_i = 0$ are $0$. So the range of $T$, which is spanned by all $T e_i$, has dimension equal to the number of $i$ with $\sigma_i > 0$. As the sequence is decreasing, these indices are the $i < r$.

Part 2. For $i, j < r$, $\langle f_i, f_j \rangle = \sigma_i^{-1} \sigma_j^{-1} \sigma_j^2 \langle e_i, e_j \rangle$, which is $1$ for $i = j$ and $0$ otherwise.

Part 3. Write $x = \sum_{i < n} \langle e_i, x \rangle e_i$. Then $T x = \sum_{i < n} \langle e_i, x \rangle T e_i$. The terms with $i \ge r$ vanish, and $T e_i = \sigma_i f_i$ for $i < r$. $\square$

Part 1 says that the number of nonzero singular values is the rank. In the library this is the support of the finitely supported function.

::: mathlib
`LinearMap.support_singularValues` · `Mathlib.Analysis.InnerProductSpace.SingularValues`

The statement is `T.singularValues.support = Finset.range (finrank 𝕜 T.range)`. The lemmas `LinearMap.card_support_singularValues` and `LinearMap.singularValues_pos_iff_lt_finrank_range` are the forms with a count and with one index.

<?decl LinearMap.support_singularValues?>
:::

**Corollary (the norm is the largest singular value).** With the notation of the theorem and $E \ne 0$, $\|T\| = \sigma_0$.

*Proof.* For $x = \sum_i c_i e_i$, the theorem gives $\|T x\|^2 = \sum_{i < r} \sigma_i^2 |c_i|^2 \le \sigma_0^2 \sum_i |c_i|^2 = \sigma_0^2 \|x\|^2$. So $\|T\| \le \sigma_0$, and $x = e_0$ gives equality. $\square$

### Examples

**Example (a $2 \times 2$ matrix).** Let $T$ be the map of $\mathbb{R}^2$ with matrix $A = \begin{pmatrix} 3 & 0 \\ 4 & 5 \end{pmatrix}$. Then
$$A^{T} A = \begin{pmatrix} 25 & 20 \\ 20 & 25 \end{pmatrix},$$
with eigenvalues $45$ and $5$ and unit eigenvectors $e_0 = (1, 1)/\sqrt{2}$ and $e_1 = (1, -1)/\sqrt{2}$. So $\sigma_0 = 3 \sqrt{5}$ and $\sigma_1 = \sqrt{5}$. The images are $T e_0 = (3, 9)/\sqrt{2}$ and $T e_1 = (3, -1)/\sqrt{2}$, with lengths $\sqrt{45}$ and $\sqrt{5}$, and they are orthogonal: $9 - 9 = 0$. So $f_0 = (1, 3)/\sqrt{10}$ and $f_1 = (3, -1)/\sqrt{10}$. The product $\sigma_0 \sigma_1 = 15$ is $|\det A|$, and $\|T\| = 3 \sqrt{5}$.

**Example (a map of rank one).** Let $T x = \langle u, x \rangle v$ with $u \in E$ and $v \in F$ nonzero. Then $T^* y = \langle v, y \rangle u$ and $T^* T x = \|v\|^2 \langle u, x \rangle u$. Its only nonzero eigenvalue is $\|u\|^2 \|v\|^2$, with eigenvector $u$. So $\sigma_0 = \|u\| \, \|v\|$ and $\sigma_i = 0$ for $i \ge 1$, in accord with the rank $1$. The decomposition is $e_0 = u / \|u\|$ and $f_0 = v / \|v\|$.

**Counterexample (positivity is not a condition on the entries).** The matrix $\begin{pmatrix} 1 & 2 \\ 2 & 1 \end{pmatrix}$ has positive entries, but $x = (1, -1)$ gives $\langle A x, x \rangle = -2$, so it is not positive. The matrix $\begin{pmatrix} 1 & -1 \\ -1 & 1 \end{pmatrix}$ has negative entries, but $\langle A x, x \rangle = (x_1 - x_2)^2 \ge 0$, so it is positive.

### The library around it

- `LinearMap.IsPositive`: the same predicate for linear maps, used in finite dimension.
- `ContinuousLinearMap.IsPositive.adjoint_conj`: $S^* T S \ge 0$ for $T \ge 0$.
- `LinearMap.isPositive_adjoint_comp_self`: $T^* T \ge 0$ for a linear map in finite dimension.
- `LinearMap.IsPositive.nonneg_eigenvalues`: the eigenvalues of a positive operator are $\ge 0$.
- `LinearMap.singularValues_antitone`: the singular values decrease.
- `LinearMap.card_support_singularValues`: the number of nonzero singular values is the rank.
- `LinearMap.hasEigenvalue_adjoint_comp_self_sq_singularValues`: $\sigma_i^2$ is an eigenvalue of $T^* T$ for $i < \dim E$.

### Exercises

1. (A) Prove that a positive operator $T$ with $\langle T x, x \rangle = 0$ has $T x = 0$. Hint: apply the inequality of Cauchy and Schwarz to the semi inner product $\langle T x, y \rangle$.
2. (A) Compute the singular values of $\begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$ and of $\begin{pmatrix} 1 & 2 & 2 \end{pmatrix}$, as maps $\mathbb{R}^2 \to \mathbb{R}^2$ and $\mathbb{R}^3 \to \mathbb{R}$.
3. (A) Prove that $T$ and $T^*$ have the same nonzero singular values.
4. (B) Prove that $\sum_i \sigma_i^2 = \sum_i \|T b_i\|^2$ for each orthonormal basis $(b_i)$ of $E$.
5. (B) Prove that the smallest singular value $\sigma_{n - 1}$ is $\min \{ \|T x\| : \|x\| = 1 \}$.
6. (C) Let $T$ have rank $r$ and $k < r$. Prove that $T_k x = \sum_{i < k} \sigma_i \langle e_i, x \rangle f_i$ satisfies $\|T - T_k\| = \sigma_k$, and that each map $R$ of rank at most $k$ has $\|T - R\| \ge \sigma_k$.

### Notes and history

Beltrami and Jordan studied the singular value decomposition of a real matrix in the theory of bilinear forms. Exercise 6 is the theorem of Eckart and Young on the best approximation of a matrix by matrices of lower rank, the basis of principal component analysis. Schmidt studied the same decomposition for integral operators, and in infinite dimension the singular values of a compact operator lead to the Schatten classes.

The library defines the singular values as a finitely supported sequence on $\mathbb{N}$, not as a vector of length $\dim E$. With this choice, the singular values of $T$ and of $T^*$ live in the same type, and the statement on the rank needs no cast between index types.

### Reference

<?reference?>
