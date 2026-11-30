---
title: The norm and the spectrum of a C*-algebra
kind: theory
modules:
  - Mathlib.Analysis.CStarAlgebra.Basic
  - Mathlib.Analysis.CStarAlgebra.Spectrum
  - Mathlib.Analysis.CStarAlgebra.Hom
  - Mathlib.Analysis.CStarAlgebra.Matrix
  - Mathlib.Analysis.CStarAlgebra.Exponential
explains:
  E3: [CStarRing, IsStarNormal.spectralRadius_eq_nnNorm, StarSubalgebra.spectrum_eq]
  E2: [IsSelfAdjoint.spectralRadius_eq_nnNorm, IsSelfAdjoint.mem_spectrum_eq_re, selfAdjoint.expUnitary, Unitary.spectrum_subset_circle, StarSubalgebra.coe_isUnit, NonUnitalStarAlgHom.norm_map, Matrix.instCStarRing, entry_norm_bound_of_unitary]
  E1: auto
lower:
  IsSelfAdjoint.spectralRadius_eq_nnNorm: "the self-adjoint case of IsStarNormal.spectralRadius_eq_nnNorm and the first step of its proof"
  IsSelfAdjoint.mem_spectrum_eq_re: "a lemma on the way to spectral permanence, with a proof of a few lines from the exponential and the spectrum of a unitary"
  selfAdjoint.expUnitary: "the exponential of i times a self-adjoint element, a packaged unitary used in the proof of IsSelfAdjoint.mem_spectrum_eq_re"
  Unitary.spectrum_subset_circle: "a short consequence of the C*-identity, since a unitary and its inverse have norm 1"
  StarSubalgebra.coe_isUnit: "the statement on units behind StarSubalgebra.spectrum_eq, and its main step"
  NonUnitalStarAlgHom.norm_map: "an application of the spectral radius formula and of the spectrum of self-adjoint elements under an injective star homomorphism"
  Matrix.instCStarRing: "an instance for the example of matrices with the operator norm, with the C*-identity from the norm of an adjoint"
  entry_norm_bound_of_unitary: "an estimate on the entries of a unitary matrix, from the fact that its columns are unit vectors"
families: []
requires: [V07, V13, V16.C01, V16.C02, V16.C06, V16.C09]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The norm and the spectrum of a C*-algebra

### Overview

Section 1 of this chapter lists the classes of C*-rings and C*-algebras. This section proves the first theorems that make these algebras special among Banach algebras. In a general Banach algebra, the norm and the spectrum are related only by the inequality $r(a) \le \|a\|$ for the spectral radius. In a C*-algebra, the norm of a normal element equals its spectral radius. So the norm is determined by the algebra and the star operation. A consequence is that an injective star homomorphism between C*-algebras is an isometry.

The second theorem is spectral permanence. Let $S$ be a closed star subalgebra of a C*-algebra $A$ with the same unit. An element $a \in S$ can have an inverse in $A$ and no inverse in $S$, a priori, and then the spectrum of $a$ in $S$ is larger than the spectrum in $A$. In a general Banach algebra this happens. Let $A = C(\mathbb{T})$ be the algebra of continuous functions on the unit circle, and let $S$ be the closure of the polynomials in $z$. The function $z$ has the inverse $\bar z$ in $A$. It has no inverse in $S$, since each $f \in S$ extends to a holomorphic function on the open disc, and $z f = 1$ fails at $0$. So the spectrum of $z$ is the circle in $A$ and the closed disc in $S$. Here $S$ is not closed under the star operation. In a C*-algebra it never happens: the spectrum of $a$ in $S$ equals its spectrum in $A$.

These two results are the basis of the continuous functional calculus of Section 2 and of the theory of Gelfand and Naimark of Section 8.

### Definitions

A *star ring* is a ring $A$ with an involution $a \mapsto a^*$ that reverses products: $(ab)^* = b^* a^*$. An element $a$ is *self-adjoint* if $a^* = a$, *normal* if $a^* a = a a^*$, and *unitary* if $u^* u = u u^* = 1$.

**Definition (C*-ring).** A normed ring $A$ with a star operation is a *C*-ring* if
$$\|x^* x\| = \|x\|\, \|x\| \quad \text{for each } x \in A.$$
This equation is the *C*-identity*. A *C*-algebra* is a complete C*-ring which is a normed algebra over $\mathbb{C}$, with a star operation compatible with the scalars.

::: mathlib
`CStarRing` · `Mathlib.Analysis.CStarAlgebra.Basic`

The class `CStarRing E` takes a non-unital normed ring with a star operation. Its field `CStarRing.norm_mul_self_le` is only the inequality $\|x\|\, \|x\| \le \|x^* x\|$, since the other inequality holds in each normed ring with an isometric star operation, and the identity is the lemma `CStarRing.norm_star_mul_self`. Other forms are `CStarRing.norm_self_mul_star` and `CStarRing.norm_coe_unitary`. The classes `CStarAlgebra` and `NonUnitalCStarAlgebra` of Section 1 add completeness, the complex scalars and the star module structure.

<?decl CStarRing?>
:::

The C*-identity has quick consequences. Since $\|x\|^2 = \|x^* x\| \le \|x^*\|\, \|x\|$, the inequality $\|x\| \le \|x^*\|$ holds for each $x$, and with $x^*$ in place of $x$, the equality $\|x^*\| = \|x\|$. In a nonzero unital C*-ring, $\|1\|^2 = \|1^* 1\| = \|1\|$, so $\|1\| = 1$. If $u$ is unitary, then $\|u\|^2 = \|u^* u\| = 1$, so $\|u\| = 1$.

Each C*-algebra in this section has the following examples in mind.

1. The field $\mathbb{C}$, with the complex conjugation, is a C*-algebra: $|\bar z z| = |z|^2$.
2. The algebra $C(X)$ of continuous complex functions on a compact space $X$ with the sup norm and $f^* = \bar f$ is a commutative C*-algebra.
3. The algebra $B(H)$ of bounded operators on a complex Hilbert space $H$, with the operator norm and the adjoint, is a C*-algebra. For $T \in B(H)$ and a unit vector $x$, $\|Tx\|^2 = \langle T^* T x, x \rangle \le \|T^* T\|$, so $\|T\|^2 \le \|T^* T\|$, and the other inequality holds in each normed algebra with $\|T^*\| = \|T\|$.
4. The matrices $M_n(\mathbb{C})$ with the operator norm of $\mathbb{C}^n$ with the Euclidean norm are the case $H = \mathbb{C}^n$ of the last example.

The matrix example needs a choice of norm. With the norm $\max_{i,j} |a_{ij}|$ or the Frobenius norm, the C*-identity fails. In Lean, the operator norm on matrices is not a global instance. It is the definition `Matrix.instL2OpNormedRing`, which a user enables in a local scope, and `Matrix.instCStarRing` is the C*-identity for it. Its proof is the computation of the last example, `Matrix.l2_opNorm_conjTranspose_mul_self`. For a unitary matrix $U$, the columns are unit vectors, since $U^* U = 1$ says $\sum_i |U_{ij}|^2 = 1$. So each entry has $|U_{ij}| \le 1$. This is `entry_norm_bound_of_unitary`.

### Theorems and proofs

In this part, $A$ is a unital C*-algebra. The spectrum $\sigma(a)$ of $a \in A$ is the set of $\lambda \in \mathbb{C}$ such that $a - \lambda$ has no inverse, and $r(a) = \sup \{|\lambda| : \lambda \in \sigma(a)\}$ is the spectral radius. Chapter 9 proves that $\sigma(a)$ is compact and nonempty, and the formula of Gelfand $r(a) = \lim_n \|a^n\|^{1/n}$.

**Theorem 1 (the norm of a normal element).** Let $a \in A$ be normal. Then $r(a) = \|a\|$.

*Proof.* First let $b$ be self-adjoint. The C*-identity gives $\|b^2\| = \|b^* b\| = \|b\|^2$. The element $b^2$ is again self-adjoint, so by induction $\|b^{2^k}\| = \|b\|^{2^k}$ for each $k$. Along the subsequence $n = 2^k$, the formula of Gelfand gives $r(b) = \lim_k \|b^{2^k}\|^{2^{-k}} = \|b\|$.

Now let $a$ be normal. The element $a^* a$ is self-adjoint. Since $a$ commutes with $a^*$, $(a^n)^* a^n = (a^* a)^n$ for each $n$. With the C*-identity and the self-adjoint case,
$$\|a^{2^k}\|^2 = \|(a^* a)^{2^k}\| = \|a^* a\|^{2^k} = \|a\|^{2^{k+1}}.$$
So $\|a^{2^k}\| = \|a\|^{2^k}$, and the formula of Gelfand gives $r(a) = \|a\|$ as before. $\square$

::: mathlib
`IsStarNormal.spectralRadius_eq_nnNorm` · `Mathlib.Analysis.CStarAlgebra.Spectrum`

The statement is `spectralRadius ℂ a = ‖a‖₊` for `a` in a `CStarAlgebra` with `[IsStarNormal a]`. The spectral radius takes values in the extended nonnegative reals, so the norm appears with the coercion of `‖a‖₊`. The self-adjoint case is `IsSelfAdjoint.spectralRadius_eq_nnNorm`, and the proof uses `IsSelfAdjoint.nnNorm_pow_two_pow` and `spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius`.

<?decl IsStarNormal.spectralRadius_eq_nnNorm?>
:::

So the norm of a C*-algebra is determined by its algebraic structure: $\|a\|^2 = \|a^* a\| = r(a^* a)$ for each $a$, and the spectral radius depends only on the ring and the star operation. In Lean, this is `IsSelfAdjoint.spectralRadius_eq_nnNorm` applied to $a^* a$.

**Lemma 2 (unitaries).** Let $u \in A$ be unitary. Then $\sigma(u)$ is a subset of the unit circle.

*Proof.* The C*-identity gives $\|u\| = 1$, as in the definitions. So $|\lambda| \le r(u) \le 1$ for $\lambda \in \sigma(u)$. The inverse $u^{-1} = u^*$ is also unitary, so $\sigma(u^{-1})$ is in the closed unit disc. For $\lambda \in \sigma(u)$, $\lambda \ne 0$ since $u$ is invertible, and $\lambda^{-1} \in \sigma(u^{-1})$. So $|\lambda^{-1}| \le 1$, and $|\lambda| = 1$. $\square$

This is `Unitary.spectrum_subset_circle`, for an element of the submonoid `unitary E` of a complete C*-ring that is a normed algebra.

**Lemma 3 (self-adjoint elements have real spectrum).** Let $a \in A$ be self-adjoint. Then $\sigma(a) \subseteq \mathbb{R}$.

*Proof.* Let $u = \exp(i a)$. The star operation is continuous and $(ia)^* = -ia$, so the series of the exponential gives $u^* = \exp(-i a)$. The elements $ia$ and $-ia$ commute, so $u^* u = \exp(0) = 1$ and $u u^* = 1$. So $u$ is unitary. For $\lambda \in \sigma(a)$, the spectral mapping property of the exponential gives $\exp(i \lambda) \in \sigma(u)$. By Lemma 2, $|\exp(i\lambda)| = e^{-\operatorname{Im} \lambda} = 1$, so $\operatorname{Im} \lambda = 0$. $\square$

In Lean, the unitary $\exp(ia)$ is `selfAdjoint.expUnitary`, a map from the self-adjoint elements to the unitary elements, with the value given by `selfAdjoint.expUnitary_coe`. The spectral mapping step is `exp_mem_spectrum_exp`, and the lemma is `IsSelfAdjoint.mem_spectrum_eq_re`, in the form $z = \operatorname{Re} z$.

**Theorem 4 (spectral permanence).** Let $S$ be a closed star subalgebra of $A$ that contains the unit, and let $a \in S$. Then $a$ is invertible in $S$ if and only if it is invertible in $A$. So $\sigma_S(a) = \sigma_A(a)$.

*Proof.* An inverse in $S$ is an inverse in $A$. For the converse, the first step is a boundary property. Let $b \in S$ and let $\lambda$ be a point of the frontier of $\sigma_S(b)$. Suppose that $\lambda \notin \sigma_A(b)$. There are $\lambda_n \notin \sigma_S(b)$ with $\lambda_n \to \lambda$. The inverses $(b - \lambda_n)^{-1}$ are in $S$, and since inversion is continuous in $A$, they converge to $(b - \lambda)^{-1}$. Since $S$ is closed, this limit is in $S$. So $\lambda \notin \sigma_S(b)$, which contradicts $\lambda \in \sigma_S(b)$, since the spectrum is closed. So the frontier of $\sigma_S(b)$ is a subset of $\sigma_A(b)$.

Now let $b \in S$ be self-adjoint. The algebra $S$ is a C*-algebra, so $\sigma_S(b) \subseteq \mathbb{R}$ by Lemma 3. A compact subset of $\mathbb{R}$ has empty interior in $\mathbb{C}$, so it is equal to its frontier. So $\sigma_S(b) \subseteq \sigma_A(b)$, and $\sigma_A(b) \subseteq \sigma_S(b)$ always holds. So $\sigma_S(b) = \sigma_A(b)$.

Let $a \in S$ be invertible in $A$. Then $a^* a$ and $a a^*$ are invertible in $A$ and self-adjoint. So $0 \notin \sigma_A(a^* a) = \sigma_S(a^* a)$, and $a^* a$ has an inverse $c$ in $S$. In the same way, $a a^*$ has an inverse $d$ in $S$. Then $c a^*$ is a left inverse of $a$ and $a^* d$ is a right inverse of $a$, both in $S$. So they are equal, and $a$ is invertible in $S$. $\square$

::: mathlib
`StarSubalgebra.spectrum_eq` · `Mathlib.Analysis.CStarAlgebra.Spectrum`

The subalgebra is a `StarSubalgebra ℂ A` with the instance argument `IsClosed (S : Set A)`, and the statement is `spectrum ℂ a = spectrum ℂ (a : A)` for `a : S`. The statement on units is `StarSubalgebra.coe_isUnit`. Its proof uses `Subalgebra.spectrum_eq_of_isPreconnected_compl`, a form of the boundary property, with `IsSelfAdjoint.isConnected_spectrum_compl`.

<?decl StarSubalgebra.spectrum_eq?>
:::

**Corollary 5 (injective star homomorphisms are isometric).** Let $\varphi : A \to B$ be an injective star homomorphism between C*-algebras, unital or not. Then $\|\varphi(a)\| = \|a\|$ for each $a \in A$.

*Proof idea.* The unitization reduces the statement to unital algebras and a unital $\varphi$. By the C*-identity, it is enough to prove $\|\varphi(b)\| = \|b\|$ for the self-adjoint $b = a^* a$. By Theorem 1, the two norms are the spectral radii of $b$ and $\varphi(b)$. A homomorphism sends invertible elements to invertible elements, so $\sigma(\varphi(b)) \subseteq \sigma(b)$. Suppose that $\lambda \in \sigma(b) \setminus \sigma(\varphi(b))$. Take a continuous function $f$ on $\sigma(b)$ that is $0$ on $\sigma(\varphi(b))$ with $f(\lambda) = 1$. With the functional calculus of Section 2, $\varphi(f(b)) = f(\varphi(b)) = 0$, but $f(b) \ne 0$ since $1 \in \sigma(f(b))$. This contradicts the injectivity, so the spectra and the radii are equal. $\square$

In Lean, the result is `NonUnitalStarAlgHom.norm_map`, for a type `F` of maps with `NonUnitalAlgHomClass F ℂ A B` and `StarHomClass F A B`. The step with the spectra is `IsSelfAdjoint.map_spectrum_real`, and `NonUnitalStarAlgHom.isometry` is the form with `Isometry`.

### Examples

**Example 1 (a self-adjoint matrix).** Let $a = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ in $M_2(\mathbb{C})$ with the operator norm. The matrix is self-adjoint, and its eigenvalues are $1$ and $3$. So $\sigma(a) = \{1, 3\}$, and Theorem 1 gives $\|a\| = 3$. A direct check: the unit vector $x = (1, 1)/\sqrt2$ has $a x = 3x$, so $\|a\| \ge 3$. The spectrum is real, as Lemma 3 says.

**Example 2 (a nilpotent matrix).** Let $n = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$. Then $n^2 = 0$, so $\sigma(n) = \{0\}$ and $r(n) = 0$, but $\|n\| = 1$. Theorem 1 does not apply, since $n^* n = \operatorname{diag}(0, 1)$ and $n n^* = \operatorname{diag}(1, 0)$, so $n$ is not normal. The C*-identity still holds: $\|n^* n\| = 1 = \|n\|^2$. This also gives $\|n\|^2 = r(n^* n)$, as in the remark after Theorem 1.

**Example 3 (a unitary matrix).** The rotation $u = \begin{pmatrix} \cos t & -\sin t \\ \sin t & \cos t \end{pmatrix}$ is unitary, with eigenvalues $e^{\pm i t}$ on the unit circle, as Lemma 2 says. Each entry has modulus at most $1$, as `entry_norm_bound_of_unitary` says. The matrix $u$ is $\exp(i a)$ for the self-adjoint $a = \begin{pmatrix} 0 & i t \\ -i t & 0 \end{pmatrix}$, whose eigenvalues are $\pm t$.

**Example 4 (spectral permanence in a commutative case).** Let $A = C([0, 1])$ and let $S$ be the closed star subalgebra of the functions that are constant on $[0, \tfrac12]$. For $f \in S$, the spectrum of $f$ in $A$ is its range $f([0, 1])$. Theorem 4 says that the spectrum in $S$ is the same set. A direct check: if $f$ has no zero, then $1/f$ is continuous and constant on $[0, \tfrac12]$, so it is in $S$.

### The library around it

The file `Mathlib.Analysis.CStarAlgebra.Spectrum` also has `spectrum.subset_circle_of_unitary` for an element with membership in `unitary E`, and `CStarAlgebra.toReal_spectralRadius_star_mul_self_eq_norm_sq` for the formula $\|a\|^2 = r(a^* a)$. The real spectrum of a self-adjoint element is also expressed by `IsSelfAdjoint.im_eq_zero_of_mem_spectrum` and `IsSelfAdjoint.val_re_map_spectrum`. The lemma `StarSubalgebra.mem_spectrum_iff` is the pointwise form of spectral permanence. The bound for any star homomorphism is `NonUnitalStarAlgHom.norm_apply_le`: a star homomorphism between C*-algebras has norm at most $1$, even when it is not injective. The file `Mathlib.Analysis.CStarAlgebra.Unitization` gives the C*-norm on the unitization, with the instance `Unitization.instCStarRing`.

### Exercises

1. (A) Show that $\|x^*\| = \|x\|$ in each C*-ring, and that $\|1\| = 1$ in a nonzero unital C*-ring.
2. (A) Compute the norm of $\operatorname{diag}(1, -2, 3i)$ in $M_3(\mathbb{C})$ with Theorem 1.
3. (A) Let $p$ be a nonzero projection, $p = p^* = p^2$. Show that $\|p\| = 1$.
4. (B) Show that the matrix $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ has spectral radius $1$ and norm larger than $1$. Which hypothesis of Theorem 1 fails?
5. (B) Let $a$ be self-adjoint. Show that $\exp(ia)$ is unitary without the series, from the derivative of $t \mapsto \exp(-ita) \exp(ita)$.
6. (B) Show that a star homomorphism between C*-algebras satisfies $\|\varphi(a)\| \le \|a\|$. Use $\|\varphi(a)\|^2 = r(\varphi(a^* a))$ and $\sigma(\varphi(b)) \subseteq \sigma(b)$.
7. (C) Show that a C*-algebra has only one norm that makes it a C*-algebra. Use the remark after Theorem 1.

### Notes and history

The C*-identity is the axiom of Gelfand and Naimark in its final form. Their first list of axioms had extra conditions, which later work showed to be consequences of the identity. Spectral permanence is the reason that the spectrum of an element of a C*-algebra does not depend on the ambient algebra, so that a statement on the spectrum of an operator does not depend on the algebra of operators in which it is studied. The uniqueness of the C*-norm in Exercise 7 shows that a C*-algebra is determined by its algebraic structure.

### Reference

<?reference?>
