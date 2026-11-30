---
title: The spectral norm and the uniqueness of the extension
kind: theory
modules:
  - Mathlib.Analysis.Normed.Unbundled.SpectralNorm
  - Mathlib.Analysis.Normed.Unbundled.FiniteExtension
  - Mathlib.Analysis.Normed.Unbundled.InvariantExtension
  - Mathlib.Analysis.Normed.Field.Ultra
  - Mathlib.Analysis.Normed.Field.WithAbs
explains:
  E3: [spectralNorm, spectralNorm_unique]
  E2: [spectralNorm_extends, spectralNorm_eq_of_equiv, norm_le_spectralNorm, isPowMul_spectralNorm, isNonarchimedean_spectralNorm, spectralNorm_eq_iSup_of_finiteDimensional_normal, spectralAlgNorm_mul, spectralNorm.completeSpace, Module.Basis.norm, Module.Basis.norm_mul_le_const_mul_norm, IsUltrametricDist.algNormOfAlgEquiv, IsUltrametricDist.algNormOfAlgEquiv_extends, IsUltrametricDist.isPowMul_algNormOfAlgEquiv, IsUltrametricDist.isNonarchimedean_algNormOfAlgEquiv, IsUltrametricDist.invariantExtension_extends, IsUltrametricDist.isPowMul_invariantExtension, IsUltrametricDist.isNonarchimedean_invariantExtension, IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one, AbsoluteValue.Completion.algebraOfLiesOver, AbsoluteValue.Completion.algebra_eq_of_liesOver]
  E1: auto
lower:
  spectralNorm_extends: "a property of the definition spectralNorm: its value at an element of the base field, from the minimal polynomial X minus k"
  spectralNorm_eq_of_equiv: "a property of the definition spectralNorm: conjugate elements have the same minimal polynomial"
  norm_le_spectralNorm: "the first half of the comparison with other norms, a step toward spectralNorm_unique"
  isPowMul_spectralNorm: "a property of the definition spectralNorm, proved through spectralNorm_eq_iSup_of_finiteDimensional_normal"
  isNonarchimedean_spectralNorm: "a property of the definition spectralNorm, proved through spectralNorm_eq_iSup_of_finiteDimensional_normal"
  spectralNorm_eq_iSup_of_finiteDimensional_normal: "a technical step toward isPowMul_spectralNorm: the formula of the spectral norm in a normal extension"
  spectralAlgNorm_mul: "a consequence of spectralNorm_unique and seminormFromConst_const_mul: the spectral norm is multiplicative"
  spectralNorm.completeSpace: "a special case of the completeness of finite dimensional spaces over a complete field, for the spectral norm"
  Module.Basis.norm: "an auxiliary norm, the maximum of the coordinates in a basis, used to start the construction of exists_nonarchimedean_pow_mul_seminorm_of_finiteDimensional"
  Module.Basis.norm_mul_le_const_mul_norm: "a technical step of exists_nonarchimedean_pow_mul_seminorm_of_finiteDimensional: the norm of a basis is bounded for products"
  IsUltrametricDist.algNormOfAlgEquiv: "an auxiliary norm, the composition with an automorphism, used to define IsUltrametricDist.invariantExtension"
  IsUltrametricDist.algNormOfAlgEquiv_extends: "the API of IsUltrametricDist.algNormOfAlgEquiv: it extends the norm of the base field"
  IsUltrametricDist.isPowMul_algNormOfAlgEquiv: "the API of IsUltrametricDist.algNormOfAlgEquiv: it is power multiplicative"
  IsUltrametricDist.isNonarchimedean_algNormOfAlgEquiv: "the API of IsUltrametricDist.algNormOfAlgEquiv: it is ultrametric"
  IsUltrametricDist.invariantExtension_extends: "the API of IsUltrametricDist.invariantExtension: it extends the norm of the base field"
  IsUltrametricDist.isPowMul_invariantExtension: "the API of IsUltrametricDist.invariantExtension: a supremum of power multiplicative norms is power multiplicative"
  IsUltrametricDist.isNonarchimedean_invariantExtension: "the API of IsUltrametricDist.invariantExtension: a supremum of ultrametric norms is ultrametric"
  IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one: "the converse half of isUltrametricDist_iff_forall_norm_natCast_le_one, a test for the ultrametric property"
  AbsoluteValue.Completion.algebraOfLiesOver: "a construction of an instance: the extension by continuity of the map of fields to the completions"
  AbsoluteValue.Completion.algebra_eq_of_liesOver: "the uniqueness of AbsoluteValue.Completion.algebraOfLiesOver, by the density of a field in its completion"
families: []
requires: [V06, V11, V13, V14, V16.C01, V16.C03, V16.C09]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The spectral norm and the uniqueness of the extension

### Overview

Let $K$ be a field with an ultrametric norm, such as $\mathbb{Q}_p$, and $L$ an algebraic extension. Section 4 lists the library on the spectral norm, the natural extension of the norm of $K$ to $L$. This section defines it, explains why the definition is the right one, and proves the theorem of uniqueness: when $K$ is complete, the spectral norm is the only power multiplicative algebra norm on $L$.

The definition comes from a computation with roots. If a norm on $L$ extends the norm of $K$ and the automorphisms of $L$ preserve it, then the norm of $y$ is the largest norm of a root of the minimal polynomial of $y$. That largest norm can be read off the coefficients of the polynomial, with no reference to $L$. The spectral norm is this formula. The proofs that it is a norm go through a chain of auxiliary norms: the norm of a basis, its improvement by Section 5, and the supremum over the automorphisms. The theorem of uniqueness needs only the equivalence of norms in finite dimension of Chapter 3 and a trick with powers.

### Definitions

In this section $K$ is a normed field and $L$ is an algebraic extension of $K$. An *algebra norm* on $L$ is a ring norm $f$ with $f(k y) = \|k\|\,f(y)$ for $k \in K$ and $y \in L$. It is power multiplicative and ultrametric in the sense of Section 5.

**Definition (spectral value, spectral norm).** For a polynomial $p = a_d X^d + \dots + a_1 X + a_0$ of degree $d$ over $K$, the *spectral value* is
$$\sigma(p) = \max_{0 \le i < d} \|a_i\|^{1/(d - i)},$$
with $\sigma(p) = 0$ when $d = 0$. The *spectral norm* of $y \in L$ is $|y|_{sp} = \sigma(m_y)$, where $m_y$ is the minimal polynomial of $y$ over $K$.

The minimal polynomial is monic, so the leading coefficient plays no role. The spectral norm of $y$ depends only on $m_y$, so it does not depend on the field $L$ that contains $y$: it is the same in $K(y)$ and in each larger extension.

::: mathlib
`spectralNorm` · `Mathlib.Analysis.Normed.Unbundled.SpectralNorm`

`spectralNorm K L y : ℝ` is `spectralValue (minpoly K y)`, and `spectralValue p` is the supremum of the terms $\|a_n\|^{1/(d - n)}$ for $n < d$. For an element that is not algebraic, `minpoly K y` is $0$ and the value is $0$. The bundled forms are `spectralAlgNorm K L`, an `AlgebraNorm K L`, and `spectralMulAlgNorm K L` for a complete field $K$.

<?decl spectralNorm?>
:::

Three auxiliary constructions appear in the proofs. Let $L$ be finite over $K$.

**Definition (norm of a basis).** For a basis $b_1, \dots, b_n$ of $L$ over $K$, the *norm of the basis* is $\|y\|_b = \max_i \|y_i\|$, where $y = \sum_i y_i b_i$.

This is a norm on the vector space $L$, but it does not see the product of $L$. It is `Module.Basis.norm`.

**Definition (invariant extension).** Let $f$ be a power multiplicative ultrametric algebra norm on $L$. For an automorphism $\tau$ of $L$ over $K$, put $f_\tau(y) = f(\tau y)$, and put $f^*(y) = \max_\tau f_\tau(y)$, the maximum over the finite group of automorphisms.

In Mathlib, `IsUltrametricDist.algNormOfAlgEquiv τ` is $f_\tau$ and `IsUltrametricDist.invariantExtension K L` is $f^*$, for a norm $f$ that the library chooses by `exists_nonarchimedean_pow_mul_seminorm_of_finiteDimensional`.

Let $v$ be an absolute value on $K$ and $w$ one on $L$. Then $w$ *lies over* $v$ when $w(k) = v(k)$ for $k \in K$. In this case the inclusion $K \to L$ preserves the absolute values, and it extends by continuity to a map of the completions $K_v \to L_w$. This makes $L_w$ an algebra over $K_v$, by `AbsoluteValue.Completion.algebraOfLiesOver`.

### Theorems and proofs

**Lemma (roots and the spectral value).** Let $p$ be a monic polynomial of degree $d \ge 1$ over $K$, and let $f$ be a power multiplicative ultrametric algebra norm with $f(1) = 1$ on an extension $L$ in which $p = \prod_{j=1}^{d} (X - r_j)$. Then $\sigma(p) = \max_j f(r_j)$.

*Proof.* Let $M = \max_j f(r_j)$. The coefficient $a_i$ is $\pm$ the elementary symmetric function of degree $d - i$ of the roots, a sum of products of $d - i$ roots. Each product has norm at most $M^{d-i}$, and $f$ is ultrametric, so $\|a_i\| = f(a_i) \le M^{d-i}$ and $\sigma(p) \le M$. For the other bound, let $r$ be a root with $f(r) = M > 0$. From $p(r) = 0$, $r^d = -\sum_{i<d} a_i r^i$. Then
$$M^d = f(r^d) \le \max_{i < d} \|a_i\|\, M^i,$$
by power multiplicativity and the ultrametric inequality. So $M^{d-i} \le \|a_i\|$ for some $i < d$, and $M \le \sigma(p)$. $\square$

In Lean this is `max_norm_root_eq_spectralValue`. The lemma is the reason for the definition: when a norm on a normal extension is invariant under the automorphisms, the norm of $y$ is the norm of each conjugate of $y$, and so it is $\sigma(m_y)$.

**Proposition (first properties).** Let $K$ be ultrametric.

1. $|k|_{sp} = \|k\|$ for $k \in K$.
2. $|\tau y|_{sp} = |y|_{sp}$ for each automorphism $\tau$ of $L$ over $K$.
3. If $f$ is a power multiplicative ultrametric algebra norm on $L$, then $f(y) \le |y|_{sp}$ for each $y$.

*Proof.* (1) The minimal polynomial of $k$ is $X - k$, with the single term $\|{-k}\|^{1/1}$. (2) $\tau y$ and $y$ have the same minimal polynomial. (3) Let $m_y = X^d + \sum_{i<d} a_i X^i$. As in the second half of the lemma, $f(y)^d = f(y^d) \le \max_{i<d} \|a_i\|\, f(y)^i$. If $f(y) > 0$, then $f(y) \le \|a_i\|^{1/(d-i)}$ for some $i$. $\square$

Part 3 states that the spectral norm is the largest of the norms of this kind. Part 1 holds for each normed field $K$.

**Proposition (the spectral norm is a norm).** Let $K$ be ultrametric and $L$ algebraic over $K$. Then the spectral norm is a power multiplicative ultrametric algebra norm on $L$. If $L$ is finite and normal over $K$, then $|y|_{sp} = \max_\tau f(\tau y)$ for each power multiplicative ultrametric algebra norm $f$ on $L$ that extends the norm of $K$.

*Proof idea.* It is enough to work in a finite normal extension $N$ of $K$ that contains $y$, since the spectral norm does not depend on the field. Step 1: there is a power multiplicative ultrametric algebra norm $f$ on $N$ that extends the norm of $K$. Take the norm of a basis with $b_1 = 1$. With the constants $c_{ijk}$ of the product, $b_i b_j = \sum_k c_{ijk} b_k$, the ultrametric inequality gives $\|y z\|_b \le C\, \|y\|_b \|z\|_b$ with $C = \max \|c_{ijk}\|$. The seminorm from a bound of Section 5 makes it submultiplicative, and the smoothing makes it power multiplicative. Step 2: the invariant extension $f^*$ is again such a norm. A maximum of finitely many ultrametric norms is ultrametric, and $f^*(y^n) = \max_\tau f(\tau y)^n = f^*(y)^n$. Step 3: $f^*$ is invariant, so the lemma on roots, applied to $m_y$ and its roots $\tau y$, gives $|y|_{sp} = \max_\tau f^*(\tau y) = f^*(y) = \max_\tau f(\tau y)$. So the spectral norm is $f^*$ on $N$, and it has all the properties of $f^*$. $\square$

**Theorem (uniqueness of the extension).** Let $K$ be a complete nontrivially normed field with an ultrametric norm, and $L$ an algebraic extension of $K$. Each power multiplicative algebra norm $f$ on $L$ is the spectral norm.

*Proof.* Fix $y \in L$, and let $E = K(y)$, a finite extension of $K$. The restrictions of $f$ and of the spectral norm to $E$ are norms on the finite dimensional vector space $E$ over $K$: the condition $f(k z) = \|k\|\,f(z)$ is the axiom of a norm of a vector space. The field $K$ is complete and nontrivially normed, so all norms on $E$ are equivalent, by Chapter 3, Section 1. So there are constants $C, C' > 0$ with
$$f(z) \le C\, |z|_{sp}, \qquad |z|_{sp} \le C' f(z) \quad \text{for all } z \in E.$$
Apply the first bound to $z = y^n$. Both norms are power multiplicative, by the hypothesis and by the proposition, so $f(y)^n \le C\, |y|_{sp}^n$, and
$$f(y) \le C^{1/n}\, |y|_{sp}.$$
Let $n \to \infty$. Then $C^{1/n} \to 1$, so $f(y) \le |y|_{sp}$. The same argument with $C'$ gives $|y|_{sp} \le f(y)$. $\square$

::: mathlib
`spectralNorm_unique` · `Mathlib.Analysis.Normed.Unbundled.SpectralNorm`

`spectralNorm_unique : IsPowMul f → f = spectralAlgNorm K L` for `f : AlgebraNorm K L`, with `[CompleteSpace K]`, `[IsUltrametricDist K]` and `[Algebra.IsAlgebraic K L]`. The argument with powers of the proof is `IsPowMul.unique`, which states that two power multiplicative algebra norms on $L$ are equal.

<?decl spectralNorm_unique?>
:::

The proof shows more: on a finite dimensional space, two equivalent power multiplicative norms are equal. Completeness is used only for the equivalence. Note that the theorem does not ask $f$ to be ultrametric: this follows, since $f$ is the spectral norm.

**Corollary (the spectral norm is multiplicative).** Under the hypotheses of the theorem, $|y z|_{sp} = |y|_{sp}\, |z|_{sp}$ for all $y, z \in L$.

*Proof.* Let $c \ne 0$ in $L$, so $|c|_{sp} \ne 0$. The seminorm from the constant $c$ of Section 5, built from the spectral norm, is a power multiplicative algebra norm. By the theorem it is the spectral norm. By Section 5, $c$ is multiplicative for it. So $|c z|_{sp} = |c|_{sp}\, |z|_{sp}$ for all $z$. $\square$

**Corollary (completeness).** Under the hypotheses of the theorem, a finite extension $L$ is complete for the spectral norm.

*Proof.* $L$ is a finite dimensional space over the complete field $K$, and each such space is complete for each norm, by Chapter 3, Section 1. $\square$

**Proposition (a test for the ultrametric property).** Let $R$ be a normed division ring with $\|n \cdot 1\| \le 1$ for each natural number $n$. Then the norm of $R$ is ultrametric.

*Proof.* The norm is multiplicative. By the binomial formula, $\|(x + y)^n\| \le \sum_{k=0}^{n} \|x\|^k \|y\|^{n-k} \le (n + 1) \max(\|x\|, \|y\|)^n$, since each binomial coefficient has norm at most $1$. Take the $n$-th root: $\|x + y\| \le (n + 1)^{1/n} \max(\|x\|, \|y\|)$, and let $n \to \infty$. $\square$

**Proposition (the completions of an extension).** Let $w$ lie over $v$. Then $L_w$ is an algebra over $K_v$ through the extension by continuity of $K \to L$. Each algebra structure of $L_w$ over $K_v$ that is continuous and agrees with the structure over $K$ is this one.

*Proof idea.* The map $K \to L$ preserves the absolute values, so it is uniformly continuous and extends to the completions. Two continuous maps $K_v \to L_w$ that agree on the dense subset $K$ are equal. $\square$

### Examples

**Example (an element of the base field).** For $k \in K$, $m_k = X - k$ and $|k|_{sp} = \|k\|$. So the spectral norm extends the norm of $K$.

**Example (a square root of $p$).** Over $\mathbb{Q}_p$, the polynomial $X^2 - p$ is irreducible, by the criterion of Eisenstein. Its coefficients are $a_1 = 0$ and $a_0 = -p$, so $|\sqrt{p}|_{sp} = \max(0, |p|_p^{1/2}) = p^{-1/2}$. This value is not in the set $p^{\mathbb{Z}}$ of the values of $\mathbb{Q}_p$: the extension $\mathbb{Q}_p(\sqrt{p})$ is ramified. As a check, $|\sqrt{p}|_{sp}^2 = |p|_p$, as multiplicativity asks.

**Example (a cube root of unity).** Over $\mathbb{Q}_2$, a primitive cube root of unity $\zeta$ has $m_\zeta = X^2 + X + 1$, which is irreducible since it has no root modulo $2$. The terms are $|1|_2^{1/1} = 1$ and $|1|_2^{1/2} = 1$, so $|\zeta|_{sp} = 1$. This agrees with $\zeta^3 = 1$ and multiplicativity: $|\zeta|_{sp}^3 = 1$.

**Example (a norm of a basis that is not submultiplicative).** Let $K = \mathbb{Q}_p$ and $L = K(\sqrt{p})$ with the basis $1, \sqrt{p}$. Then $\|\sqrt{p}\|_b = 1$ and $\|\sqrt{p} \cdot \sqrt{p}\|_b = \|p\|_b = |p|_p < 1$, so the product does not break the bound here. With the basis $1, \sqrt{p}/p$, the element $u = \sqrt{p}/p$ has $\|u\|_b = 1$, while $u^2 = 1/p$ has $\|u^2\|_b = p > 1 = \|u\|_b^2$. So the norm of a basis depends on the basis, and in general it is not submultiplicative. The spectral norm of $u$ is $p^{1/2}$ for each basis.

### The library around it

- `spectralNorm`: the definition of this section.
- `spectralNorm_extends`: part 1 of the first properties.
- `spectralNorm_eq_of_equiv`: part 2 of the first properties.
- `norm_le_spectralNorm`: part 3 of the first properties.
- `isPowMul_spectralNorm`: the spectral norm is power multiplicative.
- `isNonarchimedean_spectralNorm`: the spectral norm is ultrametric.
- `spectralNorm_eq_iSup_of_finiteDimensional_normal`: the formula $|y|_{sp} = \max_\tau f(\tau y)$ in a finite normal extension.
- `spectralNorm_unique`: the theorem of uniqueness.
- `spectralAlgNorm_mul`: the corollary on multiplicativity.
- `spectralNorm.completeSpace`: the corollary on completeness, as an instance for the topology of `spectralNorm.normedField`.
- `Module.Basis.norm`: the norm of a basis.
- `Module.Basis.norm_mul_le_const_mul_norm`: the bound $\|y z\|_b \le C\, \|y\|_b \|z\|_b$ of step 1, for a basis that contains $1$ and an ultrametric $K$.
- `IsUltrametricDist.algNormOfAlgEquiv`: the norm $f_\tau$.
- `IsUltrametricDist.algNormOfAlgEquiv_extends`, `IsUltrametricDist.isPowMul_algNormOfAlgEquiv` and `IsUltrametricDist.isNonarchimedean_algNormOfAlgEquiv`: $f_\tau$ extends the norm of $K$, and it is power multiplicative and ultrametric, since $\tau$ is an automorphism over $K$.
- `IsUltrametricDist.invariantExtension_extends`: $f^*$ extends the norm of $K$.
- `IsUltrametricDist.isPowMul_invariantExtension`: $f^*$ is power multiplicative, step 2.
- `IsUltrametricDist.isNonarchimedean_invariantExtension`: $f^*$ is ultrametric, step 2.
- `IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one`: the test for the ultrametric property. With its converse it gives `isUltrametricDist_iff_forall_norm_natCast_le_one` of Section 1.
- `AbsoluteValue.Completion.algebraOfLiesOver`: the algebra $L_w$ over $K_v$.
- `AbsoluteValue.Completion.algebra_eq_of_liesOver`: the uniqueness of this structure, among the continuous structures that agree with $K$.

### Exercises

1. (A) Compute the spectral norm of $\sqrt[3]{p}$ over $\mathbb{Q}_p$.
2. (A) Show that $|y^{-1}|_{sp} = |y|_{sp}^{-1}$ for $y \ne 0$, with the corollary on multiplicativity.
3. (A) Let $m_y = X^d + \dots + a_0$. Show that $|y|_{sp} \ge \|a_0\|^{1/d}$ from the definition.
4. (B) Show that the spectral value of $X^2 + p X + p^3$ over $\mathbb{Q}_p$ is $|p|_p$, and find the norms of the two roots with the lemma on roots.
5. (B) Prove that a maximum of finitely many power multiplicative functions is power multiplicative.
6. (B) In the theorem of uniqueness, explain why the constant $C$ may depend on $y$, and why this does not harm the proof.
7. (B) Show that $\mathbb{R}$ with the absolute value fails the test of the ultrametric property, and find $n$ with $|n| > 1$.
8. (C) Let $K$ be complete and $L$ finite over $K$. Use the theorem of uniqueness to show that each automorphism of $L$ over $K$ preserves each power multiplicative algebra norm on $L$.
9. (C) For a complete $K$, use the lemma on roots and multiplicativity to prove $|y|_{sp} = \|a_0\|^{1/d}$, where $a_0$ is the constant term of $m_y$.

### Notes and history

The spectral norm and the theorems of this section are Theorems 3.2.1/2 and 3.2.4/2 of the book of Bosch, Güntzer and Remmert on nonarchimedean analysis, which Mathlib follows. Over a complete field the extension of an absolute value to a finite extension is often given by the formula $|y| = |N_{L/K}(y)|^{1/[L:K]}$ with the field norm. The last exercise shows that this is the spectral norm.

### Reference

<?reference?>
