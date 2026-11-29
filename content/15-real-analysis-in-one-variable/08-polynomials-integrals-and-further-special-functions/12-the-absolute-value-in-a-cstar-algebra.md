---
title: The absolute value in a C*-algebra
kind: theory
modules:
  - Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
  - Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
explains:
  E3: [CFC.abs]
  E1: auto
families: []
requires: [V02, V13, V15.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The absolute value in a C*-algebra

### Overview

On the real line, the absolute value of $x$ is $|x| = \sqrt{x^2}$. On the complex plane, $|z| = \sqrt{\bar z z}$. The second formula has a form that makes sense in each C*-algebra: replace the conjugate $\bar z$ by the adjoint $a^*$ and the real square root by the square root of a nonnegative element. The result is the absolute value $|a| = \sqrt{a^* a}$. It is a nonnegative element for each $a$, also when $a$ is not self-adjoint.

This section gives the definition and proves the main properties in full. The absolute value is nonnegative, its square is $a^* a$, and it is the only nonnegative element with this square. It agrees with $a$ for $a \ge 0$ and with $-a$ for $a \le 0$. It has the same norm as $a$, so $|a| = 0$ only for $a = 0$. For a self-adjoint $a$, it is the real function $x \mapsto |x|$ applied to $a$ by the functional calculus. For a unitary $u$, $|u| = 1$.

The complex modulus has more rules: $|zw| = |z|\,|w|$ and $|\bar z| = |z|$. In a C*-algebra these two rules fail in general, because $a^* a$ and $a a^*$ can be different. The section shows this failure with $2 \times 2$ matrices. The rule $|a^*| = |a|$ holds when $a$ is normal, and the rule $|ab| = |a|\,|b|$ holds when $a$ commutes with $b$ and with $b^*$.

Section 5 of this chapter lists the names of the module of the absolute value together with the positive and negative parts. Section 6 treats the square root, and Section 8 proves the theorem of Löwner and Heinz on real powers. This section uses the square root as a tool. It does not use the theorem of Löwner and Heinz.

### Definitions

Let $A$ be a C*-algebra over $\mathbb{C}$, possibly without a unit. The model is the algebra $M_n(\mathbb{C})$ of $n \times n$ complex matrices, with the conjugate transpose $a^*$ as the star and the operator norm. An element $a$ is self-adjoint if $a^* = a$. It is normal if $a^* a = a a^*$. It is nonnegative, $0 \le a$, if it is self-adjoint and its spectrum is in $[0, \infty)$. For a matrix this is a positive semidefinite matrix. The order $a \le b$ means $0 \le b - a$.

Four facts of the theory of C*-algebras are the tools of this section. The continuous functional calculus of Volume 16 gives them, and the Mathlib box below gives their names.

1. For each $c$ in $A$, $0 \le c^* c$.
2. Each nonnegative $b$ has a square root $\sqrt{b}$. It is nonnegative and $\sqrt{b}\,\sqrt{b} = b$.
3. The square root is unique: if $0 \le c$ and $c c = b$, then $c = \sqrt{b}$.
4. The C*-identity: $\|c^* c\| = \|c\|^2$ for each $c$.

Fact 1 is the hard one. For matrices it is easy: $x^* c^* c x = \|c x\|^2 \ge 0$ for each vector $x$. In a general C*-algebra it is a theorem, and the functional calculus is the main tool of its proof. In the matrix model, fact 2 and fact 3 come from the diagonal form: a nonnegative $b$ is $u\,\mathrm{diag}(\lambda_1, \dots, \lambda_n)\,u^*$ with $u$ unitary and $\lambda_i \ge 0$, and $\sqrt{b} = u\,\mathrm{diag}(\sqrt{\lambda_1}, \dots, \sqrt{\lambda_n})\,u^*$.

**Definition (Absolute value).** For $a$ in $A$, the absolute value of $a$ is
$$|a| = \sqrt{a^* a}.$$

The definition needs no hypothesis on $a$, because $a^* a$ is nonnegative by fact 1. So the square root is the true square root, not a junk value. For $A = \mathbb{C}$ with the complex conjugate as the star, $a^* a = \bar a a = |a|^2$ is a nonnegative real number, and $\sqrt{a^* a}$ is the usual modulus of $a$. For $A = \mathbb{R}$ with the trivial star, $\sqrt{a^* a} = \sqrt{a^2}$ is the usual absolute value. For the algebra $C(X)$ of continuous complex functions on a compact space $X$, $|f|$ is the function $x \mapsto |f(x)|$.

The order of the product is important. The element $a a^*$ is also nonnegative, and $\sqrt{a a^*} = |a^*|$. The two elements $|a|$ and $|a^*|$ are different in general. For matrices, the choice $a^* a$ gives the polar decomposition $a = v\,|a|$ with a partial isometry $v$, and the absolute value is on the right of $v$.

::: mathlib
`CFC.abs` · `Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs`

`CFC.abs a` is `CFC.sqrt (star a * a)`. The square root `CFC.sqrt` is the non-unital functional calculus `cfcₙ NNReal.sqrt`, so the definition works also in an algebra without a unit. The hypotheses are those of a non-unital functional calculus over `ℝ` for self-adjoint elements, `NonUnitalContinuousFunctionalCalculus ℝ A IsSelfAdjoint`, with a `StarOrderedRing` order and `NonnegSpectrumClass ℝ A`. A C*-algebra with its order of nonnegative elements has these instances. Fact 1 is `star_mul_self_nonneg`, which holds in each `StarOrderedRing`, so the argument of `CFC.sqrt` is always nonnegative. Facts 2 and 3 are `CFC.sqrt_nonneg`, `CFC.sqrt_mul_sqrt_self` and `CFC.sqrt_unique`, and fact 4 is `CStarRing.norm_star_mul_self`. There is no notation for `CFC.abs`, so always write `CFC.abs a`, not `|a|`: the notation `|a|` is the lattice absolute value `a ⊔ -a`, which needs a lattice and is a different object.

<?decl CFC.abs?>
:::

### Theorems and proofs

The first theorem says that $|a|$ is determined by two properties: it is nonnegative, and its square is $a^* a$. All later proofs use this description and not the construction of the square root.

**Theorem (Characterization of the absolute value).** Let $a \in A$.

1. $0 \le |a|$.
2. $|a|\,|a| = a^* a$.
3. If $0 \le c$ and $c c = a^* a$, then $c = |a|$.

*Proof.* By fact 1, $b = a^* a$ is nonnegative. Fact 2 for $b$ gives $0 \le \sqrt{b}$ and $\sqrt{b}\,\sqrt{b} = b$. These are parts 1 and 2, since $|a| = \sqrt{b}$. Fact 3 for $b$ gives part 3. $\square$

::: mathlib
`CFC.abs_nonneg` · `Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs`

Part 1 is `CFC.abs_nonneg`, a direct use of `CFC.sqrt_nonneg`. Part 2 is `CFC.abs_mul_abs`, which applies `CFC.sqrt_mul_sqrt_self` to `star_mul_self_nonneg a`. The library has no separate name for part 3. Use `CFC.sqrt_unique` or `CFC.sqrt_eq_iff` after the unfold `rw [CFC.abs]`, as the proof of `Commute.cfcAbs_mul_eq` does. The forms with a power are `CFC.abs_sq` and `CFC.abs_nnrpow_two`.

<?decl CFC.abs_nonneg?>
:::

**Theorem (Signs).** Let $a \in A$.

1. $|{-a}| = |a|$ and $|0| = 0$.
2. If $0 \le a$, then $|a| = a$.
3. If $a \le 0$, then $|a| = -a$.
4. $\bigl|\,|a|\,\bigr| = |a|$.

*Proof.* Part 1: the star is additive, so $(-a)^* = -a^*$ and $(-a)^*(-a) = a^* a$. The two square roots are equal. For $a = 0$, part 2 below gives $|0| = 0$.

Part 2: a nonnegative element is self-adjoint, so $a^* a = a a$. The element $c = a$ satisfies $0 \le c$ and $c c = a^* a$. By part 3 of the characterization, $a = |a|$.

Part 3: $a \le 0$ means $0 \le -a$. By part 1 and part 2, $|a| = |{-a}| = -a$.

Part 4: $|a|$ is nonnegative by the characterization, so part 2 applies to it. $\square$

The proof of part 2 is the main use of uniqueness. The definition does not say that $\sqrt{a a} = a$ for $0 \le a$. Only the uniqueness of the nonnegative square root gives it. In $\mathbb{R}$, the same argument proves $\sqrt{x^2} = x$ for $x \ge 0$.

::: mathlib
`CFC.abs_of_nonneg` · `Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs`

`CFC.abs_of_nonneg a ha : CFC.abs a = a` with `ha : 0 ≤ a`. The proof rewrites with `ha.star_eq` and then uses `CFC.sqrt_mul_self`. The hypothesis has the default `by cfc_tac`, so in simple cases Lean finds it. The other parts are `CFC.abs_neg`, `CFC.abs_zero`, `CFC.abs_of_nonpos` and `CFC.cfcAbs_cfcAbs`.

<?decl CFC.abs_of_nonneg?>
:::

The absolute value keeps the norm. The proof is the C*-identity, twice.

**Theorem (Norm of the absolute value).** For each $a \in A$, $\|\,|a|\,\| = \|a\|$. So $|a| = 0$ if and only if $a = 0$.

*Proof.* Put $c = |a|$. It is nonnegative, so it is self-adjoint and $c^* c = c c = a^* a$. The C*-identity for $c$ and for $a$ gives
$$\|c\|^2 = \|c^* c\| = \|a^* a\| = \|a\|^2.$$
Both norms are nonnegative real numbers, so $\|c\| = \|a\|$.

If $|a| = 0$, then $\|a\| = \|\,|a|\,\| = 0$, so $a = 0$. If $a = 0$, then $|a| = |0| = 0$ by the theorem on signs. $\square$

::: mathlib
`CFC.norm_abs` · `Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs`

`CFC.norm_abs : ‖CFC.abs a‖ = ‖a‖` needs `CStarRing A`. The proof squares both sides with `sq_eq_sq₀`, then uses `CStarRing.norm_star_mul_self` and `CFC.abs_mul_abs`, as above. The second claim is `CFC.abs_eq_zero_iff`. Its library proof is different: it uses `CFC.sqrt_eq_zero_iff` and `star_mul_self_eq_zero`.

<?decl CFC.norm_abs?>
:::

For a self-adjoint element, the absolute value is the real function $x \mapsto |x|$ applied to $a$. Three properties of the continuous functional calculus for a self-adjoint $a$ and real continuous functions $f$, $g$ on the spectrum $\sigma(a)$ give the proof. The calculus is multiplicative, $(fg)(a) = f(a)\,g(a)$. The identity function gives $a$. The spectral mapping theorem says that $\sigma(f(a)) = f(\sigma(a))$, so $f(a)$ is nonnegative when $f \ge 0$ on $\sigma(a)$. In an algebra without a unit, the calculus accepts only functions with $f(0) = 0$, and $x \mapsto |x|$ is such a function.

**Theorem (Self-adjoint elements).** Let $a$ be self-adjoint and let $f(x) = |x|$ on $\mathbb{R}$. Then $|a| = f(a)$. So the spectrum of $|a|$ is $\{|\lambda| : \lambda \in \sigma(a)\}$.

*Proof.* Put $c = f(a)$. Since $f \ge 0$, $c$ is nonnegative. Since $f(x) f(x) = x \cdot x$ for each real $x$, multiplicativity gives $c c = a a$. As $a$ is self-adjoint, $a a = a^* a$. By part 3 of the characterization, $c = |a|$. The spectral mapping theorem for $f$ gives the spectrum. $\square$

So for a Hermitian matrix $a = u\,\mathrm{diag}(\lambda_1, \dots, \lambda_n)\,u^*$, the absolute value is $u\,\mathrm{diag}(|\lambda_1|, \dots, |\lambda_n|)\,u^*$. The norm theorem then says that the largest $|\lambda_i|$ is the norm of $a$, a known fact for Hermitian matrices.

::: mathlib
`CFC.abs_eq_cfc_norm` · `Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs`

`CFC.abs_eq_cfc_norm a ha : CFC.abs a = cfc (‖·‖) a` for self-adjoint `a` in a unital algebra. The form for the non-unital calculus is `CFC.abs_eq_cfcₙ_norm`. Its library proof is a composition: it writes $a^* a$ as `cfcₙ` of $x \mapsto x \cdot x$ and uses `Real.sqrt_sq_eq_abs`. The spectrum is `CFC.spectrum_abs`, which also holds for normal elements over `ℂ`.

<?decl CFC.abs_eq_cfc_norm?>
:::

The last theorem gives the rules that need a hypothesis.

**Theorem (Unitary and normal elements).** Let $a, b \in A$.

1. If $A$ has a unit and $u^* u = 1$, then $|u| = 1$.
2. If $a$ is normal, then $|a^*| = |a|$.
3. If $a$ commutes with $b$ and with $b^*$, then $|ab| = |a|\,|b|$.

*Proof.* Part 1: $u^* u = 1$, and $c = 1$ satisfies $0 \le c$ and $c c = 1$. By part 3 of the characterization, $|u| = 1$.

Part 2: $(a^*)^* = a$, so $|a^*| = \sqrt{a a^*}$. For normal $a$, $a a^* = a^* a$, and so $|a^*| = \sqrt{a^* a} = |a|$.

Part 3: an element that commutes with a nonnegative element $e$ commutes with $\sqrt{e}$, since $\sqrt{e}$ is a limit of polynomials in $e$ without constant term. Call this the remark. From the hypotheses, $b$ and $b^*$ commute with $a$, and with $a^*$ by the star of the hypotheses. So $b$ and $b^*$ commute with $a^* a$. By the remark, $|a|$ commutes with $b$ and $b^*$, so with $b^* b$, and by the remark again with $|b|$.

The product of two commuting nonnegative elements $x$, $y$ is nonnegative. By the remark, $\sqrt{x}$ commutes with $y$, so $x y = \sqrt{x}\,y\,\sqrt{x} = (\sqrt{y}\sqrt{x})^*(\sqrt{y}\sqrt{x})$, and this is nonnegative by fact 1. So $c = |a|\,|b|$ is nonnegative. Since $|a|$ and $|b|$ commute, and $b^*$ commutes with $a^* a$,
$$c c = |a|\,|a|\,|b|\,|b| = a^* a\, b^* b = b^* a^* a\, b = (ab)^*(ab).$$
By part 3 of the characterization for $ab$, $c = |ab|$. $\square$

::: mathlib
`Commute.cfcAbs_mul_eq` · `Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs`

`Commute.cfcAbs_mul_eq h₁ h₂ : CFC.abs (a * b) = CFC.abs a * CFC.abs b` with `h₁ : Commute a b` and `h₂ : Commute a (star b)`. The library proof follows the proof above: `Commute.cfcAbs_cfcAbs` gives the commutation of the two absolute values, `Commute.mul_nonneg` the sign of the product, and `CFC.sqrt_eq_iff` the uniqueness. Part 1 is `CFC.abs_coe_unitary` for an element of the submonoid `unitary A`, and `CFC.abs_of_mem_unitary` for the form with membership. Part 2 is `CFC.abs_star`, with the hypothesis `IsStarNormal a`. For normal `a`, `CFC.abs_mul_self` gives $|a a| = a^* a$.

<?decl Commute.cfcAbs_mul_eq?>
:::

### Examples

All examples are in $M_2(\mathbb{C})$. Write $e_{ij}$ for the matrix with $1$ at the place $(i, j)$ and $0$ at the other places. Then $e_{ij}^* = e_{ji}$ and $e_{ij} e_{kl} = e_{il}$ if $j = k$, and $0$ if not.

**Example (A Hermitian matrix).** Let $a = \mathrm{diag}(3, -2)$. Then $a^* a = \mathrm{diag}(9, 4)$, and $c = \mathrm{diag}(3, 2)$ is nonnegative with $c c = a^* a$. So $|a| = \mathrm{diag}(3, 2)$. This agrees with the theorem on self-adjoint elements: $|a|$ applies $x \mapsto |x|$ to the eigenvalues $3$ and $-2$. Also $\|a\| = 3 = \|\,|a|\,\|$.

**Example (A nilpotent matrix).** Let $a = e_{12}$, so $a a = 0$. Then $a^* a = e_{21} e_{12} = e_{22}$. The matrix $e_{22}$ is a projection: it is nonnegative and $e_{22} e_{22} = e_{22}$. By the characterization, $|a| = e_{22}$. In the same way, $a a^* = e_{12} e_{21} = e_{11}$, so $|a^*| = e_{11}$. Thus $|a^*| \ne |a|$. The matrix $e_{12}$ is not normal, and the hypothesis of part 2 of the last theorem is necessary. The norms agree: $\|a\| = 1 = \|e_{22}\|$.

**Example (The product rule fails).** Let $a = e_{12}$ and $b = e_{21}$. Then $ab = e_{11}$, a projection, so $|ab| = e_{11}$. By the previous example, $|a| = e_{22}$, and in the same way $|b| = \sqrt{e_{12} e_{21}} = e_{11}$. So $|a|\,|b| = e_{22} e_{11} = 0 \ne |ab|$. Here $a$ does not commute with $b$: $ab = e_{11}$ and $ba = e_{22}$.

**Example (A matrix of rank one).** Let $a = \begin{pmatrix} 1 & 1 \\ 0 & 0 \end{pmatrix}$. Then $a^* a = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix} = J$. The matrix $J$ has the eigenvalues $2$ and $0$, and $J J = 2J$. Put $c = J/\sqrt{2}$. It is nonnegative, with eigenvalues $\sqrt{2}$ and $0$, and $c c = J J / 2 = J$. So $|a| = J/\sqrt{2}$, and $\|a\| = \|\,|a|\,\| = \sqrt{2}$. With $v = \frac{1}{\sqrt{2}} \begin{pmatrix} 1 & 1 \\ 0 & 0 \end{pmatrix}$, a direct product gives $v\,|a| = a$. This is the polar decomposition of $a$. The matrix $v$ is a partial isometry: $v v^* = e_{11}$ is a projection.

**Example (A rotation).** Let $u = \begin{pmatrix} \cos\theta & -\sin\theta \\ \sin\theta & \cos\theta \end{pmatrix}$. Then $u^* u = 1$, so $|u| = 1$ by part 1 of the last theorem. The matrix $u$ is normal, so also $|u^*| = 1$. For $\theta \ne 0, \pi$, the matrix $u$ is not self-adjoint, so the theorem on self-adjoint elements does not apply. The spectrum of $u$ is $\{e^{i\theta}, e^{-i\theta}\}$, and its image under the modulus is $\{1\}$, the spectrum of $|u|$.

### The library around it

The module `Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs` defines `CFC.abs` and proves the theorems of this section. It works in a general setting: a ring with a star, an order and a continuous functional calculus over `ℝ` for self-adjoint elements. The norm theorems `CFC.norm_abs` and `CFC.abs_eq_zero_iff` add `CStarRing A`, and `CFC.continuous_abs` adds an isometric functional calculus and completeness. Section 5 of this chapter lists the rest of the module: the scalar rules `CFC.abs_smul` and `CFC.abs_algebraMap`, the casts `CFC.abs_natCast` and `CFC.abs_intCast`, the link with the positive and negative parts `CFC.posPart_add_negPart`, `CFC.abs_add_self` and `CFC.abs_sub_self`, and the powers `CFC.abs_nnrpow`. Section 6 lists the square root `CFC.sqrt` and its laws.

Common errors of a learner:

- Writing `|a|` for `CFC.abs a`. The notation `|a|` is the lattice absolute value, and a C*-algebra is not a lattice in general.
- Using `CFC.abs_star` without a proof of `IsStarNormal a`. The default `cfc_tac` finds the instance only when it is already known, and the nilpotent example shows that the rule is false in general.
- Expecting $|ab| = |a|\,|b|$ in general. `Commute.cfcAbs_mul_eq` needs both `Commute a b` and `Commute a (star b)`.
- Reading `CFC.abs a` as `CFC.sqrt (a * star a)`. The product is `star a * a`, and the other order gives `CFC.abs (star a)`.
- Applying `CFC.abs_eq_cfc_norm` to an element that is not self-adjoint. For a normal element over `ℂ`, use `CFC.spectrum_abs` or `cfc_comp_norm`.

### Exercises

1. (A) Compute $|a|$ for $a = \mathrm{diag}(-1, 0, 5)$ in $M_3(\mathbb{C})$, from the definition and from the theorem on self-adjoint elements.
2. (A) Show that $|\lambda a| = |\lambda|\,|a|$ for $\lambda \in \mathbb{C}$ and $a \in A$, with the characterization. Compare with `CFC.abs_smul`.
3. (A) Let $p$ be a projection: $p^* = p$ and $p p = p$. Show that $|p| = p$ and that $|1 - p| = 1 - p$ in a unital $A$.
4. (B) Compute $|a|$ and $|a^*|$ for $a = \begin{pmatrix} 0 & 2 \\ 0 & 0 \end{pmatrix}$. Show that $|a|$ and $|a^*|$ have the same spectrum.
5. (B) Let $a$ be normal. Show that $|a|$ commutes with $a$. Use the remark in the proof of the last theorem.
6. (B) Let $A$ be unital and let $v$ satisfy $v^* v = p$, a projection. Show that $|v| = p$. Then show that $\|v\| \le 1$.
7. (B) Show that $|a|\,|a| = |a^*|\,|a^*|$ if and only if $a$ is normal.
8. (C) Let $a = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$. Compute $a^* a$, its eigenvalues and $|a|$. Check that $\|\,|a|\,\| = \|a\|$.
9. (C) In $M_n(\mathbb{C})$, show that the eigenvalues of $|a|$ are the singular values of $a$, that is, the square roots of the eigenvalues of $a^* a$. Deduce that $|a|$ and $|a^*|$ have the same eigenvalues with the same multiplicities.

### Notes and history

The absolute value $|a| = (a^* a)^{1/2}$ is the first step of the polar decomposition $a = v\,|a|$, which holds for matrices and for bounded operators on a Hilbert space, with a partial isometry $v$. In a general C*-algebra the partial isometry need not be in the algebra, but the absolute value always is. The eigenvalues of $|a|$ for a matrix are the singular values of $a$, so the absolute value is the operator form of the singular value decomposition.

The library defines the absolute value with the square root of the functional calculus. So each property of the absolute value comes from the uniqueness of the nonnegative square root, as in the proofs of this section. The real absolute value is the special case $A = \mathbb{R}$, and the complex modulus is the case $A = \mathbb{C}$.

### Reference

<?reference?>
