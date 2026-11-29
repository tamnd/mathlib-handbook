---
title: Gradients and conformal maps
kind: theory
modules:
  - Mathlib.Analysis.Calculus.Gradient.Basic
  - Mathlib.Analysis.Calculus.Conformal.NormedSpace
  - Mathlib.Analysis.Calculus.Conformal.InnerProduct
explains:
  E3: [ConformalAt, conformalAt_iff]
  E2: [HasGradientAtFilter, HasGradientWithinAt, HasGradientAt, HasGradientAt.gradient, Filter.EventuallyEq.gradient, Conformal, conformalAt_iff_isConformalMap_fderiv]
  E1: auto
lower:
  HasGradientAtFilter: "the relation form of gradient along a filter, defined as HasFDerivAtFilter for the linear form of the vector"
  HasGradientWithinAt: "the case of the filter of a set of HasGradientAtFilter, the gradient form of HasFDerivWithinAt"
  HasGradientAt: "the case of the neighbourhood filter of HasGradientAtFilter, equivalent to HasFDerivAt by hasGradientAt_iff_hasFDerivAt"
  HasGradientAt.gradient: "the bridge from the relation HasGradientAt to the function gradient, as HasFDerivAt.fderiv for fderiv"
  Filter.EventuallyEq.gradient: "the locality of gradient, from Filter.EventuallyEq.fderiv_eq at each point of a neighbourhood"
  Conformal: "ConformalAt at every point, a global form with the same closure rules"
  conformalAt_iff_isConformalMap_fderiv: "the reformulation of ConformalAt with fderiv in place of a chosen derivative, by the uniqueness HasFDerivAt.unique"
families: []
requires: [V07, V13, V15.C03, V16.C02, V16.C06, V16.C07]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Gradients and conformal maps

### Overview

Section 2 defined the gradient $\nabla f(x)$ of a function $f$ on a Hilbert space: the vector with $Df(x)h = \langle \nabla f(x), h\rangle$. This section adds the relations of Mathlib that state "$f$ has the gradient $g$ at $x$" without the function `gradient`, in the same way as `HasFDerivAt` stands beside `fderiv`. Then it uses the inner product for a second purpose: to measure angles. A map is conformal at a point when its derivative preserves angles. The main theorem gives a test: the derivative $f'$ is conformal exactly when $\langle f'u, f'v\rangle = c\langle u, v\rangle$ for a constant $c > 0$.

The section uses the derivative and its uniqueness from Section 1, the gradient from Section 2, the conformal linear maps of Volume 16, Chapter 2, Section 5, the inner product spaces of Volume 16, Chapter 6, and the theorem of Riesz of Volume 16, Chapter 7.

Throughout, $\mathbb{K}$ is $\mathbb{R}$ or $\mathbb{C}$. The inner product is conjugate linear in the first argument, as in Volume 16 and in Mathlib.

### Definitions

**Definition (Gradient along a filter, within a set and at a point).** Let $H$ be a Hilbert space over $\mathbb{K}$, let $f : H \to \mathbb{K}$, and let $g, x \in H$. Let $L$ be a filter on $H$. Then $f$ *has the gradient $g$ at $x$ along $L$* if
$$f(x') - f(x) - \langle g, x' - x\rangle = o(\|x' - x\|) \quad \text{as } x' \to x \text{ along } L.$$
For a set $s$, $f$ *has the gradient $g$ at $x$ within $s$* when $L$ is the filter of the neighbourhoods of $x$ in $s$. The map $f$ *has the gradient $g$ at $x$* when $L$ is the filter of the neighbourhoods of $x$.

The three relations are the derivative relations of Sections 1 and 2 for the linear form $h \mapsto \langle g, h\rangle$. So $f$ has the gradient $g$ at $x$ if and only if $f$ has the derivative $\langle g, \cdot\rangle$ at $x$. The theorem of Riesz makes each continuous linear form equal to $\langle g, \cdot\rangle$ for exactly one $g$, so the relations lose no derivative.

::: mathlib
`HasGradientAt` · `Mathlib.Analysis.Calculus.Gradient.Basic`

`HasGradientAt f f' x` is `HasGradientAtFilter f f' x (𝓝 x)`, and `HasGradientWithinAt f f' s x` is `HasGradientAtFilter f f' x (𝓝[s] x)`. In turn `HasGradientAtFilter f f' x L` is `HasFDerivAtFilter f (toDual 𝕜 F f') (L ×ˢ pure x)`, where `toDual` is `InnerProductSpace.toDual`, the Riesz isometry. All three need `[CompleteSpace F]` and `RCLike 𝕜`.

<?decl HasGradientAt?>
<?decl HasGradientWithinAt?>
<?decl HasGradientAtFilter?>
:::

**Definition (Conformal at a point).** Let $E$ and $F$ be real normed spaces, $f : E \to F$ and $x \in E$. The map $f$ is *conformal at $x$* if $f$ has a derivative $f'$ at $x$ and $f'$ is a conformal linear map: $f' = c\,\ell$ for a real number $c \ne 0$ and a linear isometry $\ell : E \to F$.

The motivation is geometry. A linear isometry preserves lengths and angles. A multiple $c\,\ell$ scales all lengths by $|c|$ and still preserves angles. So near $x$ a conformal map turns small figures into nearly similar figures. The definition does not ask $f'$ to be invertible or to keep the orientation: a reflection is conformal.

The first properties follow from the definition. The rule for a composition also needs the chain rule, which Chapter 2 proves.

- A map that is conformal at $x$ is differentiable at $x$.
- The identity is conformal at every point, and so is $x \mapsto c x$ for $c \ne 0$.
- If $f$ is conformal at $x$ and $c \ne 0$, then $c f$ is conformal at $x$, with the derivative $c f'$.
- If $f$ is conformal at $x$ and $g$ is conformal at $f(x)$, then $g \circ f$ is conformal at $x$. The chain rule gives the derivative $g' f' = (c_g c_f)(\ell_g \ell_f)$, and a composition of linear isometries is a linear isometry.
- If $g = f$ on an open set that contains $x$, then $g$ is conformal at $x$ if $f$ is, because the two maps have the same derivative at $x$.

::: mathlib
`ConformalAt` · `Mathlib.Analysis.Calculus.Conformal.NormedSpace`

`ConformalAt f x` is `∃ f' : X →L[ℝ] Y, HasFDerivAt f f' x ∧ IsConformalMap f'`. The properties above are `ConformalAt.differentiableAt`, `conformalAt_id`, `conformalAt_const_smul`, `ConformalAt.const_smul`, `ConformalAt.comp` and `ConformalAt.congr`.

<?decl ConformalAt?>
:::

**Definition (Conformal map).** A map $f : E \to F$ is *conformal* if it is conformal at every point of $E$.

A conformal map is differentiable. The composition of two conformal maps is conformal, by the rule for composition at each point. In Mathlib the predicate is `Conformal f`, with `Conformal.conformalAt`, `Conformal.differentiable`, `conformal_id` and `Conformal.comp`.

### Theorems and proofs

#### The function and the relation

**Proposition (From the relation to the function).** If $f$ has the gradient $g$ at $x$, then $\nabla f(x) = g$.

*Proof.* By the definition, $f$ has the derivative $\langle g, \cdot\rangle$ at $x$. The derivative is unique (Section 1), so $Df(x) = \langle g, \cdot\rangle$. By the uniqueness of the gradient vector (Section 2), $\nabla f(x) = g$. $\square$

**Proposition (The gradient is local).** If $f_1 = f$ on a neighbourhood of $x$, then $\nabla f_1 = \nabla f$ on a neighbourhood of $x$.

*Proof.* Let $U$ be an open set with $x \in U$ and $f_1 = f$ on $U$. For $y \in U$, the two maps agree on the neighbourhood $U$ of $y$. So $f_1$ is differentiable at $y$ exactly when $f$ is, with the same derivative (Section 1). In both cases $\nabla f_1(y) = \nabla f(y)$, also when the value is the junk value $0$. $\square$

::: mathlib
`HasGradientAt.gradient` · `Mathlib.Analysis.Calculus.Gradient.Basic`

The first proposition, `HasGradientAt f f' x → ∇ f x = f'`, where `∇` is the notation for `gradient`. The second is `Filter.EventuallyEq.gradient : f₁ =ᶠ[𝓝 x] f → ∇ f₁ =ᶠ[𝓝 x] ∇ f`, and its value at the point is `Filter.EventuallyEq.gradient_eq`.

<?decl HasGradientAt.gradient?>
<?decl Filter.EventuallyEq.gradient?>
:::

#### Conformality and the inner product

In an inner product space the definition of a conformal map has a test without the isometry $\ell$.

**Theorem (Inner product test for conformality).** Let $E$ and $F$ be real inner product spaces, and let $f : E \to F$ have the derivative $f'$ at $x$. Then $f$ is conformal at $x$ if and only if there is $c > 0$ with
$$\langle f'u, f'v\rangle = c\,\langle u, v\rangle \quad \text{for all } u, v \in E.$$

::: mathlib
`conformalAt_iff` · `Mathlib.Analysis.Calculus.Conformal.InnerProduct`

`HasFDerivAt f f' x → (ConformalAt f x ↔ ∃ c, 0 < c ∧ ∀ u v, inner ℝ (f' u) (f' v) = c * inner ℝ u v)`. The form `conformalAt_iff'` uses `fderiv ℝ f x` in place of a given `f'`, and `conformalFactorAt` is the number $c$, positive by `conformalFactorAt_pos`. The linear form of the test is `isConformalMap_iff`.

<?decl conformalAt_iff?>
:::

*Proof.* First assume that $f$ is conformal at $x$. Then $f$ has a derivative $f'' = a\,\ell$ at $x$, with $a \ne 0$ and $\ell$ a linear isometry. The derivative is unique (Section 1), so $f'' = f'$. A linear isometry preserves the inner product: by the polarization identity of Volume 16, Chapter 6,
$$\langle \ell u, \ell v\rangle = \tfrac14\big(\|\ell u + \ell v\|^2 - \|\ell u - \ell v\|^2\big) = \tfrac14\big(\|u + v\|^2 - \|u - v\|^2\big) = \langle u, v\rangle.$$
So $\langle f'u, f'v\rangle = a^2\langle \ell u, \ell v\rangle = a^2\langle u, v\rangle$, and $c = a^2 > 0$.

Conversely, let $c > 0$ satisfy the identity. Put $a = \sqrt{c}$ and $\ell = a^{-1} f'$. The map $\ell$ is linear and continuous. For $u \in E$,
$$\|\ell u\|^2 = c^{-1}\langle f'u, f'u\rangle = c^{-1} c\,\langle u, u\rangle = \|u\|^2,$$
so $\ell$ is a linear isometry. Then $f' = a\,\ell$ with $a \ne 0$, so $f'$ is a conformal linear map, and $f$ is conformal at $x$ with the derivative $f'$. $\square$

The proof shows that $c$ is the square of the scale factor $|a|$. A conformal derivative preserves angles: for $u, v \ne 0$,
$$\frac{\langle f'u, f'v\rangle}{\|f'u\|\,\|f'v\|} = \frac{c\,\langle u, v\rangle}{\sqrt{c}\,\|u\| \sqrt{c}\,\|v\|} = \frac{\langle u, v\rangle}{\|u\|\,\|v\|},$$
so the cosine of the angle does not change. This is `InnerProductGeometry.ConformalAt.preserves_angle`.

The test asks for a known derivative. Without one, the derivative of `fderiv` can be used, and the next proposition shows that this loses nothing.

**Proposition (Conformality and the derivative function).** Let $E$ and $F$ be real normed spaces. A map $f : E \to F$ is conformal at $x$ if and only if $Df(x)$, in the sense of `fderiv`, is a conformal linear map.

*Proof.* If $f$ is conformal at $x$, it has a derivative $f'$ that is conformal, and $Df(x) = f'$ by uniqueness. Conversely, let $Df(x)$ be conformal. If $E = 0$, every map on $E$ is differentiable at $x$. If $E \ne 0$, a conformal linear map $c\,\ell$ is injective, since $\|c\,\ell u\| = |c|\,\|u\|$, so it is not $0$. The junk value of `fderiv` is $0$, so $f$ is differentiable at $x$. In both cases $f$ has the derivative $Df(x)$, which is conformal. $\square$

::: mathlib
`conformalAt_iff_isConformalMap_fderiv` · `Mathlib.Analysis.Calculus.Conformal.NormedSpace`

The proposition, `ConformalAt f x ↔ IsConformalMap (fderiv ℝ f x)`.

<?decl conformalAt_iff_isConformalMap_fderiv?>
:::

### Examples

**Example (A gradient from the definition).** Let $H$ be a real Hilbert space and $f(x) = \|x\|^2$. Then
$$f(x + h) - f(x) - \langle 2x, h\rangle = \|h\|^2 = o(\|h\|).$$
So $f$ has the gradient $2x$ at $x$, and the first proposition gives $\nabla f(x) = 2x$. Let $f_1$ be equal to $f$ on the ball $B(0, 1)$ and to $0$ outside it. By the locality of the gradient, $\nabla f_1(x) = 2x$ for $\|x\| < 1$.

**Example (A gradient within a set).** Let $f(x) = |x|$ on $\mathbb{R}$ and $s = [0, \infty)$. For $x' \in s$, $f(x') - f(0) - 1 \cdot x' = 0$. So $f$ has the gradient $1$ at $0$ within $s$. It has no gradient at $0$, because it has no derivative at $0$.

**Example (Holomorphic maps of the plane).** Identify $\mathbb{C}$ with $\mathbb{R}^2$, with the real inner product $\langle z, w\rangle = \operatorname{Re}(\bar z w)$. Let $f(z) = z^2$. The real derivative at $z$ is $h \mapsto 2zh$. For $u, v \in \mathbb{C}$,
$$\langle 2zu, 2zv\rangle = \operatorname{Re}\big(\overline{2z}\,\bar u\, 2z\, v\big) = |2z|^2 \operatorname{Re}(\bar u v) = 4|z|^2\langle u, v\rangle.$$
For $z \ne 0$ the theorem with $c = 4|z|^2$ shows that $f$ is conformal at $z$. At $z = 0$ the derivative is $0$, so $f$ is not conformal at $0$, and $f$ is not a conformal map. The same computation works for each $f$ with a complex derivative $f'(z) \ne 0$.

**Example (Complex conjugation and inversion).** The map $z \mapsto \bar z$ is a real linear isometry of $\mathbb{C}$, so it is its own derivative and it is conformal. It reverses the orientation, so a conformal map need not be holomorphic. On a real inner product space $E$, let $f(x) = x/\|x\|^2$ for $x \ne 0$. Its derivative is
$$Df(x)h = \frac{1}{\|x\|^2}\Big(h - \frac{2\langle x, h\rangle}{\|x\|^2}\,x\Big).$$
The map in the brackets is the reflection in the hyperplane orthogonal to $x$, a linear isometry. So $f$ is conformal at each $x \ne 0$, with $c = \|x\|^{-4}$ in the theorem.

**Counterexample (A stretch is not conformal).** Let $f(x, y) = (2x, y)$ on $\mathbb{R}^2$. Then $f' = f$, $\langle f'e_1, f'e_1\rangle = 4$ and $\langle f'e_2, f'e_2\rangle = 1$. No $c$ satisfies the identity for both $e_1$ and $e_2$, so $f$ is conformal at no point. The angle between $(1, 1)$ and $(1, -1)$ is a right angle, but $\langle (2, 1), (2, -1)\rangle = 3 \ne 0$.

### The library around it

The file `Mathlib.Analysis.Calculus.Gradient.Basic` repeats for gradients the theory of the derivative of Sections 1 and 2. The main bridges are `hasGradientAt_iff_hasFDerivAt` and `HasGradientAt.hasFDerivAt`. The little-o form is `hasGradientAt_iff_isLittleO`, and `hasGradientWithinAt_univ` identifies the gradient within the whole space with the gradient. `HasGradientAt.unique` and `HasGradientAt.continuousAt` are the uniqueness and the continuity, and `gradientWithin` is the function form within a set. In one variable `gradient_eq_deriv` states that the gradient is the conjugate of `deriv`, because the inner product on $\mathbb{K}$ is $\langle a, b\rangle = \bar a b$.

The file `Mathlib.Analysis.Calculus.Conformal.InnerProduct` holds the theorem of this section and the angles. For maps of $\mathbb{C}$, `isConformalMap_iff_is_complex_or_conj_linear` states that a real linear map is conformal exactly when it is a nonzero complex linear or conjugate linear map.

Common errors of a learner:

- Expecting `ConformalAt` to ask for the orientation. Complex conjugation is conformal in Mathlib.
- Using `conformalAt_iff` in a normed space that is not an inner product space. The test needs `InnerProductSpace ℝ E` and `InnerProductSpace ℝ F`.
- Forgetting `[CompleteSpace F]` for `HasGradientAt`. The gradient uses the theorem of Riesz.

### Exercises

1. (A) Let $H$ be a real Hilbert space and $a \in H$. Show from the definition that $x \mapsto \langle a, x\rangle$ has the gradient $a$ at every point.
2. (A) Show that a map with a gradient at $x$ within a set $s$ also has this gradient within each subset of $s$.
3. (B) Let $A$ be a real $2 \times 2$ matrix. Show with the theorem that $x \mapsto Ax$ is conformal if and only if $A = \begin{pmatrix} a & -b \\ b & a \end{pmatrix}$ or $A = \begin{pmatrix} a & b \\ b & -a \end{pmatrix}$ with $(a, b) \ne (0, 0)$.
4. (B) Prove that the inversion $x \mapsto x/\|x\|^2$ maps the sphere $\{\|x\| = r\}$ to the sphere $\{\|x\| = 1/r\}$, and check the formula for its derivative.
5. (B) Let $f : E \to F$ be conformal at $x$ with $\langle f'u, f'v\rangle = c\langle u, v\rangle$. Show that $\|f'u\| = \sqrt{c}\,\|u\|$ and that $f'$ is injective.
6. (C) Let $f : \mathbb{R}^n \to \mathbb{R}^n$ be conformal, of class $C^1$, with $\langle f'u, f'v\rangle = c(x)\langle u, v\rangle$ at each $x$. Show that $c$ is a continuous function of $x$, and that $c$ is constant if $f$ is an affine map.

### Notes and history

Conformal maps of the plane are the classical subject of the theory of functions of one complex variable, where a holomorphic map with a nonzero derivative is conformal. The theorem of Liouville states that in dimension at least $3$ each conformal map of class $C^3$ on a connected open set is a composition of similarities and inversions. Mathlib does not have this theorem.

### Reference

<?reference?>
