---
title: Isometries and conformal maps of inner product spaces
kind: theory
modules:
  - Mathlib.Analysis.InnerProductSpace.LinearMap
  - Mathlib.Analysis.InnerProductSpace.ConformalLinearMap
explains:
  E2: [LinearIsometry.inner_map_map, LinearMap.isometryOfInner, inner_map_polarization, isConformalMap_iff]
  E1: auto
lower:
  LinearIsometry.inner_map_map: "a direct consequence of the polarization identity inner_eq_sum_norm_sq_div_four of Section 1"
  LinearMap.isometryOfInner: "a constructor of the structure LinearIsometry of Chapter 2, from the formula of the norm by the inner product"
  inner_map_polarization: "a variant of the polarization identity inner_eq_sum_norm_sq_div_four for the form of an operator, proved by expansion"
  isConformalMap_iff: "a criterion for the predicate IsConformalMap of Chapter 2, a consequence of LinearIsometry.inner_map_map and LinearMap.isometryOfInner"
families: []
requires: [V07, V16.C01, V16.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Isometries and conformal maps of inner product spaces

### Overview

A linear isometry keeps the norm of each vector. In an inner product space the norm comes from the inner product, and the polarization identity of Section 1 gives the inner product back from the norm. So the two conditions "the map keeps norms" and "the map keeps inner products" are the same for a linear map. This section proves this equivalence in both directions. Then it applies the equivalence to conformal maps: a real linear map is a nonzero multiple of an isometry if and only if it multiplies all inner products by one positive number.

The section also proves a polarization identity for an operator $T$ on a complex inner product space. It writes $\langle Ty, x \rangle$ with the values of the quadratic form $z \mapsto \langle Tz, z \rangle$. A consequence is that this quadratic form determines $T$. Over $\mathbb{R}$ this is false, and a rotation of the plane shows it.

In this section $\mathbb{K}$ is $\mathbb{R}$ or $\mathbb{C}$, and $E$ and $E'$ are inner product spaces over $\mathbb{K}$. The inner product is conjugate linear in the first argument, as in Section 1.

### Definitions

A *linear isometry* $f : E \to E'$ is a linear map with $\|f x\| = \|x\|$ for each $x \in E$. Chapter 2, Section 2 defines it for normed spaces and proves its first properties: it is injective and continuous, with operator norm $1$ when $E \ne 0$.

**Definition (isometry from the inner product).** Let $f : E \to E'$ be a linear map with $\langle f x, f y \rangle = \langle x, y \rangle$ for all $x, y \in E$. Then $f$ is a linear isometry, because
$$\|f x\|^2 = \langle f x, f x \rangle = \langle x, x \rangle = \|x\|^2.$$
The definition packages $f$ with this proof as a linear isometry. It is the usual way to show that a concrete map is an isometry: compute inner products, which are often easier than norms.

::: mathlib
`LinearMap.isometryOfInner` · `Mathlib.Analysis.InnerProductSpace.LinearMap`

`f.isometryOfInner h : E →ₗᵢ[𝕜] E'` for `f : E →ₗ[𝕜] E'` and `h : ∀ x y, ⟪f x, f y⟫_𝕜 = ⟪x, y⟫_𝕜`. The underlying function is `f`, by `LinearMap.coe_isometryOfInner`. The spaces only need `[SeminormedAddCommGroup E]`.

<?decl LinearMap.isometryOfInner?>
:::

A *conformal* linear map is a map $c\,\ell$ with a scalar $c \ne 0$ and a linear isometry $\ell$. Chapter 2, Section 5 gives the predicate `IsConformalMap` for it. A conformal map multiplies all lengths by $|c|$, so it keeps the angles between vectors.

### Theorems and proofs

**Proposition (isometries keep inner products).** Let $f : E \to E'$ be a linear isometry. Then $\langle f x, f y \rangle = \langle x, y \rangle$ for all $x, y \in E$.

*Proof.* The polarization identity of Section 1 writes $\langle x, y \rangle$ as a fixed combination of the four numbers $\|x + y\|^2$, $\|x - y\|^2$, $\|x + iy\|^2$ and $\|x - iy\|^2$. Over $\mathbb{R}$ only the first two occur. Since $f$ is linear, $f(x \pm y) = f x \pm f y$ and $f(x \pm iy) = f x \pm i f y$. Since $f$ keeps norms, each of the four numbers for $f x$ and $f y$ equals the number for $x$ and $y$. So the two combinations are equal. $\square$

::: mathlib
`LinearIsometry.inner_map_map` · `Mathlib.Analysis.InnerProductSpace.LinearMap`

`f.inner_map_map x y : ⟪f x, f y⟫_𝕜 = ⟪x, y⟫_𝕜` for `f : E →ₗᵢ[𝕜] E'`. It is a `simp` lemma, and its proof in Mathlib is the proof of the text: it rewrites with `inner_eq_sum_norm_sq_div_four` and `LinearIsometry.norm_map`. The form for an isometric equivalence is `LinearIsometryEquiv.inner_map_map`.

<?decl LinearIsometry.inner_map_map?>
:::

So a linear map keeps inner products if and only if it keeps norms. The proposition is the direction from norms to inner products, and the definition above is the other direction.

**Proposition (polarization for an operator).** Let $V$ be a complex inner product space and $T : V \to V$ a linear map. For all $x, y \in V$,
$$4\langle Ty, x \rangle = \langle T(x + y), x + y \rangle - \langle T(x - y), x - y \rangle + i\langle T(x + iy), x + iy \rangle - i\langle T(x - iy), x - iy \rangle.$$

*Proof.* Put $a = \langle Tx, x \rangle$, $b = \langle Tx, y \rangle$, $c = \langle Ty, x \rangle$ and $d = \langle Ty, y \rangle$. Expand each term with the rules $\langle \lambda u, v \rangle = \bar{\lambda}\langle u, v \rangle$ and $\langle u, \lambda v \rangle = \lambda\langle u, v \rangle$:
$$\langle T(x \pm y), x \pm y \rangle = a \pm b \pm c + d, \qquad \langle T(x \pm iy), x \pm iy \rangle = a \pm ib \mp ic + d.$$
The first two terms of the right side give $2b + 2c$. The last two give $i(2ib - 2ic) = -2b + 2c$. The sum is $4c = 4\langle Ty, x \rangle$. $\square$

::: mathlib
`inner_map_polarization` · `Mathlib.Analysis.InnerProductSpace.LinearMap`

`inner_map_polarization T x y` for `T : V →ₗ[ℂ] V` states the identity of the text, with `⟪T y, x⟫_ℂ` on the left and the division by `4` on the right. The form with `⟪T x, y⟫_ℂ` on the left, with the signs of the last two terms changed, is `inner_map_polarization'`. Both need `[InnerProductSpace ℂ V]`: the field is `ℂ`, not a general `RCLike` field.

<?decl inner_map_polarization?>
:::

**Corollary (the quadratic form determines the operator).** Let $V$ be a complex inner product space and $S, T : V \to V$ linear maps. If $\langle Tx, x \rangle = 0$ for each $x \in V$, then $T = 0$. If $\langle Sx, x \rangle = \langle Tx, x \rangle$ for each $x \in V$, then $S = T$.

*Proof.* If $\langle Tz, z \rangle = 0$ for each $z$, the four terms of the polarization identity are $0$, so $\langle Ty, x \rangle = 0$ for all $x$ and $y$. Take $x = Ty$. Then $\|Ty\|^2 = 0$, so $Ty = 0$. For the second statement apply the first to $S - T$. $\square$

In Mathlib the two statements are `inner_map_self_eq_zero` and `ext_inner_map`. They need a definite inner product, `[NormedAddCommGroup V]`, because the last step uses $\|Ty\| = 0 \Rightarrow Ty = 0$.

**Theorem (conformal maps).** Let $E$ and $F$ be real inner product spaces and $f : E \to F$ a bounded linear map. Then $f$ is conformal if and only if there is a number $c > 0$ with $\langle f u, f v \rangle = c\langle u, v \rangle$ for all $u, v \in E$.

*Proof.* Assume $f = a\ell$ with a real $a \ne 0$ and a linear isometry $\ell$. By the proposition on isometries, $\langle f u, f v \rangle = a^2\langle \ell u, \ell v \rangle = a^2\langle u, v \rangle$, and $c = a^2 > 0$. Conversely, assume that $c$ exists. Put $a = \sqrt{c} > 0$ and $g = a^{-1} f$. Then $\langle g u, g v \rangle = c^{-1}\langle f u, f v \rangle = \langle u, v \rangle$. By the definition of an isometry from the inner product, $g$ is a linear isometry $\ell$. So $f = a\ell$ with $a \ne 0$. $\square$

::: mathlib
`isConformalMap_iff` · `Mathlib.Analysis.InnerProductSpace.ConformalLinearMap`

`isConformalMap_iff f : IsConformalMap f ↔ ∃ c : ℝ, 0 < c ∧ ∀ u v : E, ⟪f u, f v⟫_ℝ = c * ⟪u, v⟫_ℝ` for `f : E →L[ℝ] F` and `[InnerProductSpace ℝ E]`. The proof in Mathlib takes the square root of $c$ and uses `LinearMap.isometryOfInner`, as in the text. The theorem is stated only over `ℝ`.

<?decl isConformalMap_iff?>
:::

Over $\mathbb{C}$ a scalar $a$ gives $\langle a u, a v \rangle = \bar{a}a\langle u, v \rangle = |a|^2\langle u, v \rangle$, so the same proof works with $c = |a|^2$. Mathlib states the criterion only for real spaces, because the calculus of conformal maps uses the real derivative.

### Examples

**Example (a rotation of the plane).** On $\mathbb{R}^2$ let $R(x_1, x_2) = (x_1\cos\theta - x_2\sin\theta,\ x_1\sin\theta + x_2\cos\theta)$. For $u, v \in \mathbb{R}^2$,
$$\langle Ru, Rv \rangle = (u_1\cos\theta - u_2\sin\theta)(v_1\cos\theta - v_2\sin\theta) + (u_1\sin\theta + u_2\cos\theta)(v_1\sin\theta + v_2\cos\theta).$$
The mixed terms $\pm u_1v_2\cos\theta\sin\theta$ and $\pm u_2v_1\cos\theta\sin\theta$ cancel, and $\cos^2\theta + \sin^2\theta = 1$ gives $\langle Ru, Rv \rangle = u_1v_1 + u_2v_2 = \langle u, v \rangle$. By the definition of an isometry from the inner product, $R$ is a linear isometry. The computation of $\|Ru\|$ alone is the case $u = v$.

**Counterexample (the real case of the corollary).** On $\mathbb{R}^2$ let $T(x_1, x_2) = (-x_2, x_1)$, the rotation by a right angle. Then $\langle Tx, x \rangle = -x_2x_1 + x_1x_2 = 0$ for each $x$, but $T \ne 0$. So the corollary on the quadratic form needs the complex field. On $\mathbb{C}^2$ the same matrix gives a different result: for $x = (1, i)$, $Tx = (-i, 1)$ and $\langle Tx, x \rangle = \overline{(-i)} \cdot 1 + \overline{1} \cdot i = i + i = 2i \ne 0$. The proof of the corollary uses the terms with $iy$, and these do not exist over $\mathbb{R}$.

**Example (a scaling and a map that is not conformal).** On $\mathbb{R}^n$ let $f(x) = 3x$. Then $\langle f u, f v \rangle = 9\langle u, v \rangle$, so $f$ is conformal with $c = 9$, and the proof of the theorem gives $f = 3\,\mathrm{id}$. On $\mathbb{R}^2$ let $g(x_1, x_2) = (2x_1, x_2)$. For $e_1 = (1, 0)$ and $e_2 = (0, 1)$, $\langle g e_1, g e_1 \rangle = 4$ and $\langle g e_2, g e_2 \rangle = 1$, while $\langle e_1, e_1 \rangle = \langle e_2, e_2 \rangle = 1$. No single $c$ fits both, so $g$ is not conformal. The map $g$ keeps the right angle between $e_1$ and $e_2$, but it changes the angle between $e_1$ and $e_1 + e_2$ from $\pi/4$ to the angle of $(2, 1)$ with $(1, 0)$.

**Example (multiplication by a complex number).** View $\mathbb{C}$ as the real inner product space $\mathbb{R}^2$, with $\langle u, v \rangle = \operatorname{Re}(\bar{u}v)$. For $a \in \mathbb{C}$ with $a \ne 0$, let $f(z) = az$. Then $\langle f u, f v \rangle = \operatorname{Re}(\bar{a}\bar{u}av) = |a|^2\operatorname{Re}(\bar{u}v) = |a|^2\langle u, v \rangle$. So $f$ is conformal with $c = |a|^2$. With $a = re^{i\varphi}$, $f$ is the rotation by $\varphi$ followed by the scaling by $r$. The conjugation $z \mapsto \bar{z}$ is also conformal, with $c = 1$, since $\operatorname{Re}(u\bar{v}) = \operatorname{Re}(\bar{u}v)$.

### The library around it

The file `Mathlib.Analysis.InnerProductSpace.LinearMap` holds the results of this section, after the map `innerSL` of Section 1.

- `LinearIsometry.inner_map_map`: a linear isometry keeps the inner product.
- `LinearMap.isometryOfInner`: a linear map that keeps the inner product, as a linear isometry.
- `inner_map_polarization`: the polarization identity for $\langle Ty, x \rangle$ with a complex linear map $T$.
- `isConformalMap_iff`: a real bounded linear map is conformal if and only if it multiplies the inner products by one $c > 0$.

The file `Mathlib.Analysis.InnerProductSpace.Orthonormal` connects isometries and orthonormal families. `LinearIsometry.orthonormal_comp_iff` says that $f \circ v$ is orthonormal if and only if $v$ is orthonormal, for a linear isometry $f$. So an isometry of a finite dimensional space maps an orthonormal basis to an orthonormal family. For maps of the complex plane, `isConformalMap_iff_is_complex_or_conj_linear` in `Mathlib.Analysis.Complex.Conformal` says that a real linear map $\mathbb{C} \to \mathbb{C}$ is conformal if and only if it is complex linear or conjugate linear and not zero.

Common errors:

- `LinearIsometry.inner_map_map` needs a bundled isometry `f : E →ₗᵢ[𝕜] E'`. For a bare function with `‖f x‖ = ‖x‖`, first build the isometry from a linear map.
- `inner_map_polarization` has `⟪T y, x⟫_ℂ` on the left, with `y` first. The order matters, since the inner product is not symmetric over `ℂ`.
- `isConformalMap_iff` takes a continuous linear map `E →L[ℝ] F`, not a `LinearMap`.

### Exercises

1. (A) Let $a$ be a unit vector in a real inner product space $E$, and let $s(x) = x - 2\langle a, x \rangle a$. Show that $\langle s x, s y \rangle = \langle x, y \rangle$ for all $x, y$, and conclude that $s$ is a linear isometry.
2. (A) Show that a linear isometry $f : E \to E'$ maps each orthonormal family of $E$ to an orthonormal family of $E'$.
3. (B) Let $E$ be finite dimensional with an orthonormal basis $(e_i)$, and let $f : E \to E'$ be linear with $(f e_i)$ orthonormal. Show that $f$ is a linear isometry.
4. (B) Find all linear maps $T : \mathbb{R}^2 \to \mathbb{R}^2$ with $\langle Tx, x \rangle = 0$ for each $x$. Show that they are the multiples of the rotation by a right angle.
5. (B) Let $f : E \to F$ be a nonzero linear map of real inner product spaces that keeps orthogonality: $\langle u, v \rangle = 0$ implies $\langle f u, f v \rangle = 0$. Show that $f$ is conformal. Hint: for unit vectors $u$ and $v$, the vectors $u + v$ and $u - v$ are orthogonal.
6. (C) Let $E$ and $E'$ be real inner product spaces and $g : E \to E'$ a function, not assumed linear, with $\langle g x, g y \rangle = \langle x, y \rangle$ for all $x, y$. Show that $g$ is linear. Hint: expand $\|g(x + y) - g x - g y\|^2$ and $\|g(tx) - t\,g x\|^2$.

### Notes and history

The polarization identity, which recovers a symmetric or Hermitian form from its quadratic form, is the main tool of this section. For an operator on a complex space it gives the fact that $\langle Tx, x \rangle$ determines $T$, which is useful for the positive operators of Chapter 7, Section 4. A related result for maps that are not assumed linear is the theorem of Mazur and Ulam: a surjective isometry between real normed spaces that maps $0$ to $0$ is linear. Exercise 6 is an easier form of this result for inner products. Conformal linear maps are the derivatives of conformal maps, and the theorem of this section is the linear algebra behind the study of conformal maps in calculus.

### Reference

<?reference?>
