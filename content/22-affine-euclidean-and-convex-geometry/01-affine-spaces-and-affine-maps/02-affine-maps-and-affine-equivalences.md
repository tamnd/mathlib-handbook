---
title: Affine maps and affine equivalences
kind: theory
modules:
  - Mathlib.LinearAlgebra.AffineSpace.AffineMap
  - Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
  - Mathlib.LinearAlgebra.AffineSpace.Slope
  - Mathlib.LinearAlgebra.AffineSpace.Ordered
  - Mathlib.LinearAlgebra.AffineSpace.Homogenization
explains:
  E3: [AffineMap, AffineMap.mk', AffineMap.lineMap, AffineMap.homothety, AffineEquiv, AffineEquiv.ofBijective, AffineEquiv.group, AffineEquiv.linearHom, slope, map_le_lineMap_iff_slope_le_slope, Homogenization, Homogenization.lift]
  E2: [AffineMap.map_vadd, AffineMap.ext_linear, AffineMap.const, AffineMap.linear_injective_iff, AffineMap.lineMap_apply, AffineMap.decomp, AffineMap.linearHom, AffineEquiv.symm, AffineEquiv.trans, AffineEquiv.constVAdd, AffineMap.slope_comp, lineMap_le_map_iff_slope_le_slope, Homogenization.ofPoint, Homogenization.weight, Homogenization.ofVector]
  E1: auto
lower:
  AffineMap.const: "a basic example of the definition AffineMap: the constant map, with linear part zero"
  AffineEquiv.constVAdd: "a basic example of the definition AffineEquiv: the translations, the kernel of AffineEquiv.linearHom"
  Homogenization.ofPoint: "the canonical embedding that comes with the definition Homogenization and serves to state Homogenization.lift"
  Homogenization.ofVector: "the linear part of Homogenization.ofPoint, by Homogenization.ofPoint_linear"
families: []
requires: [V05.C06, V07]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Affine maps and affine equivalences

### Overview

An affine map between affine spaces is a map that is linear after a choice of origin in each space. Each affine map has a linear part, and it is determined by its linear part and the image of one point. This section also studies the affine group. It ends with slopes and with the homogenization of an affine space.

Throughout, $k$ is a ring, $P_1$ and $P_2$ are affine spaces over $k$-modules $V_1$ and $V_2$.

### Definitions

**Definition (affine map).** An *affine map* $f : P_1 \to P_2$ is a map together with a $k$-linear map $L : V_1 \to V_2$ such that $f(v +_v p) = L(v) +_v f(p)$ for all $v \in V_1$ and $p \in P_1$. The map $L$ is the *linear part* of $f$.

::: mathlib
`AffineMap` · `Mathlib.LinearAlgebra.AffineSpace.AffineMap`

`structure AffineMap (k P1 P2)` has the fields `toFun`, `linear : V1 →ₗ[k] V2` and `map_vadd' : ∀ p v, toFun (v +ᵥ p) = linear v +ᵥ toFun p`. The notation is `P1 →ᵃ[k] P2`. The ring is part of the type. See also `AffineMap.map_vadd`.

<?decl AffineMap?>
:::

**Definition (line map and homothety).** For $p_0, p_1 \in P$ the *line map* is $\ell_{p_0 p_1} : k \to P$, $\ell_{p_0 p_1}(c) = c(p_1 -_v p_0) +_v p_0$. For $c_0 \in P$ and $r \in k$, with $k$ commutative, the *homothety* with center $c_0$ and ratio $r$ is $h_{c_0, r}(p) = r(p -_v c_0) +_v c_0$.

The line map is affine with linear part $c \mapsto c(p_1 -_v p_0)$, and $\ell(0) = p_0$, $\ell(1) = p_1$. The homothety is affine with linear part $r \cdot \mathrm{id}$.

::: mathlib
`AffineMap.lineMap` · `Mathlib.LinearAlgebra.AffineSpace.AffineMap`

`AffineMap.lineMap p₀ p₁ : k →ᵃ[k] P1`, with `AffineMap.lineMap_apply : lineMap p₀ p₁ c = c • (p₁ -ᵥ p₀) +ᵥ p₀`. The homothety is `AffineMap.homothety c r`.

<?decl AffineMap.lineMap?>
:::

**Definition (affine equivalence).** An *affine equivalence* $P_1 \to P_2$ is a bijection $f$ with a linear equivalence $L : V_1 \to V_2$ such that $f(v +_v p) = L(v) +_v f(p)$.

::: mathlib
`AffineEquiv` · `Mathlib.LinearAlgebra.AffineSpace.AffineEquiv`

`AffineEquiv k P₁ P₂` extends `P₁ ≃ P₂` with `linear : V₁ ≃ₗ[k] V₂` and `map_vadd'`. The notation is `P₁ ≃ᵃ[k] P₂`. See `AffineEquiv.symm` and `AffineEquiv.trans`. Translations are `AffineEquiv.constVAdd`.

<?decl AffineEquiv?>
:::

**Definition (slope).** Let $k$ be a field and $f : k \to P$. For $a, b \in k$ the *slope* of $f$ on $[a, b]$ is $\operatorname{slope}(f, a, b) = (b - a)^{-1}(f(b) -_v f(a)) \in V$.

::: mathlib
`slope` · `Mathlib.LinearAlgebra.AffineSpace.Slope`

`slope f a b = (b - a)⁻¹ • (f b -ᵥ f a)`. For `a = b` the value is `0`, since `0⁻¹ = 0` in Mathlib. For an affine map `g`, `AffineMap.slope_comp` gives the slope of `g ∘ f` as the image of the slope of `f` under the linear part.

<?decl slope?>
:::

**Definition (the embeddings into the homogenization).** Let $\widehat{P}$ be the homogenization of $P$ over $R$, with the linear form $w : \widehat{P} \to R$, the *weight*. The *point embedding* $\iota : P \to \widehat{P}$ is an injective affine map onto the hyperplane $w = 1$. The *vector embedding* $j : V \to \widehat{P}$ is an injective linear map onto the hyperplane $w = 0$, and $j(p -_v q) = \iota(p) - \iota(q)$.

The two maps fix the picture of $P$ inside a module: points have weight $1$ and vectors have weight $0$. The last equation says that $j$ is the linear part of $\iota$.

### Theorems and proofs

**Theorem (construction from a base point).** Let $f : P_1 \to P_2$ be a map, $L : V_1 \to V_2$ linear and $p \in P_1$, with $f(q) = L(q -_v p) +_v f(p)$ for all $q$. Then $f$ is affine with linear part $L$. The linear part of an affine map is unique, and two affine maps with the same linear part and the same value at one point are equal.

*Proof.* For $v \in V_1$ and $q \in P_1$, rule (4) of Section 1 gives $(v +_v q) -_v p = v + (q -_v p)$. So $f(v +_v q) = (L v + L(q -_v p)) +_v f(p) = L v +_v f(q)$. The linear part is unique, since $L v = f(v +_v p) -_v f(p)$. If $f$ and $g$ have the linear part $L$ and $f(p) = g(p)$, then $f(q) = L(q -_v p) +_v f(p) = g(q)$. $\square$

::: mathlib
`AffineMap.mk'` · `Mathlib.LinearAlgebra.AffineSpace.AffineMap`

`AffineMap.mk' f f' p h` builds an affine map from `h : ∀ p', f p' = f' (p' -ᵥ p) +ᵥ f p`. Extensionality is `AffineMap.ext_linear`. Constant maps are `AffineMap.const k P1 q`.

<?decl AffineMap.mk'?>
:::

For modules, the theorem with $p = 0$ gives $f = L + f(0)$. This is `AffineMap.decomp`.

**Proposition (constant maps and translations).** For $q \in P_2$, the constant map $c_q : P_1 \to P_2$, $c_q(p) = q$, is affine with linear part $0$. For $v \in V_1$, the translation $t_v : P_1 \to P_1$, $t_v(p) = v +_v p$, is an affine equivalence with linear part $\mathrm{id}$, and $t_v^{-1} = t_{-v}$.

*Proof.* For the constant map, $c_q(u +_v p) = q = 0 +_v q = 0(u) +_v c_q(p)$. For the translation, $t_v(u +_v p) = v +_v (u +_v p) = (v + u) +_v p = u +_v t_v(p)$, since addition in $V_1$ is commutative. Also $t_{-v}(t_v(p)) = (-v + v) +_v p = p$, and in the same way $t_v \circ t_{-v} = \mathrm{id}$. $\square$

The constant maps show that the affine endomorphisms of $P$ are not all invertible. The translations are the kernel of the map to $GL(V)$ in the theorem on the affine group below.

**Theorem (injective, surjective, bijective).** An affine map $f$ is injective, surjective or bijective if and only if its linear part $L$ is.

*Proof.* Fix $p \in P_1$. By the construction theorem, $f = \tau \circ L \circ \sigma$ with $\sigma(q) = q -_v p$ and $\tau(w) = w +_v f(p)$. The maps $\sigma : P_1 \to V_1$ and $\tau : V_2 \to P_2$ are bijections by Section 1. A composite with bijections on both sides is injective, surjective or bijective exactly when the middle map is. $\square$

In Lean these are `AffineMap.linear_injective_iff` and its two variants.

**Theorem (inverse of a bijective affine map).** Let $f : P_1 \to P_2$ be a bijective affine map with linear part $L$. Then $f^{-1}$ is affine with linear part $L^{-1}$, so $f$ is an affine equivalence.

*Proof.* By the previous theorem, $L$ is a bijective linear map, so $L^{-1}$ is linear. For $w \in V_2$ and $q \in P_2$, put $p = f^{-1}(q)$. Then $f(L^{-1}(w) +_v p) = L L^{-1}(w) +_v f(p) = w +_v q$. Apply $f^{-1}$: $f^{-1}(w +_v q) = L^{-1}(w) +_v f^{-1}(q)$. $\square$

::: mathlib
`AffineEquiv.ofBijective` · `Mathlib.LinearAlgebra.AffineSpace.AffineEquiv`

`AffineEquiv.ofBijective : Function.Bijective φ → P₁ ≃ᵃ[k] P₂` for `φ : P₁ →ᵃ[k] P₂`.

<?decl AffineEquiv.ofBijective?>
:::

**Theorem (the group of affine automorphisms).** The affine equivalences $P \to P$ form a group. The product is the composition $f \circ g$, the unit is the identity, and the inverse of $f$ is the inverse map $f^{-1}$.

*Proof.* Let $f$ and $g$ be affine equivalences with linear parts $L_f$ and $L_g$. The map $f \circ g$ is a bijection, and $f(g(v +_v p)) = f(L_g v +_v g(p)) = L_f L_g v +_v f(g(p))$. The map $L_f L_g$ is a linear equivalence, so $f \circ g$ is an affine equivalence. The identity is an affine equivalence with linear part $\mathrm{id}$. By the theorem on the inverse, $f^{-1}$ is an affine equivalence with linear part $L_f^{-1}$. Composition of maps is associative, the identity is neutral, and $f \circ f^{-1} = f^{-1} \circ f = \mathrm{id}$. These equations of maps are equations of affine equivalences, because an affine equivalence is determined by its map: the linear part is $L v = f(v +_v p) -_v f(p)$, by the construction theorem. $\square$

The hypothesis that $f$ is bijective is needed. An affine map that is not bijective, such as a constant map, has no inverse, so the affine endomorphisms form only a monoid.

::: mathlib
`AffineEquiv.group` · `Mathlib.LinearAlgebra.AffineSpace.AffineEquiv`

`AffineEquiv.group : Group (P₁ ≃ᵃ[k] P₁)` for any ring `k`. The product follows the order of composition: `AffineEquiv.mul_def` says `e * e' = e'.trans e`, so `AffineEquiv.coe_mul` gives `⇑(e * e') = ⇑e ∘ ⇑e'`. The unit is `AffineEquiv.refl k P₁` by `AffineEquiv.one_def`, and the inverse is `AffineEquiv.symm` by `AffineEquiv.inv_def`.

<?decl AffineEquiv.group?>
:::

**Theorem (the affine group).** The affine automorphisms of $P$ form a group under composition. The map $f \mapsto L$ that sends an automorphism to its linear part is a surjective group homomorphism onto $GL(V)$, and its kernel is the group of translations, which is isomorphic to $V$.

*Proof.* The linear part of $f \circ g$ is $L_f L_g$, since $f(g(v +_v p)) = f(L_g v +_v g p) = L_f L_g v +_v f g p$. So the map is a homomorphism. For surjectivity, fix $o \in P$ and $A \in GL(V)$. The map $p \mapsto A(p -_v o) +_v o$ is affine with linear part $A$, by the construction theorem, and it is bijective by the theorem on bijectivity. If $L = \mathrm{id}$, put $v = f(o) -_v o$. For each $p$, $f(p) = (p -_v o) +_v f(o)$ and $v +_v p = (v + (p -_v o)) +_v o$. Both are $((f(o) -_v o) + (p -_v o)) +_v o$. So $f$ is the translation by $v$. Conversely, translations have linear part $\mathrm{id}$, and $v \mapsto (p \mapsto v +_v p)$ is an injective homomorphism from $V$. $\square$

::: mathlib
`AffineEquiv.linearHom` · `Mathlib.LinearAlgebra.AffineSpace.AffineEquiv`

`AffineEquiv.linearHom` is `AffineEquiv.linear` on automorphisms as a `MonoidHom` from `P ≃ᵃ[k] P` to `V ≃ₗ[k] V`. In `AffineEquiv.group`, `e * e' = e'.trans e`. For endomorphisms it is `AffineMap.linearHom`.

<?decl AffineEquiv.linearHom?>
:::

**Theorem (chord and slopes).** Let $k$ be an ordered field, $E$ an ordered $k$-module, $f : k \to E$, $a < b$, $0 < r < 1$ and $c = \ell_{ab}(r)$. Then $f(c) \le \ell_{f a, f b}(r)$ if and only if $\operatorname{slope}(f, a, c) \le \operatorname{slope}(f, c, b)$.

*Proof.* Here $c - a = r(b - a) > 0$ and $b - c = (1 - r)(b - a) > 0$. Multiply the slope inequality by the positive scalar $r(1 - r)(b - a)$. The result is $(1 - r)(f c - f a) \le r(f b - f c)$, which is $f(c) \le (1 - r)f(a) + r f(b) = \ell_{f a, f b}(r)$. $\square$

::: mathlib
`map_le_lineMap_iff_slope_le_slope` · `Mathlib.LinearAlgebra.AffineSpace.Ordered`

The statement needs instances such as `PosSMulReflectLE k E`. The reverse form is `lineMap_le_map_iff_slope_le_slope`. Chapter 6 uses these lemmas for convex functions.

<?decl map_le_lineMap_iff_slope_le_slope?>
:::

### Examples

**Example (an explicit affine equivalence).** Let $f : \mathbb{R}^2 \to \mathbb{R}^2$, $f(x, y) = (2x + y + 1, x - 3)$. By `AffineMap.decomp`, $L(x, y) = (2x + y, x)$ and $f(0) = (1, -3)$. The determinant of $L$ is $-1$, so $f$ is bijective and $f^{-1}$ is affine with linear part $L^{-1}(u, v) = (v, u - 2v)$. Solving $u = 2x + y + 1$, $v = x - 3$ gives $f^{-1}(u, v) = (v + 3, u - 2v - 7)$.

**Example (the affine group of the line).** Let $k$ be a field and $P = k$. By Exercise 2, an affine map $k \to k$ is $x \mapsto ax + b$, and it is bijective if and only if $a \neq 0$. Write $f_{a, b}(x) = ax + b$. Then $f_{a, b}(f_{c, d}(x)) = a(cx + d) + b = acx + (ad + b)$, so $f_{a, b} \circ f_{c, d} = f_{ac, ad + b}$. The unit is $f_{1, 0}$, and the inverse of $f_{a, b}$ is $f_{a^{-1}, -a^{-1} b}$, since $f_{a, b} \circ f_{a^{-1}, -a^{-1}b} = f_{1, -b + b} = f_{1, 0}$. The group is not commutative: $f_{2, 0} \circ f_{1, 1} = f_{2, 2}$, but $f_{1, 1} \circ f_{2, 0} = f_{2, 1}$.

**Example (an affine group over the integers).** Let $k = \mathbb{Z}$ and $P = V = \mathbb{Z}$. The linear equivalences $\mathbb{Z} \to \mathbb{Z}$ are $x \mapsto x$ and $x \mapsto -x$, since the image of $1$ must generate $\mathbb{Z}$. By `AffineMap.decomp`, the affine equivalences of $\mathbb{Z}$ are the maps $x \mapsto x + b$ and $x \mapsto -x + b$ with $b \in \mathbb{Z}$. The map $x \mapsto 2x$ is affine and injective, but it is not an element of the group, because it is not surjective.

**Counterexample (the ring matters).** Complex conjugation $\kappa : \mathbb{C} \to \mathbb{C}$ is $\mathbb{R}$-linear, so it is an $\mathbb{R}$-affine map. It is not $\mathbb{C}$-affine. If it were, `AffineMap.decomp` would give $\kappa(z) = a z + \kappa(0) = a z$ with $a \in \mathbb{C}$. From $\kappa(1) = 1$, $a = 1$, but $\kappa(i) = -i \neq i$.

### The library around it

The file `Mathlib.LinearAlgebra.AffineSpace.Homogenization` embeds $P$, by `Homogenization.ofPoint`, into a module, the *homogenization*, as the hyperplane where the linear form `Homogenization.weight` is $1$. An affine map into a module extends uniquely to a linear map. The docstring says that the homogenization is isomorphic to `V × R`, but not canonically unless `P = V`.

- `AffineMap.const`: `AffineMap.const k P1 q` is the constant affine map with value `q`, and `AffineMap.const_linear` says that its linear part is `0`.
- `AffineEquiv.constVAdd`: `AffineEquiv.constVAdd k P₁ v` is the translation by `v`, with `AffineEquiv.linear_constVAdd` for its linear part and `AffineEquiv.constVAdd_symm` for its inverse.
- `Homogenization.ofPoint`: the affine embedding `P →ᵃ[R] Homogenization R P`, with `Homogenization.weight_ofPoint` for the weight $1$ and `Homogenization.ofPoint_injective`.
- `Homogenization.ofVector`: the linear embedding `V →ₗ[R] Homogenization R P`, with `Homogenization.ofPoint_linear : Homogenization.ofPoint.linear = Homogenization.ofVector` and `Homogenization.ofVector_vsub`.

::: mathlib
`Homogenization.lift` · `Mathlib.LinearAlgebra.AffineSpace.Homogenization`

`Homogenization.lift : (P →ᵃ[R] W) ≃+ (Homogenization R P →ₗ[R] W)` for a module `W` over `R`.

<?decl Homogenization.lift?>
:::

### Exercises

1. (A) Find the linear part and the value at $0$ of $f(x, y, z) = (x - z + 2, 3y, x + y + z - 1)$. Is $f$ bijective?
2. (A) Show that an affine map $f : k \to k$ has the form $f(x) = ax + b$, and that $\operatorname{slope}(f, s, t) = a$ for $s \neq t$.
3. (B) Show that an affine map $f : \mathbb{R}^2 \to \mathbb{R}^2$ that fixes $(0,0)$, $(1,0)$ and $(0,1)$ is the identity.
4. (B) In $\mathbb{R}^n$, let $rs \neq 1$. Show that $h_{a, r} \circ h_{b, s}$ is a homothety with ratio $rs$, and find its center.
5. (B) Let $f : \mathbb{R} \to \mathbb{R}$, $a < b$, and suppose $\operatorname{slope}(f, a, c) \le \operatorname{slope}(f, c, b)$ for each $c \in (a, b)$. Show that the graph of $f$ on $[a, b]$ lies below the chord.
6. (C) Show that the conjugation of a translation by an affine automorphism $g$ is a translation: $g \circ t_v \circ g^{-1} = t_{L_g v}$. Deduce that the affine group is a semidirect product of $V$ and $GL(V)$.
7. (A) In the affine group of $\mathbb{R}$, let $f(x) = 2x$ and $g(x) = x + 1$. Compute $f \circ g \circ f^{-1} \circ g^{-1}$ and show that it is a translation.

### Notes and history

The file on affine maps has the author Joseph Myers. Yury Kudryashov wrote the files on affine equivalences, slopes and ordered line maps. The file on homogenization has the author Attila Gáspár.

### Reference

<?reference?>
