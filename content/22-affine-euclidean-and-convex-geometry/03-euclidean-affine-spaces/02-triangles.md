---
title: Triangles
kind: theory
modules:
  - Mathlib.Geometry.Euclidean.Triangle
  - Mathlib.Geometry.Euclidean.Congruence
  - Mathlib.Geometry.Euclidean.Similarity
  - Mathlib.Geometry.Euclidean.BritishFlag
  - Mathlib.Geometry.Euclidean.Angle.Unoriented.RightAngle
explains:
  E3: [EuclideanGeometry.law_cos, EuclideanGeometry.angle_add_angle_add_angle_eq_pi, EuclideanGeometry.angle_eq_angle_of_dist_eq, EuclideanGeometry.law_sin, EuclideanGeometry.side_angle_side, EuclideanGeometry.angle_side_angle, EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two, EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle, EuclideanGeometry.triangle_congruent_iff_dist_eq, EuclideanGeometry.angle_eq_of_congruent]
  E2: [EuclideanGeometry.similar_of_angle_angle, EuclideanGeometry.dist_eq_of_angle_eq_angle_of_angle_ne_pi, EuclideanGeometry.angle_lt_iff_dist_lt]
  E1: auto
families: []
requires: [V07, V13, V15.C06, V16.C06, V22.C01, V22.C02]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Triangles

### Overview

This section proves the classical theorems on a triangle from the inner product: the law of cosines, Pythagoras, the isosceles triangle, the angle sum, the law of sines and the congruence criteria, with the non-degeneracy hypotheses that Mathlib needs.

Fix three points $A, B, C$ of a Euclidean affine space $P$. Write $a = d(B, C)$, $b = d(C, A)$, $c = d(A, B)$, and $\alpha = \angle BAC$, $\beta = \angle ABC$, $\gamma = \angle BCA$.

### Definitions

**Definition (Congruent and similar triangles).** The triangles $(A, B, C)$ and $(A', B', C')$ are *congruent* if $d(A, B) = d(A', B')$, $d(B, C) = d(B', C')$ and $d(C, A) = d(C', A')$. They are *similar* if there is $r > 0$ with $d(A', B') = r\, d(A, B)$, $d(B', C') = r\, d(B, C)$ and $d(C', A') = r\, d(C, A)$.

A triangle here is an ordered triple of points, not necessarily distinct.

::: mathlib
`Congruent` · `Mathlib.Topology.MetricSpace.Congruence`

`Congruent v₁ v₂`, notation `v₁ ≅ v₂`, says that two families `v₁ v₂ : ι → P` have the same pairwise `edist`. A triangle is the family `![a, b, c] : Fin 3 → P`. `Similar v₁ v₂`, notation `∼`, asks the same up to a factor `r ≠ 0`.

<?decl Congruent?>
:::

### Theorems and proofs

**Theorem (Law of cosines).** $c^2 = a^2 + b^2 - 2ab\cos\gamma$.

*Proof.* $A - B = (A - C) - (B - C)$. So $c^2 = \|A - C\|^2 - 2\langle A - C, B - C\rangle + \|B - C\|^2 = b^2 - 2\langle A - C, B - C\rangle + a^2$. By Section 1, $\langle A - C, B - C\rangle = ab\cos\gamma$ for all points, also when $C = A$ or $C = B$. $\square$

**Corollary (Pythagoras and its converse).** $c^2 = a^2 + b^2$ if and only if $\gamma = \pi/2$.

*Proof.* By the proof above, $c^2 = a^2 + b^2$ if and only if $\langle A - C, B - C\rangle = 0$. By Section 1 this holds if and only if $\gamma = \pi/2$. $\square$

::: mathlib
`EuclideanGeometry.law_cos` · `Mathlib.Geometry.Euclidean.Triangle`

`law_cos p₁ p₂ p₃ : dist p₁ p₃ * dist p₁ p₃ = dist p₁ p₂ * dist p₁ p₂ + dist p₃ p₂ * dist p₃ p₂ - 2 * dist p₁ p₂ * dist p₃ p₂ * Real.cos (∠ p₁ p₂ p₃)` has no hypothesis. The vertex is `p₂`. The proof is in `dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle`, with the same statement, and `law_cos` is an alias of it. Pythagoras with its converse is `dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two`.

<?decl EuclideanGeometry.law_cos?>
<?decl EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle?>
<?decl EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two?>
:::

**Theorem (Pons asinorum).** If $b = c$, then $\beta = \gamma$.

*Proof.* By the law of cosines at $B$ and at $C$, $\langle A - B, C - B\rangle = (c^2 + a^2 - b^2)/2$ and $\langle A - C, B - C\rangle = (a^2 + b^2 - c^2)/2$. Let $b = c$. If $B = C$, then $\beta = \gamma = \pi/2$. If $c = 0$, then $A = B = C$. Otherwise $\cos\beta = a/(2c) = a/(2b) = \cos\gamma$, and $\cos$ is injective on $[0, \pi]$. $\square$

**Theorem (Angle sum).** If $A \ne B$, then $\alpha + \beta + \gamma = \pi$.

*Proof.* First let $A, B, C$ be non-collinear. Put $e_1 = (B - A)/c$. The vector $w = (C - A) - \langle C - A, e_1\rangle e_1$ is orthogonal to $e_1$. It is nonzero, since $C - A$ is not a multiple of $B - A$. Put $e_2 = w/\|w\|$. As in the proof of the triangle inequality for angles, $C - A = b\cos\alpha\, e_1 + b\sin\alpha\, e_2$, with $\sin\alpha > 0$ since $\alpha \in (0, \pi)$. In the orthonormal pair $e_1, e_2$ the vectors are
$$B - A = (c, 0),\quad C - A = (b\cos\alpha, b\sin\alpha),\quad C - B = (b\cos\alpha - c, b\sin\alpha).$$
So $a^2 = (b\cos\alpha - c)^2 + b^2\sin^2\alpha$. The formula for the cosine gives
$$\cos\beta = \frac{\langle A - B, C - B\rangle}{ca} = \frac{c - b\cos\alpha}{a}, \qquad \cos\gamma = \frac{\langle A - C, B - C\rangle}{ab} = \frac{b - c\cos\alpha}{a}.$$
From $\sin\beta \ge 0$ and $\sin^2\beta = 1 - \cos^2\beta = b^2\sin^2\alpha / a^2$ follows $\sin\beta = b\sin\alpha/a$. Now
$$\cos(\alpha + \beta) = \frac{\cos\alpha\,(c - b\cos\alpha) - b\sin^2\alpha}{a} = \frac{c\cos\alpha - b}{a} = -\cos\gamma = \cos(\pi - \gamma),$$
$$\sin(\alpha + \beta) = \frac{\sin\alpha\,(c - b\cos\alpha) + b\sin\alpha\cos\alpha}{a} = \frac{c\sin\alpha}{a} > 0.$$
Since $\alpha + \beta \in (0, 2\pi)$ and its sine is positive, $\alpha + \beta \in (0, \pi)$. Also $\pi - \gamma \in [0, \pi]$, and $\cos$ is injective on $[0, \pi]$. So $\alpha + \beta = \pi - \gamma$.

Now the degenerate cases with $A \ne B$. If $C = A$, then $\beta = \angle ABA = 0$ and $\gamma = \alpha = \pi/2$. If $C = B$, then $\alpha = 0$ and $\beta = \gamma = \pi/2$. If the three points are distinct and collinear, exactly one of them lies strictly between the other two. Its angle is $\pi$ by Section 1, and the other two angles are $0$. $\square$

**Corollary (Law of sines).** $a\sin\beta = b\sin\alpha$, and the same for each pair of sides.

*Proof.* For a non-collinear triangle this is the formula $\sin\beta = b\sin\alpha/a$ of the proof. For distinct collinear points each sine is $0$. If $A = B \ne C$, then $\alpha = \beta = \pi/2$ and $a = b$. If $C = A \ne B$, then $b = 0$ and $\beta = 0$. If $C = B \ne A$, then $a = 0$ and $\alpha = 0$. If all three are equal, all sides are $0$. $\square$

::: mathlib
`EuclideanGeometry.angle_add_angle_add_angle_eq_pi` · `Mathlib.Geometry.Euclidean.Triangle`

`angle_add_angle_add_angle_eq_pi {p₁ p₂} (p₃) (h : p₂ ≠ p₁) : ∠ p₁ p₂ p₃ + ∠ p₂ p₃ p₁ + ∠ p₃ p₁ p₂ = π`. Only one pair of points must differ, by the case study above. `law_sin p₁ p₂ p₃ : sin (∠ p₁ p₂ p₃) * dist p₂ p₃ = sin (∠ p₃ p₁ p₂) * dist p₃ p₁` has no hypothesis.

<?decl EuclideanGeometry.angle_add_angle_add_angle_eq_pi?>
<?decl EuclideanGeometry.law_sin?>
<?decl EuclideanGeometry.angle_eq_angle_of_dist_eq?>
:::

**Theorem (congruence by distances).** Let $t, t'$ be triangles, that is, families $\{0, 1, 2\} \to P$ and $\{0, 1, 2\} \to P'$. Then $t$ and $t'$ are congruent if and only if $d(t_i, t_j) = d(t'_i, t'_j)$ for all $i, j$.

*Proof.* In a metric space the extended distance is $\operatorname{edist}(p, q) = d(p, q)$, seen as an element of $[0, \infty]$. This map from $[0, \infty)$ to $[0, \infty]$ is injective. So equal extended distances for all pairs is the same as equal distances for all pairs. For the three-side form of the definition: the pairs with $i = j$ give $0 = 0$, and $d(t_j, t_i) = d(t_i, t_j)$. So the nine equations follow from the three equations for the pairs $(0, 1)$, $(1, 2)$, $(2, 0)$. $\square$

::: mathlib
`EuclideanGeometry.triangle_congruent_iff_dist_eq` · `Mathlib.Geometry.Euclidean.Congruence`

`triangle_congruent_iff_dist_eq : Congruent t₁ t₂ ↔ ∀ i j : Fin 3, dist (t₁ i) (t₁ j) = dist (t₂ i) (t₂ j)` for `t₁ : Fin 3 → P₁` and `t₂ : Fin 3 → P₂`. It is `congruent_iff_dist_eq` for the index type `Fin 3`. The three-side form is `side_side_side`.

<?decl EuclideanGeometry.triangle_congruent_iff_dist_eq?>
:::

**Theorem (Congruence criteria).** The triangles $(A, B, C)$ and $(A', B', C')$ are congruent in each of these cases.

1. (SSS) $c = c'$, $a = a'$, $b = b'$.
2. (SAS) $c = c'$, $\beta = \beta'$, $a = a'$.
3. (ASA) $A, B, C$ are not collinear, $\beta = \beta'$, $a = a'$, $\gamma = \gamma'$.
4. (AAS) $A, B, C$ are not collinear, $\beta = \beta'$, $\gamma = \gamma'$, $b = b'$.

*Proof.* (1) This is the definition. (2) The law of cosines at $B$ gives $b^2 = c^2 + a^2 - 2ca\cos\beta$, and the same expression for $b'^2$. So $b = b'$, and (1) applies. (3) First, $A', B', C'$ are not collinear. Indeed $a' = a > 0$, so $B' \ne C'$. If $A' = B'$, then $\gamma' = \angle B'C'B' = 0$, but $\gamma \in (0, \pi)$. If $A' = C'$, then $\beta' = 0$ in the same way. If the three primed points are distinct and collinear, one of $\beta', \gamma'$ is $0$ or $\pi$. Now the angle sum gives $\alpha' = \pi - \beta' - \gamma' = \alpha$, and $\sin\alpha > 0$. The law of sines gives $b = a\sin\beta/\sin\alpha = b'$. Then (2) applies to $(B, C, A)$. (4) Here $C' \ne A'$, and the same case study as in (3) shows that the primed points are not collinear; for $B' = C'$ it gives $\beta' = \gamma' = \pi/2$, which is impossible as $\alpha > 0$. So $\alpha' = \alpha$. Then (3) applies to $(B, C, A)$, with the side $b$ between the angles $\gamma$ and $\alpha$. $\square$

SAS needs no non-degeneracy, but ASA and AAS do. For similarity Mathlib has AA for a non-collinear triangle (`similar_of_angle_angle`), and SSS similarity is the definition.

::: mathlib
`EuclideanGeometry.side_angle_side` · `Mathlib.Geometry.Euclidean.Congruence`

`side_angle_side (h : ∠ a b c = ∠ a' b' c') (hd₁ : dist a b = dist a' b') (hd₂ : dist b c = dist b' c') : ![a, b, c] ≅ ![a', b', c']`. `angle_side_angle` adds the hypothesis `¬Collinear ℝ {a, b, c}`, as in the proof above.

<?decl EuclideanGeometry.side_angle_side?>
<?decl EuclideanGeometry.angle_side_angle?>
:::

**Theorem (congruent families have equal angles).** Let $v : \iota \to P$ and $v' : \iota \to P'$ be congruent families of points of two Euclidean affine spaces. Then $\angle v_i v_j v_k = \angle v'_i v'_j v'_k$ for all $i, j, k \in \iota$.

*Proof.* Put $x = v_i - v_j$ and $y = v_k - v_j$, and $x', y'$ in the same way. By the proof of the law of cosines, $2\langle x, y\rangle = d(v_i, v_j)^2 + d(v_k, v_j)^2 - d(v_i, v_k)^2$, and the same formula holds for $x', y'$. The distances are equal, so $\langle x, y\rangle = \langle x', y'\rangle$. Also $\|x\| = d(v_i, v_j) = \|x'\|$ and $\|y\| = \|y'\|$. The angle is $\arccos(\langle x, y\rangle / (\|x\|\,\|y\|))$, so the two angles are equal. This is also true when a norm is $0$: then the two quotients are $0$ by the convention of Section 1, and the two angles are $\pi/2$. $\square$

::: mathlib
`EuclideanGeometry.angle_eq_of_congruent` · `Mathlib.Geometry.Euclidean.Congruence`

`angle_eq_of_congruent (h : v₁ ≅ v₂) (i j k : ι) : ∠ (v₁ i) (v₁ j) (v₁ k) = ∠ (v₂ i) (v₂ j) (v₂ k)`. The two families can be in different Euclidean affine spaces, and `ι` is any index type. For a triangle, `ι = Fin 3`.

<?decl EuclideanGeometry.angle_eq_of_congruent?>
:::

### Examples

**Example (A 3-4-5 triangle).** Let $A = (0, 0)$, $B = (4, 0)$, $C = (0, 3)$. Then $c = 4$, $b = 3$, $a = 5$, and $\alpha = \pi/2$ since $25 = 16 + 9$. The law of cosines gives $\cos\beta = (c^2 + a^2 - b^2)/(2ca) = 4/5$.

**Counterexample (ASA for a degenerate triangle).** On the line $\mathbb{R}$ let $B = 0$, $C = 2$, $A = 1$, and $B' = 0$, $C' = 2$, $A' = 1/2$. Then $\beta = \beta' = 0$, $\gamma = \gamma' = 0$ and $a = a' = 2$. But $c = 1 \ne 1/2 = c'$. The hypothesis $\neg\operatorname{Collinear}$ of `angle_side_angle` excludes this.

**Example (congruent triangles in different spaces).** Let $t = ((0, 0), (4, 0), (0, 3))$ in $\mathbb{R}^2$ and $t' = ((1, 1, 1), (1, 5, 1), (1, 1, 4))$ in $\mathbb{R}^3$. The sides are $4$, $5$, $3$ for both, so $t \cong t'$ by the theorem on congruence by distances. The angle at the vertex $1$ of $t$ is $\arccos(4/5)$, by the 3-4-5 example. For $t'$ the vectors at the vertex $1$ are $(0, -4, 0)$ and $(0, -4, 3)$, with inner product $16$ and norms $4$ and $5$, so the angle is $\arccos(16/20) = \arccos(4/5)$, as the theorem on equal angles says.

### The library around it

`angle_lt_iff_dist_lt` puts the larger angle opposite the larger side. Section 4 of this chapter proves the exterior angle theorem (`exterior_angle_eq_angle_add_angle`) and the theorems of Stewart, Apollonius (`dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq`) and the British flag, which are in `Triangle` and `BritishFlag`. The converse of pons asinorum, `dist_eq_of_angle_eq_angle_of_angle_ne_pi`, needs $\alpha \ne \pi$: on a line with $B = 0$, $A = 1$, $C = 3$, $\beta = \gamma = 0$ but $b \ne c$. Heron's formula is in `Mathlib.Geometry.Euclidean.Volume.Triangle`, with the area of a triangle, and Chapter 5 proves it.

### Exercises

1. (A) Compute the angles of the triangle with sides $a = 7$, $b = 5$, $c = 3$. Show that $\alpha = 2\pi/3$.
2. (A) Show that an equilateral triangle has three angles $\pi/3$.
3. (B) Prove the exterior angle theorem from the angle sum.
4. (B) Show that $\gamma > \pi/2$ if and only if $c^2 > a^2 + b^2$.
5. (C) Prove that $\beta < \gamma$ implies $b < c$ for a non-collinear triangle. Hint: the law of sines and $\sin\gamma - \sin\beta = 2\cos\frac{\beta+\gamma}{2}\sin\frac{\gamma-\beta}{2}$.
6. (C) Show that SSA fails: give two non-congruent triangles with $c = c'$, $a = a'$ and $\gamma = \gamma'$.
7. (B) Let $v, v'$ be congruent families indexed by $\iota$. Show that $v$ is injective if and only if $v'$ is injective.

### Notes and history

The pons asinorum is Proposition 5 of Book I of Euclid, and the angle sum is Proposition 32. The file `Mathlib.Geometry.Euclidean.Triangle` has the authors Joseph Myers and Manuel Candales in its header, `Congruence` has Jovan Gerbscheid and Chu Zheng, `Similarity` has Chu Zheng, and `BritishFlag` has Daniel Liao.

### Reference

<?reference?>
