---
title: Metric relations in triangles
kind: theory
modules:
  - Mathlib.Geometry.Euclidean.Triangle
  - Mathlib.Geometry.Euclidean.BritishFlag
  - Mathlib.Geometry.Euclidean.Angle.Unoriented.RightAngle
explains:
  E3: [EuclideanGeometry.exterior_angle_eq_angle_add_angle, EuclideanGeometry.dist_sq_mul_dist_add_dist_sq_mul_dist, EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq, EuclideanGeometry.dist_sq_add_dist_sq_eq_dist_sq_add_dist_sq_of_angle_eq_pi_div_two, EuclideanGeometry.dist_sq_eq_dist_mul_dist_of_angle_eq_pi_div_two]
  E2: [EuclideanGeometry.dist_sq_add_dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two]
  E1: auto
lower:
  EuclideanGeometry.dist_sq_add_dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two: "the if and only if form of the British flag theorem EuclideanGeometry.dist_sq_add_dist_sq_eq_dist_sq_add_dist_sq_of_angle_eq_pi_div_two, with the same proof"
families: []
requires: [V07, V13, V15.C06, V16.C06, V22.C01, V22.C02]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Metric relations in triangles

### Overview

This section proves five relations between the sides and the angles of a triangle and a point on a line through a side: the exterior angle theorem, Stewart's theorem on a cevian, the theorem of Apollonius on a median, the British flag theorem for a rectangle, and the altitude theorem of a right triangle. Each proof uses only the tools of Sections 1 and 2: the straight angle, the angle sum and the law of cosines.

All points are in a Euclidean affine space $P$ with space of vectors $V$. As in Section 1, $\angle abc$ is the angle at $b$, and $d(a, b)$ is the distance.

### Definitions

**Definition (cevian, median and altitude).** Let $a, b, c \in P$ and let $p$ be strictly between $b$ and $c$, that is, $b \ne c$ and $p - b = t(c - b)$ with $0 < t < 1$. The segment from $a$ to $p$ is a *cevian* of the triangle $(a, b, c)$. It is the *median* if $p$ is the midpoint $\operatorname{mid}(b, c)$. It is the *altitude* if $\angle apb = \pi/2$, and then $p$ is the *foot* of the altitude.

By the corollary on straight angles of Section 1, $p$ is strictly between $b$ and $c$ if and only if $\angle bpc = \pi$, and then $d(b, c) = d(b, p) + d(p, c)$. Mathlib states some theorems of this section with $\angle bpc = \pi$ and others with strict betweenness. The two forms are equivalent by `angle_eq_pi_iff_sbtw`.

::: mathlib
`Sbtw` · `Mathlib.Analysis.Convex.Between`

`Sbtw R x y z` says that `y` is weakly between `x` and `z`, and that `y ≠ x` and `y ≠ z`. Note the order: the middle argument is the point in the middle. `Sbtw.angle₁₂₃_eq_pi` gives `∠ x y z = π` from `Sbtw ℝ x y z`, and `angle_midpoint_eq_pi` gives `∠ p₁ (midpoint ℝ p₁ p₂) p₂ = π` for `p₁ ≠ p₂`.

<?decl Sbtw?>
:::

### Theorems and proofs

**Lemma (supplementary angles).** If $\angle bpc = \pi$, then $\angle apb + \angle apc = \pi$ for each $a \in P$.

*Proof.* By Section 1, $c - p = -r(b - p)$ for some $r > 0$, and $b \ne p$. The quotient in the definition of the angle does not change when one vector is multiplied by $r > 0$. So $\angle apc = \angle(a - p, -(b - p))$. By the basic properties of Section 1, this is $\pi - \angle(a - p, b - p) = \pi - \angle apb$. $\square$

**Theorem (exterior angle).** Let $p_1, p_2, p_3, p \in P$, and let $p_1$ be strictly between $p$ and $p_2$. Then
$$\angle p_3 p_1 p = \angle p_1 p_3 p_2 + \angle p_3 p_2 p_1.$$

*Proof.* Since $p_1$ is strictly between $p$ and $p_2$, $\angle p p_1 p_2 = \pi$ and $p_1 \ne p_2$. The lemma, with the vertex $p_1$ and the point $p_3$, gives $\angle p_3 p_1 p + \angle p_3 p_1 p_2 = \pi$. The angle sum of Section 2 for the triangle $(p_1, p_2, p_3)$ with $p_2 \ne p_1$ gives $\angle p_3 p_1 p_2 + \angle p_1 p_2 p_3 + \angle p_2 p_3 p_1 = \pi$. Subtract the two equations, and use $\angle xyz = \angle zyx$. $\square$

The angle $\angle p_3 p_1 p$ is the exterior angle at $p_1$. The theorem says that it is the sum of the two interior angles at the other vertices. There is no hypothesis on $p_3$: if $p_3$ is on the line, the angles are $0$ and $\pi$, and the equation still holds.

::: mathlib
`EuclideanGeometry.exterior_angle_eq_angle_add_angle` · `Mathlib.Geometry.Euclidean.Triangle`

`exterior_angle_eq_angle_add_angle (p : P) (h : Sbtw ℝ p p₁ p₂) : ∠ p₃ p₁ p = ∠ p₁ p₃ p₂ + ∠ p₃ p₂ p₁`. The lemma on supplementary angles is `angle_add_angle_eq_pi_of_angle_eq_pi`.

<?decl EuclideanGeometry.exterior_angle_eq_angle_add_angle?>
:::

**Theorem (Stewart).** Let $a, b, c, p \in P$ with $\angle bpc = \pi$. Then
$$d(a, b)^2\, d(c, p) + d(a, c)^2\, d(b, p) = d(b, c)\,\big(d(a, p)^2 + d(b, p)\, d(c, p)\big).$$

*Proof.* Write $x = d(b, p)$, $y = d(c, p)$, $h = d(a, p)$ and $\theta = \angle apb$. By the lemma, $\angle apc = \pi - \theta$, so $\cos \angle apc = -\cos\theta$. The law of cosines at $p$ gives
$$d(a, b)^2 = h^2 + x^2 - 2hx\cos\theta, \qquad d(a, c)^2 = h^2 + y^2 + 2hy\cos\theta.$$
Multiply the first equation by $y$ and the second by $x$, and add. The terms with $\cos\theta$ are $-2hxy\cos\theta + 2hxy\cos\theta = 0$. So the left side is $h^2(x + y) + x^2 y + y^2 x = (x + y)(h^2 + xy)$. By Section 1, $d(b, c) = x + y$. $\square$

::: mathlib
`EuclideanGeometry.dist_sq_mul_dist_add_dist_sq_mul_dist` · `Mathlib.Geometry.Euclidean.Triangle`

`dist_sq_mul_dist_add_dist_sq_mul_dist (a b c p : P) (h : ∠ b p c = π) : dist a b ^ 2 * dist c p + dist a c ^ 2 * dist b p = dist b c * (dist a p ^ 2 + dist b p * dist c p)`. The point `a` can be on the line through `b` and `c`.

<?decl EuclideanGeometry.dist_sq_mul_dist_add_dist_sq_mul_dist?>
:::

**Corollary (Apollonius).** For all $a, b, c \in P$, with $m = \operatorname{mid}(b, c)$,
$$d(a, b)^2 + d(a, c)^2 = 2\Big(d(a, m)^2 + \big(d(b, c)/2\big)^2\Big).$$

*Proof.* If $b = c$, then $m = b$ and both sides are $2\,d(a, b)^2$. Let $b \ne c$. Then $\angle bmc = \pi$, and $d(b, m) = d(c, m) = d(b, c)/2$. Put $s = d(b, c)/2 > 0$. Stewart's theorem with $p = m$ gives $d(a, b)^2 s + d(a, c)^2 s = 2s\,(d(a, m)^2 + s^2)$. Divide by $s$. $\square$

For a vector space, with $a = 0$, $b = x$ and $c = y$, the corollary is the parallelogram law $\|x\|^2 + \|y\|^2 = 2\|(x + y)/2\|^2 + 2\|(x - y)/2\|^2$.

::: mathlib
`EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq` · `Mathlib.Geometry.Euclidean.Triangle`

`dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq (a b c : P) : dist a b ^ 2 + dist a c ^ 2 = 2 * (dist a (midpoint ℝ b c) ^ 2 + (dist b c / 2) ^ 2)` has no hypothesis, as in the corollary.

<?decl EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq?>
:::

**Theorem (British flag).** Let $a, b, c, d \in P$ with $\operatorname{mid}(a, c) = \operatorname{mid}(b, d)$ and $\angle bad = \pi/2$. Then for each $p \in P$,
$$d(p, a)^2 + d(p, c)^2 = d(p, b)^2 + d(p, d)^2.$$

*Proof.* Let $m$ be the common midpoint. Apollonius at $p$ gives $d(p, a)^2 + d(p, c)^2 = 2(d(p, m)^2 + (d(a, c)/2)^2)$ and $d(p, b)^2 + d(p, d)^2 = 2(d(p, m)^2 + (d(b, d)/2)^2)$. So it is sufficient to show $d(a, c) = d(b, d)$. Put $u = b - a$ and $w = d - a$. From $\operatorname{mid}(a, c) = \operatorname{mid}(b, d)$ follows $c - a = (b - a) + (d - a) = u + w$, and $b - d = u - w$. The angle at $a$ is $\pi/2$, so $\langle u, w\rangle = 0$ by Section 1. Then $\|u + w\|^2 = \|u\|^2 + \|w\|^2 = \|u - w\|^2$. $\square$

The hypotheses say that $a, b, c, d$ are the vertices of a rectangle in this order: the diagonals $ac$ and $bd$ bisect each other, and the angle at $a$ is a right angle. The point $p$ can be outside the plane of the rectangle.

::: mathlib
`EuclideanGeometry.dist_sq_add_dist_sq_eq_dist_sq_add_dist_sq_of_angle_eq_pi_div_two` · `Mathlib.Geometry.Euclidean.BritishFlag`

`dist_sq_add_dist_sq_eq_dist_sq_add_dist_sq_of_angle_eq_pi_div_two (h₁ : midpoint ℝ a c = midpoint ℝ b d) (h₂ : ∠ b a d = π / 2) (p : P) : dist p a ^ 2 + dist p c ^ 2 = dist p b ^ 2 + dist p d ^ 2`. The converse for one point `p` is in `dist_sq_add_dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two`.

<?decl EuclideanGeometry.dist_sq_add_dist_sq_eq_dist_sq_add_dist_sq_of_angle_eq_pi_div_two?>
:::

**Corollary (converse of the British flag theorem).** Let $a, b, c, d \in P$ with $\operatorname{mid}(a, c) = \operatorname{mid}(b, d)$, and let $p \in P$. Then $d(p, a)^2 + d(p, c)^2 = d(p, b)^2 + d(p, d)^2$ if and only if $\angle bad = \pi/2$.

*Proof.* With the notation of the proof above, the two sides differ by $\tfrac12\big(d(a, c)^2 - d(b, d)^2\big) = \tfrac12\big(\|u + w\|^2 - \|u - w\|^2\big) = 2\langle u, w\rangle$. So the equation holds if and only if $\langle u, w\rangle = 0$, that is, if and only if $\angle bad = \pi/2$ by Section 1. $\square$

So among parallelograms, the equation of the British flag for one point $p$ characterizes the rectangles. In Mathlib the angle with the zero vector is $\pi/2$, so the corollary also holds for a degenerate parallelogram with $b = a$ or $d = a$. This uses `InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two`.

- `EuclideanGeometry.dist_sq_add_dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two`: for `h : midpoint ℝ a c = midpoint ℝ b d` and each `p`, the equation of the British flag holds if and only if `∠ b a d = π / 2`.

**Theorem (altitude of a right triangle).** Let $p_1, p_2, p_3, p_4 \in P$ with $p_4$ strictly between $p_1$ and $p_3$, $\angle p_1 p_4 p_2 = \pi/2$ and $\angle p_1 p_2 p_3 = \pi/2$. Then
$$d(p_2, p_4)^2 = d(p_1, p_4)\, d(p_3, p_4).$$

*Proof.* Write $h = d(p_2, p_4)$, $x = d(p_1, p_4)$ and $y = d(p_3, p_4)$. Since $\angle p_1 p_4 p_3 = \pi$, the lemma gives $\angle p_3 p_4 p_2 = \pi - \pi/2 = \pi/2$, and $d(p_1, p_3) = x + y$. Pythagoras of Section 2 at $p_4$ gives $d(p_1, p_2)^2 = x^2 + h^2$ and $d(p_3, p_2)^2 = y^2 + h^2$. Pythagoras at $p_2$ gives $d(p_1, p_3)^2 = d(p_1, p_2)^2 + d(p_3, p_2)^2$. So $(x + y)^2 = x^2 + y^2 + 2h^2$, and $2xy = 2h^2$. $\square$

The segment $p_2 p_4$ is the altitude from the right angle onto the hypotenuse $p_1 p_3$. The theorem says that its length is the geometric mean of the two parts of the hypotenuse.

::: mathlib
`EuclideanGeometry.dist_sq_eq_dist_mul_dist_of_angle_eq_pi_div_two` · `Mathlib.Geometry.Euclidean.Angle.Unoriented.RightAngle`

`dist_sq_eq_dist_mul_dist_of_angle_eq_pi_div_two (h : Sbtw ℝ p₁ p₄ p₃) (h₁ : ∠ p₁ p₄ p₂ = π / 2) (h₂ : ∠ p₁ p₂ p₃ = π / 2) : dist p₂ p₄ ^ 2 = dist p₁ p₄ * dist p₃ p₄`. With the first two hypotheses, `dist_sq_eq_dist_mul_dist_iff_angle_eq_pi_div_two` shows that the equation is equivalent to the right angle at `p₂`.

<?decl EuclideanGeometry.dist_sq_eq_dist_mul_dist_of_angle_eq_pi_div_two?>
:::

### Examples

**Example (an exterior angle).** Let $p_2 = (0, 0)$, $p_1 = (1, 0)$, $p_3 = (1, 1)$ and $p = (2, 0)$ in $\mathbb{R}^2$. Then $p_1$ is strictly between $p$ and $p_2$. At $p_1$ the vectors $p_3 - p_1 = (0, 1)$ and $p - p_1 = (1, 0)$ are orthogonal, so the exterior angle is $\pi/2$. At $p_3$ the vectors $(0, -1)$ and $(-1, -1)$ give $\pi/4$, and at $p_2$ the vectors $(1, 1)$ and $(1, 0)$ give $\pi/4$. The sum is $\pi/2$.

**Example (Stewart for a cevian).** Let $b = (0, 0)$, $c = (4, 0)$, $p = (1, 0)$ and $a = (1, 3)$. Then $d(a, b)^2 = 10$, $d(a, c)^2 = 18$, $d(b, p) = 1$, $d(c, p) = 3$, $d(a, p) = 3$ and $d(b, c) = 4$. The left side is $10 \cdot 3 + 18 \cdot 1 = 48$, and the right side is $4\,(9 + 3) = 48$.

**Example (a median).** Let $a = (1, 2)$, $b = (0, 0)$ and $c = (4, 0)$. Then $m = (2, 0)$, $d(a, b)^2 + d(a, c)^2 = 5 + 13 = 18$, and $2\,(d(a, m)^2 + 2^2) = 2\,(5 + 4) = 18$.

**Example (a British flag).** Let $a = (0, 0)$, $b = (3, 0)$, $c = (3, 2)$ and $d = (0, 2)$. The common midpoint is $(3/2, 1)$, and $\angle bad = \pi/2$. For $p = (5, 7)$, $d(p, a)^2 + d(p, c)^2 = 74 + 29 = 103$ and $d(p, b)^2 + d(p, d)^2 = 53 + 50 = 103$.

**Counterexample (a parallelogram that is not a rectangle).** Let $a = (0, 0)$, $b = (2, 0)$, $c = (3, 1)$ and $d = (1, 1)$. The common midpoint is $(3/2, 1/2)$, but $\angle bad = \pi/4$. For $p = a$, $d(p, a)^2 + d(p, c)^2 = 0 + 10 = 10$, and $d(p, b)^2 + d(p, d)^2 = 4 + 2 = 6$. So the hypothesis on the angle is necessary.

**Example (an altitude).** Let $p_1 = (-1, 0)$, $p_3 = (4, 0)$, $p_4 = (0, 0)$ and $p_2 = (0, 2)$. The vectors $p_1 - p_2 = (-1, -2)$ and $p_3 - p_2 = (4, -2)$ have inner product $0$, so the angle at $p_2$ is $\pi/2$. Then $d(p_2, p_4)^2 = 4 = 1 \cdot 4$. If $p_2$ moves to $(0, 1)$, the angle at $p_2$ is not $\pi/2$, and $1 \ne 4$.

### The library around it

The lemma on supplementary angles is `angle_add_angle_eq_pi_of_angle_eq_pi`, and $d(b, c) = d(b, p) + d(p, c)$ is `dist_eq_add_dist_of_angle_eq_pi`. In `RightAngle`, `dist_sq_eq_dist_mul_dist_of_angle_eq_pi_div_two'` is the theorem for a leg: under the same hypotheses, $d(p_1, p_2)^2 = d(p_1, p_3)\, d(p_1, p_4)$. The same file has the trigonometry of a right triangle, which Chapter 4 uses. Section 2 has the law of cosines and the angle sum that the proofs above use, and `angle_lt_iff_dist_lt` there compares angles and opposite sides.

### Exercises

1. (A) A triangle has sides $d(a, b) = 4$, $d(a, c) = 6$ and $d(b, c) = 5$. Find the length of the median from $a$.
2. (A) In the triangle of Exercise 1, let $p$ be on the side $bc$ with $d(b, p) = 2$. Use Stewart's theorem to show $d(a, p)^2 = 18$.
3. (A) Show that the exterior angle at a vertex of a non-collinear triangle is larger than each of the two interior angles at the other vertices.
4. (B) Prove the parallelogram law $\|x + y\|^2 + \|x - y\|^2 = 2\|x\|^2 + 2\|y\|^2$ in an inner product space from the theorem of Apollonius.
5. (B) Under the hypotheses of the altitude theorem, prove $d(p_1, p_2)^2 = d(p_1, p_3)\, d(p_1, p_4)$.
6. (B) Let $\operatorname{mid}(a, c) = \operatorname{mid}(b, d)$ and suppose $d(a, c)^2 = d(a, b)^2 + d(a, d)^2$. This is the equation of the British flag for $p = a$. Show $\angle bad = \pi/2$.
7. (B) Let $b \ne c$ and $k \in \mathbb{R}$. Use Apollonius to show that the set of $a$ with $d(a, b)^2 + d(a, c)^2 = k$ is a sphere with centre $\operatorname{mid}(b, c)$ if $k > d(b, c)^2/2$, a point if $k = d(b, c)^2/2$, and empty if $k < d(b, c)^2/2$.
8. (C) Let $p_4$ be strictly between $p_1$ and $p_3$, $\angle p_1 p_4 p_2 = \pi/2$ and $d(p_2, p_4)^2 = d(p_1, p_4)\, d(p_3, p_4)$. Prove $\angle p_1 p_2 p_3 = \pi/2$.

### Notes and history

The exterior angle theorem is part of Proposition 32 of Book I of Euclid, with the angle sum. The altitude theorem follows from Proposition 8 of Book VI, on the similar triangles that the altitude cuts from a right triangle. Stewart's theorem is named after Matthew Stewart, and the theorem of Apollonius after Apollonius of Perga. The file `Mathlib.Geometry.Euclidean.BritishFlag` has Daniel Liao in its header, and `Mathlib.Geometry.Euclidean.Angle.Unoriented.RightAngle` has Joseph Myers and Daniel Liao.

### Reference

<?reference?>
