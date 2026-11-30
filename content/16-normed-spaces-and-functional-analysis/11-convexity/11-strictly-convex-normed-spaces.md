---
title: Strictly convex normed spaces
kind: theory
modules:
  - Mathlib.Analysis.Convex.StrictConvexSpace
  - Mathlib.Analysis.Convex.Strict.Extreme
  - Mathlib.Analysis.Convex.StrictConvexBetween
explains:
  E3: [StrictConvexSpace]
  E2: [StrictConvexSpace.strictConvex_closedBall, strictConvex_closedBall, StrictConvexSpace.of_strictConvex_unitClosedBall, combo_mem_ball_of_ne, openSegment_subset_ball_of_ne, sameRay_iff_norm_add, norm_add_lt_of_not_sameRay, dist_add_dist_eq_iff, disjoint_interior_extremePoints, extremePoints_closedBall_subset_sphere, StrictConvex.sdiff_interior_subset_extremePoints, StrictConvex.extremePoints_eq_sdiff_interior]
  E1: auto
lower:
  StrictConvexSpace.strictConvex_closedBall: "the field of the class StrictConvexSpace, the closed balls of center 0"
  strictConvex_closedBall: "the form of StrictConvexSpace.strictConvex_closedBall for a closed ball with any center and any radius"
  StrictConvexSpace.of_strictConvex_unitClosedBall: "a constructor of the class StrictConvexSpace that checks only the unit ball, by scaling"
  combo_mem_ball_of_ne: "the form of the definition of StrictConvexSpace with convex combinations, for a ball with any center; norm_combo_lt_of_ne is the case of center 0"
  openSegment_subset_ball_of_ne: "the form of combo_mem_ball_of_ne with the open segment in place of one combination"
  sameRay_iff_norm_add: "the equality case of the triangle inequality, a consequence of norm_combo_lt_of_ne and a characterization of StrictConvexSpace"
  norm_add_lt_of_not_sameRay: "the strict triangle inequality, the contrapositive of one half of sameRay_iff_norm_add"
  dist_add_dist_eq_iff: "the form of sameRay_iff_norm_add for distances in a normed torsor, the main step of Isometry.affineIsometryOfStrictConvexSpace"
  disjoint_interior_extremePoints: "a general fact on extreme points in a topological vector space, used for StrictConvex.extremePoints_eq_sdiff_interior"
  extremePoints_closedBall_subset_sphere: "the case of a closed ball of disjoint_interior_extremePoints, in any normed space"
  StrictConvex.sdiff_interior_subset_extremePoints: "one inclusion of StrictConvex.extremePoints_eq_sdiff_interior, with no hypothesis on the space"
  StrictConvex.extremePoints_eq_sdiff_interior: "the description of the extreme points of a strictly convex set; StrictConvexSpace.extremePoints_closedBall_eq_sphere is its case of a ball"
families: []
requires: [V07, V13, V16.C01, V16.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Strictly convex normed spaces

### Overview

Section 6 of this chapter lists the library on strictly convex and uniformly convex spaces. This section gives the theory behind the class `StrictConvexSpace`. A normed space is strictly convex when its unit sphere contains no segment. In the plane with the Euclidean norm, the unit circle has no segment. With the norm $\max(|x_1|, |x_2|)$, the unit sphere is a square, and its edges are segments. So the Euclidean plane is strictly convex, and the plane with the max norm is not.

The definition has several equivalent forms, and each of them has a use. The first form says that the closed balls are strictly convex sets. The second form says that a combination with positive weights of two distinct points of a closed ball is in the open ball. The third form is the equality case of the triangle inequality: $\|x + y\| = \|x\| + \|y\|$ only when $x$ and $y$ point in the same direction. The fourth form says that each point of the unit sphere is an extreme point of the unit ball.

These forms have geometric consequences. In a strictly convex space, the equality $d(a, b) + d(b, c) = d(a, c)$ holds only for the points $b$ of the segment from $a$ to $c$. So the segment is the only shortest path between two points, and an isometry into a strictly convex space must send segments to segments. This is the reason that such an isometry is affine.

### Definitions

In this section $E$ is a normed space over $\mathbb{R}$, unless the text says otherwise. A set $s \subseteq E$ is *strictly convex* if, for all $x \ne y$ in $s$, the open segment $\{ax + by : a, b > 0,\ a + b = 1\}$ is in the interior of $s$. Two vectors $x, y$ are *in the same ray* if $x = 0$, or $y = 0$, or $y = t x$ for some $t > 0$.

**Definition (strictly convex space).** A normed space $E$ is *strictly convex* if each closed ball $\bar B(0, r) = \{x : \|x\| \le r\}$ with $r > 0$ is a strictly convex set.

::: mathlib
`StrictConvexSpace` · `Mathlib.Analysis.Convex.StrictConvexSpace`

`StrictConvexSpace 𝕜 E` has the scalar field as an argument, a normed field with a partial order, and one field, `StrictConvexSpace.strictConvex_closedBall`, for the balls `Metric.closedBall 0 r` with `0 < r`. Most consequences are stated for `StrictConvexSpace ℝ E`. The class says nothing about the convexity of the norm as a function: the norm is never a strictly convex function, since it is linear on each ray.

<?decl StrictConvexSpace?>
:::

The motivation is the uniqueness of best approximations. In a strictly convex space, a closed convex set has at most one point of smallest norm. If $x \ne y$ both have the smallest norm $r$ in a convex set $K$, then the midpoint is in $K$ and has norm less than $r$ by Lemma 2 below. In the max norm on $\mathbb{R}^2$, the segment from $(1, -1)$ to $(1, 1)$ is a convex set whose points all have norm $1$, so the uniqueness fails.

The interior of the closed ball $\bar B(c, r)$ with $r > 0$ is the open ball $B(c, r)$, and its frontier is the sphere $S(c, r)$. So a closed ball is strictly convex if and only if, for any two distinct points of the ball, the open segment between them is in the open ball. The first properties of the definition are these.

1. The field $\mathbb{R}$ is a strictly convex space: a closed ball is an interval $[-r, r]$, and the open segment between two distinct points of it is in $(-r, r)$.
2. A subspace of a strictly convex space is strictly convex with the restricted norm, since its balls are the traces of the balls of $E$ and the open ball of the subspace is the trace of the open ball.
3. Each inner product space is strictly convex. Example 1 below proves it from the parallelogram law.
4. The spaces $\ell^1$ and $\ell^\infty$ of dimension at least $2$ are not strictly convex. Example 2 gives the segments on their spheres.

### Theorems and proofs

**Proposition 1 (all closed balls).** Let $E$ be a strictly convex space. Then each closed ball $\bar B(c, r)$ is strictly convex, for each center $c$ and each radius $r \in \mathbb{R}$. Conversely, if the closed unit ball $\bar B(0, 1)$ is strictly convex, then $E$ is a strictly convex space.

*Proof.* For $r > 0$, the ball $\bar B(c, r)$ is the translate $c + \bar B(0, r)$, and a translation keeps segments and interiors. For $r = 0$, the ball is a point, and for $r < 0$, it is empty; both sets have no two distinct points. For the converse, $\bar B(0, r) = r \bar B(0, 1)$ for $r > 0$, and the dilation $x \mapsto r x$ is a homeomorphism that keeps segments. $\square$

::: mathlib
`strictConvex_closedBall` · `Mathlib.Analysis.Convex.StrictConvexSpace`

The class field `StrictConvexSpace.strictConvex_closedBall` gives the balls of center `0` and radius `0 < r`. The lemma `strictConvex_closedBall 𝕜 x r` removes both restrictions. The converse is `StrictConvexSpace.of_strictConvex_unitClosedBall`, which needs the technical class `LinearMap.CompatibleSMul E E 𝕜 ℝ` to scale over `ℝ`.

<?decl strictConvex_closedBall?>
:::

The class field `StrictConvexSpace.strictConvex_closedBall` and the constructor `StrictConvexSpace.of_strictConvex_unitClosedBall` are the two halves of Proposition 1.

**Lemma 2 (combinations in the open ball).** Let $E$ be a strictly convex space, let $x \ne y$ be points of $\bar B(z, r)$, and let $a, b > 0$ with $a + b = 1$. Then $ax + by \in B(z, r)$. So the open segment between $x$ and $y$ is in the open ball $B(z, r)$.

*Proof.* Since $x \ne y$ are both in $\bar B(z, r)$, the radius is positive: $r = 0$ would give $x = z = y$. By Proposition 1, the open segment between $x$ and $y$ is in the interior of $\bar B(z, r)$, which is $B(z, r)$. The point $ax + by$ is in this open segment. $\square$

::: mathlib
`combo_mem_ball_of_ne` · `Mathlib.Analysis.Convex.StrictConvexSpace`

The hypotheses are `x ∈ closedBall z r`, `y ∈ closedBall z r`, `x ≠ y`, `0 < a`, `0 < b` and `a + b = 1`, and the result is `a • x + b • y ∈ ball z r`. The form `openSegment_subset_ball_of_ne` states `openSegment ℝ x y ⊆ ball z r`, and `norm_combo_lt_of_ne` is the case `z = 0`, written with norms.

<?decl combo_mem_ball_of_ne?>
:::

The lemma `openSegment_subset_ball_of_ne` is the second sentence of Lemma 2.

**Theorem 3 (equality in the triangle inequality).** Let $E$ be a strictly convex space and $x, y \in E$. Then $\|x + y\| = \|x\| + \|y\|$ if and only if $x$ and $y$ are in the same ray. So $\|x + y\| < \|x\| + \|y\|$ for $x$ and $y$ not in the same ray.

*Proof.* If $x = 0$ or $y = 0$, both sides are clear. If $y = t x$ with $t > 0$, then $\|x + y\| = (1 + t)\|x\| = \|x\| + \|y\|$. This direction holds in every normed space. For the converse, let $x$ and $y$ be nonzero and not in the same ray. Put $s = \|x\| + \|y\| > 0$, $u = x / \|x\|$ and $v = y / \|y\|$. Then $u \ne v$: the equality $u = v$ gives $y = (\|y\| / \|x\|)\, x$, and then $x$ and $y$ are in the same ray. The points $u$ and $v$ are in $\bar B(0, 1)$. With $a = \|x\| / s$ and $b = \|y\| / s$, both positive with $a + b = 1$,
$$a u + b v = \frac{x + y}{s}.$$
Lemma 2 gives $\|(x + y)/s\| < 1$, that is $\|x + y\| < \|x\| + \|y\|$. $\square$

::: mathlib
`sameRay_iff_norm_add` · `Mathlib.Analysis.Convex.StrictConvexSpace`

The statement is `SameRay ℝ x y ↔ ‖x + y‖ = ‖x‖ + ‖y‖` under `StrictConvexSpace ℝ E`. The easy direction is `SameRay.norm_add`, in every normed space. The strict form is `norm_add_lt_of_not_sameRay`, and `not_sameRay_iff_norm_add_lt` is the equivalence of the two strict statements.

<?decl sameRay_iff_norm_add?>
:::

The lemma `norm_add_lt_of_not_sameRay` is the second sentence of Theorem 3. The converse of Theorem 3 also holds: if equality in the triangle inequality forces the same ray for unit vectors, then $E$ is strictly convex. This is `StrictConvexSpace.of_norm_add`, which Section 6 of this chapter states. So Theorem 3 is a characterization of strict convexity.

**Proposition 4 (points between two points).** Let $E$ be a strictly convex space and $a, b, c \in E$. Then $d(a, b) + d(b, c) = d(a, c)$ if and only if $b$ is on the closed segment from $a$ to $c$.

*Proof.* Put $x = b - a$ and $y = c - b$, so that $x + y = c - a$. The equation says $\|x\| + \|y\| = \|x + y\|$, and by Theorem 3 it is equivalent to the same ray for $x$ and $y$. If $x = 0$, then $b = a$; if $y = 0$, then $b = c$. If $y = t x$ with $t > 0$, then $c - a = (1 + t) x$ and $b = a + \frac{1}{1 + t}(c - a)$ is on the segment. Conversely, if $b = a + s(c - a)$ with $0 \le s \le 1$, then $x = s(c - a)$ and $y = (1 - s)(c - a)$ are in the same ray. $\square$

::: mathlib
`dist_add_dist_eq_iff` · `Mathlib.Analysis.Convex.StrictConvexBetween`

The points live in a metric space `P` with `NormedAddTorsor V P`, so the result applies to affine spaces as well as to `V` itself. The segment is the relation `Wbtw ℝ a b c` of affine geometry, and `dist_lt_dist_add_dist_iff` is the strict form with `Wbtw` negated.

<?decl dist_add_dist_eq_iff?>
:::

Proposition 4 is the main step of the theorem that an isometry $f$ from a real normed space into a strictly convex space is affine. The midpoint $m$ of $p$ and $q$ is the only point with $d(p, m) = d(m, q) = \tfrac12 d(p, q)$, by Proposition 4. An isometry keeps these distances, so $f(m)$ is the midpoint of $f(p)$ and $f(q)$. A continuous map that keeps midpoints is affine. Section 6 of this chapter states this result as `Isometry.affineIsometryOfStrictConvexSpace`.

The last results describe the extreme points. A point $x$ of a set $S$ is *extreme* if $x \in (y, z)$ with $y, z \in S$ forces $y = z = x$, where $(y, z)$ is the open segment.

**Lemma 5 (interior points are not extreme).** Let $E$ be a real topological vector space with $E \ne \{0\}$, and let $S \subseteq E$. Then no interior point of $S$ is an extreme point of $S$. In particular, in a normed space $E \ne \{0\}$, each extreme point of $\bar B(c, r)$ is on the sphere $S(c, r)$.

*Proof.* Let $x$ be an interior point of $S$ and choose $v \ne 0$ in $E$. The map $t \mapsto x + t v$ is continuous, so $x + t v \in S$ for $|t| \le \varepsilon$, for some $\varepsilon > 0$. Then $x$ is the midpoint of $y = x + \varepsilon v$ and $z = x - \varepsilon v$, both in $S$, and $y \ne x$. So $x$ is not extreme. For the ball: the open ball $B(c, r)$ is open and is in $\bar B(c, r)$, so its points are interior points. An extreme point is in $\bar B(c, r)$ and not in $B(c, r)$, so it is on the sphere. $\square$

::: mathlib
`disjoint_interior_extremePoints` · `Mathlib.Analysis.Convex.Strict.Extreme`

The statement is `Disjoint (interior S) (Set.extremePoints ℝ S)` in a real topological vector space with `Nontrivial E`. The case of a ball is `extremePoints_closedBall_subset_sphere`, which holds in each nontrivial real normed space, strictly convex or not.

<?decl disjoint_interior_extremePoints?>
:::

The lemma `extremePoints_closedBall_subset_sphere` is the second sentence of Lemma 5.

**Theorem 6 (extreme points of a strictly convex set).** Let $C$ be a strictly convex set. Then each point of $C$ that is not an interior point is extreme. If $C$ is a subset of a real normed space $E \ne \{0\}$, then the set of extreme points of $C$ is $C \setminus \operatorname{int} C$.

*Proof.* Let $x \in C \setminus \operatorname{int} C$, and let $y, z \in C$ with $x \in (y, z)$. If $y \ne z$, then strict convexity puts the open segment $(y, z)$ in $\operatorname{int} C$, so $x \in \operatorname{int} C$, which is false. So $y = z$, and then the open segment $(y, y)$ is $\{y\}$, so $x = y = z$. This shows that $x$ is extreme. For the equality, Lemma 5 gives the reverse inclusion: an extreme point is in $C$ and is not interior. $\square$

::: mathlib
`StrictConvex.extremePoints_eq_sdiff_interior` · `Mathlib.Analysis.Convex.Strict.Extreme`

The statement is `Set.extremePoints ℝ S = S \ interior S` for `StrictConvex ℝ S` in a nontrivial real normed space. The first sentence of Theorem 6 is `StrictConvex.sdiff_interior_subset_extremePoints`, which needs only a module with a topology over an ordered semiring.

<?decl StrictConvex.extremePoints_eq_sdiff_interior?>
:::

The lemma `StrictConvex.sdiff_interior_subset_extremePoints` is the first sentence of Theorem 6. For a closed ball of a strictly convex space, Proposition 1 and Theorem 6 give the set of extreme points $\bar B(c, r) \setminus B(c, r) = S(c, r)$. This is `StrictConvexSpace.extremePoints_closedBall_eq_sphere`, which Section 6 of this chapter states. It is the fourth form of strict convexity of the overview.

### Examples

**Example 1 (inner product spaces).** Let $E$ be a real inner product space. For $a + b = 1$, expand $\|a x + b y\|^2$ and replace $2\langle x, y \rangle$ by $\|x\|^2 + \|y\|^2 - \|x - y\|^2$. This gives
$$\|a x + b y\|^2 = a\|x\|^2 + b\|y\|^2 - ab\,\|x - y\|^2.$$
If $\|x\|, \|y\| \le r$, $x \ne y$ and $a, b > 0$, the right side is less than $r^2$. So the open segment between two distinct points of $\bar B(0, r)$ is in $B(0, r)$, which is the interior of $\bar B(0, r)$. So $E$ is strictly convex. For $x = (1, 0)$, $y = (0, 1)$ in $\mathbb{R}^2$ and $a = b = \tfrac12$, the formula gives $\tfrac12 + \tfrac12 - \tfrac14 \cdot 2 = \tfrac12$, and indeed $\|(\tfrac12, \tfrac12)\|^2 = \tfrac12$.

**Example 2 (the max norm and the sum norm).** On $\mathbb{R}^2$ with $\|x\|_\infty = \max(|x_1|, |x_2|)$, take $x = (1, 1)$ and $y = (1, -1)$. Then $\|x + y\|_\infty = \|(2, 0)\|_\infty = 2 = \|x\|_\infty + \|y\|_\infty$, and $x$ and $y$ are not in the same ray. So Theorem 3 fails, and the space is not strictly convex. With $\|x\|_1 = |x_1| + |x_2|$, take $x = (1, 0)$ and $y = (0, 1)$: then $\|x + y\|_1 = 2$. The unit ball of $\|\cdot\|_\infty$ is the square $[-1, 1]^2$. Its extreme points are the four corners $(\pm 1, \pm 1)$, and the point $(1, 0)$ of the sphere is the midpoint of $(1, 1)$ and $(1, -1)$. So the conclusion of Theorem 6 fails for this ball.

**Example 3 (shortest paths).** In the Euclidean plane, let $a = (0, 0)$, $c = (2, 0)$ and $b = (1, 1)$. Then $d(a, b) + d(b, c) = 2\sqrt2 > 2 = d(a, c)$, as Proposition 4 says for a point off the segment. With the max norm, the same points give $d(a, b) = d(b, c) = 1$ and $d(a, b) + d(b, c) = 2 = d(a, c)$, although $b$ is not on the segment. So the path from $a$ to $b$ to $c$ is a second shortest path, and Proposition 4 needs strict convexity.

### The library around it

The constructors of the class besides `StrictConvexSpace.of_strictConvex_unitClosedBall` are `StrictConvexSpace.of_norm_combo_lt_one`, `StrictConvexSpace.of_norm_add_ne_two` and `StrictConvexSpace.of_norm_add`. The instance `Real.instStrictConvexSpace` covers `ℝ`, and `UniformConvexSpace.toStrictConvexSpace` covers the uniformly convex spaces, so each inner product space is strictly convex by the instance `InnerProductSpace.toUniformConvexSpace`. The interior of a closed ball is `interior_closedBall`, which the proofs of Lemma 2 and Theorem 6 use. The membership lemma for extreme points is `mem_extremePoints`. The underlying function of the affine isometry of Section 6 is described by `Isometry.coe_affineIsometryOfStrictConvexSpace`.

### Exercises

1. (A) Show that a closed convex set in a strictly convex space has at most one point of smallest norm.
2. (A) Let $E$ be strictly convex and $\|x\| = \|y\| = 1$ with $\|x + y\| = 2$. Show that $x = y$ with Theorem 3.
3. (A) Find all extreme points of the closed unit ball of $\mathbb{R}^2$ with the norm $\|\cdot\|_1$.
4. (B) Show that $\mathbb{R}^2$ with the norm $(|x_1|^4 + |x_2|^4)^{1/4}$ is strictly convex. Use the strict convexity of $t \mapsto |t|^4$.
5. (B) Let $E$ be a strictly convex space and let $f : E \to E$ be a map with $\|f(x) - f(y)\| = \|x - y\|$ and $f(0) = 0$. Show that $f(\tfrac12 x) = \tfrac12 f(x)$ for each $x$, with Proposition 4.
6. (B) Show that the space $C[0, 1]$ of continuous functions with the sup norm is not strictly convex, with two functions $f \ne g$ of norm $1$ and $\|f + g\| = 2$.
7. (C) Let $E$ be a strictly convex space and let $K \subseteq E$ be a compact set with at least two points. Show that the points of $K$ at the largest distance from a fixed point $p$ are extreme points of the closed convex hull of $K$.

### Notes and history

Strict convexity is a property of the norm, not of the vector space: $\mathbb{R}^2$ has strictly convex norms and norms that are not strictly convex. Each finite dimensional space and each separable Banach space has an equivalent strictly convex norm, a result of the theory of renormings. The theorem that an isometry into a strictly convex space is affine is a relative of the theorem of Mazur and Ulam, which treats surjective isometries between arbitrary real normed spaces.

### Reference

<?reference?>
