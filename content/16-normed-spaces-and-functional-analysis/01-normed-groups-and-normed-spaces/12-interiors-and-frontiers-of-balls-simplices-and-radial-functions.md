---
title: Interiors and frontiers of balls, simplices and radial functions
kind: theory
modules:
  - Mathlib.Analysis.Normed.Module.RCLike.Real
  - Mathlib.Analysis.Normed.Affine.AddTorsorBases
  - Mathlib.Analysis.Normed.Group.RadialFunction
explains:
  E2: [interior_closedBall, interior_closedBall', frontier_ball, frontier_closedBall, frontier_closedBall', interior_sphere, interior_sphere', frontier_sphere, frontier_sphere', continuous_barycentric_coord, isOpenMap_barycentric_coord, IsOpen.exists_subset_affineIndependent_span_eq_top, interior_convexHull_nonempty_iff_affineSpan_eq_top, Function.IsRadial, Function.radialPart]
  E1: auto
lower:
  interior_closedBall: "part 1 of the proposition on balls, the companion of closure_ball of Section 2 for a seminormed real space and a radius r different from 0"
  interior_closedBall': "the form of interior_closedBall for a nontrivial normed real space, with no condition on the radius"
  frontier_ball: "a direct consequence of closure_ball and of the openness of a ball: closure minus interior"
  frontier_closedBall: "a direct consequence of interior_closedBall and of the closedness of a closed ball"
  frontier_closedBall': "the form of frontier_closedBall for a nontrivial normed real space, with no condition on the radius"
  interior_sphere: "a direct consequence of interior_closedBall: a sphere is in the closed ball and disjoint from the open ball"
  interior_sphere': "the form of interior_sphere for a nontrivial normed real space, with no condition on the radius"
  frontier_sphere: "a direct consequence of interior_sphere and of the closedness of a sphere"
  frontier_sphere': "the form of frontier_sphere for a nontrivial normed real space, with no condition on the radius"
  continuous_barycentric_coord: "an instance of the continuity of affine maps in finite dimension, AffineMap.continuous_of_finiteDimensional"
  isOpenMap_barycentric_coord: "an instance of the openness of surjective linear maps in finite dimension, LinearMap.isOpenMap_of_finiteDimensional"
  IsOpen.exists_subset_affineIndependent_span_eq_top: "a step to IsOpen.affineSpan_eq_top and to the criterion for a convex hull with a nonempty interior"
  interior_convexHull_nonempty_iff_affineSpan_eq_top: "the form for a convex hull of Convex.interior_nonempty_iff_affineSpan_eq_top, proved with AffineBasis.interior_convexHull"
  Function.IsRadial: "a short predicate: a function that factors through the norm; the examples are Function.isRadial_norm and Function.isRadial_norm_sq"
  Function.radialPart: "a choice of the profile of a function, useful only for a radial function by Function.IsRadial.radialPart_norm"
families: []
requires: [V07, V13]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Interiors and frontiers of balls, simplices and radial functions

### Overview

Section 2 proved that in a real normed space the closure of an open ball $B(x, r)$ is the closed ball $\bar B(x, r)$, for $r \ne 0$. The proof in a normed space uses the segments from the center: each point at distance $r$ from $x$ is the limit of points on the segment to $x$. This section uses the same segments for the companion facts. The interior of a closed ball is the open ball, the frontier of a ball and of a closed ball is the sphere, and a sphere has an empty interior.

The second part of the section treats simplices. An affine basis $b$ of a real space of finite dimension gives barycentric coordinates, and the convex hull of the points of $b$ is a simplex. The barycentric coordinates are continuous and open maps. A nonempty open set contains an affine basis, and the convex hull of a set $s$ has a nonempty interior if and only if the affine span of $s$ is the full space.

The last part defines the radial functions: the functions whose value at $x$ depends only on $\|x\|$. They are the functions of the form $x \mapsto g(\|x\|)$, and Mathlib gives a choice of the function $g$.

### Definitions

Let $E$ be a seminormed space over $\mathbb{R}$, let $x \in E$ and $r \in \mathbb{R}$. The open ball is $B(x, r) = \{y : \|y - x\| < r\}$, the closed ball is $\bar B(x, r) = \{y : \|y - x\| \le r\}$, and the sphere is $\{y : \|y - x\| = r\}$. In Mathlib these are `Metric.ball x r`, `Metric.closedBall x r` and `Metric.sphere x r`. For a set $s$ in a topological space, the interior of $s$ is the largest open set in $s$, and the frontier of $s$ is the closure of $s$ minus the interior of $s$. In Mathlib these are `interior s` and `frontier s`.

For a negative radius the three sets are empty. For $r = 0$ the open ball is empty, the closed ball is the closure of $\{x\}$ and it is equal to the sphere. In a normed space, `Metric.closedBall_zero` and `Metric.sphere_zero` say that both are $\{x\}$. This is why the results below have two forms: a form for a seminormed space with the hypothesis $r \ne 0$, and a form with a prime for a normed space $E \ne \{0\}$ and any $r$.

Let $V$ be a real vector space of finite dimension and $b = (b_i)_{i \in \iota}$ an affine basis of $V$, as in Volume 7. Each point $y$ has a unique expression $y = \sum_i \lambda_i b_i$ with $\sum_i \lambda_i = 1$. The number $\lambda_i$ is the barycentric coordinate of index $i$ of $y$. The map $y \mapsto \lambda_i$ is an affine map $V \to \mathbb{R}$, `AffineBasis.coord b i` in Mathlib, with value $1$ at $b_i$ and $0$ at the other points of the basis. The convex hull of the points $b_i$ is the simplex of the basis. It is the set of points with $\lambda_i \ge 0$ for all $i$ (`AffineBasis.convexHull_eq_nonneg_coord`).

**Definition (Radial function).** Let $E$ be a type with a norm and $F$ a type. A function $f : E \to F$ is *radial* when $\|x\| = \|y\|$ implies $f(x) = f(y)$, for all $x, y \in E$.

Equivalently, $f$ factors through the norm: $f(x) = g(\|x\|)$ for some $g : \mathbb{R} \to F$.

::: mathlib
`Function.IsRadial` · `Mathlib.Analysis.Normed.Group.RadialFunction`

`Function.IsRadial f` needs only `[Norm E]`, and it is defined as `f.FactorsThrough (‖·‖ : E → ℝ)`. The lemma `Function.isRadial_def` restates it as `∀ {x y}, ‖x‖ = ‖y‖ → f x = f y`. The norm and its square are radial: `Function.isRadial_norm` and `Function.isRadial_norm_sq`.

<?decl Function.IsRadial?>
:::

**Definition (Radial part).** Let $F$ be a nonempty type and $f : E \to F$. The *radial part* of $f$ is the function $g : \mathbb{R} \to F$ such that $g(t) = f(y)$ for a chosen $y$ with $\|y\| = t$ when $t$ is a value of the norm, and $g(t)$ is a fixed element of $F$ at the other real numbers.

The definition is useful only for a radial function $f$. Then the choice of $y$ has no effect, and $g(\|x\|) = f(x)$ for all $x$. For a function that is not radial, the value $g(t)$ depends on the choice, which Lean does not control.

::: mathlib
`Function.radialPart` · `Mathlib.Analysis.Normed.Group.RadialFunction`

`Function.radialPart f : ℝ → F` needs `[Nonempty F]`. It is `Function.extend (‖·‖ : E → ℝ) f` with a constant value off the range of the norm. The main lemma is `Function.IsRadial.radialPart_norm`: for a radial `f`, `f.radialPart ‖x‖ = f x`.

<?decl Function.radialPart?>
:::

### Theorems and proofs

In Propositions 1 to 3, $E$ is a seminormed space over $\mathbb{R}$, $x \in E$ and $r \in \mathbb{R}$.

**Proposition 1 (Interior of a closed ball).** If $r \ne 0$, the interior of $\bar B(x, r)$ is $B(x, r)$. If $E$ is a normed space and $E \ne \{0\}$, this is true for all $r$.

*Proof.* If $r < 0$, both sets are empty. Let $r > 0$. The open ball is open and it is in the closed ball, so it is in the interior. Conversely, let $y$ be in the interior and assume $\|y - x\| = r$. For $c > 1$ put $y_c = x + c(y - x)$. Then $\|y_c - y\| = (c - 1) r$, so $y_c \to y$ as $c \to 1$, and $y_c$ is in the closed ball for $c$ near $1$. But $\|y_c - x\| = c r > r$, a contradiction. So $\|y - x\| < r$. In the second statement, let $r = 0$. The closed ball is $\{x\}$, and the open ball is empty. A point $\{x\}$ is not open in a normed space $E \ne \{0\}$: for $v \ne 0$, the points $x + t v$ with $t > 0$ tend to $x$ and are not equal to $x$. So the interior of $\{x\}$ is empty. $\square$

::: mathlib
`interior_closedBall` · `Mathlib.Analysis.Normed.Module.RCLike.Real`

`interior_closedBall x hr : interior (closedBall x r) = ball x r` takes `hr : r ≠ 0` in a `SeminormedAddCommGroup` with `NormedSpace ℝ E`. The form `interior_closedBall' x r` takes no hypothesis on `r`, but it needs a `NormedAddCommGroup` and `[Nontrivial E]`.

<?decl interior_closedBall?>
:::

**Proposition 2 (Frontiers of balls).** If $r \ne 0$, the frontier of $B(x, r)$ and the frontier of $\bar B(x, r)$ are the sphere $\{y : \|y - x\| = r\}$. If $E$ is a normed space and $E \ne \{0\}$, the second statement is true for all $r$.

*Proof.* The frontier of a set is its closure minus its interior. The closure of $B(x, r)$ is $\bar B(x, r)$ by `closure_ball` of Section 2, and the interior of the open set $B(x, r)$ is $B(x, r)$. The closed ball is closed, and its interior is $B(x, r)$ by Proposition 1. In both cases the frontier is $\bar B(x, r) \setminus B(x, r)$, the sphere. $\square$

::: mathlib
`frontier_ball` · `Mathlib.Analysis.Normed.Module.RCLike.Real`

`frontier_ball x hr : frontier (ball x r) = sphere x r` and `frontier_closedBall x hr : frontier (closedBall x r) = sphere x r` take `hr : r ≠ 0`. The form `frontier_closedBall'` drops the hypothesis for a nontrivial normed space. There is no primed form for the open ball: for $r = 0$ the open ball is empty, with an empty frontier, and the sphere is $\{x\}$.

<?decl frontier_ball?>
:::

**Proposition 3 (Spheres).** If $r \ne 0$, the sphere $S = \{y : \|y - x\| = r\}$ has an empty interior, and its frontier is $S$. If $E$ is a normed space and $E \ne \{0\}$, this is true for all $r$.

*Proof.* The sphere is in $\bar B(x, r)$, so its interior is in the interior of $\bar B(x, r)$, which is $B(x, r)$ by Proposition 1. The interior of $S$ is also in $S$, and $S$ is disjoint from $B(x, r)$. So the interior of $S$ is empty. The sphere is closed, because the map $y \mapsto \|y - x\|$ is continuous. So its frontier is $S$ minus the empty set. $\square$

::: mathlib
`interior_sphere` · `Mathlib.Analysis.Normed.Module.RCLike.Real`

`interior_sphere x hr : interior (sphere x r) = ∅` and `frontier_sphere x hr : frontier (sphere x r) = sphere x r` take `hr : r ≠ 0`. The primed forms `interior_sphere'` and `frontier_sphere'` need `[Nontrivial E]` in a `NormedAddCommGroup`, and no hypothesis on `r`.

<?decl interior_sphere?>
:::

In Propositions 4 and 5 and in the Corollary, $V$ is a real normed space of finite dimension.

**Proposition 4 (Barycentric coordinates).** Let $b$ be an affine basis of $V$ and $i$ an index. The barycentric coordinate $\lambda_i : V \to \mathbb{R}$ is continuous. If the basis has at least two points, $\lambda_i$ is an open map.

*Proof.* The map $\lambda_i$ is affine, and an affine map on a space of finite dimension is continuous, by the continuity of linear maps in finite dimension of Chapter 3. If the basis has a second point $b_j$, then $\lambda_i(b_i) = 1$ and $\lambda_i(b_j) = 0$, so $\lambda_i$ is not constant and its linear part $\ell : V \to \mathbb{R}$ is not zero. A nonzero linear map to $\mathbb{R}$ is surjective, and a surjective linear map between spaces of finite dimension is open (Chapter 3). The map $\lambda_i$ is $\ell$ followed by a translation, so it is open. $\square$

::: mathlib
`continuous_barycentric_coord` · `Mathlib.Analysis.Normed.Affine.AddTorsorBases`

`continuous_barycentric_coord b i : Continuous (b.coord i)` takes `[FiniteDimensional 𝕜 E]` over a `NontriviallyNormedField 𝕜` with `[CompleteSpace 𝕜]`. The proof is `AffineMap.continuous_of_finiteDimensional`. The companion `isOpenMap_barycentric_coord b i : IsOpenMap (b.coord i)` takes `[Nontrivial ι]` and uses `LinearMap.isOpenMap_of_finiteDimensional`.

<?decl continuous_barycentric_coord?>
:::

The interior of the simplex of a basis follows. The simplex is the intersection of the sets $\{\lambda_i \ge 0\}$. Since the index set is finite, its interior is the intersection of the interiors. Since $\lambda_i$ is continuous and open, the interior of $\{\lambda_i \ge 0\}$ is $\{\lambda_i > 0\}$. So the interior of the simplex is the set of points with $\lambda_i > 0$ for all $i$. This is `AffineBasis.interior_convexHull` of Section 9. In particular, the centroid, with all $\lambda_i = 1/n$ for a basis of $n$ points, is in the interior.

**Proposition 5 (Open sets contain affine bases).** Let $u$ be a nonempty open set in $V$. Then $u$ contains an affinely independent set $s$ whose affine span is $V$.

*Proof.* Let $q \in u$ and $\varepsilon > 0$ with $\bar B(q, \varepsilon) \subseteq u$. The set $\{q\}$ is affinely independent, so it extends to an affinely independent set $t$ with affine span $V$ (Volume 7). For each $p \in t$ with $p \ne q$, replace $p$ by the point $p' = q + \frac{\varepsilon}{\|p - q\|}(p - q)$ on the line from $q$ to $p$, at distance $\varepsilon$ from $q$. The new vectors $p' - q$ are nonzero multiples of the vectors $p - q$. So the new set is affinely independent with the same affine span $V$. All its points are in $\bar B(q, \varepsilon) \subseteq u$. $\square$

::: mathlib
`IsOpen.exists_subset_affineIndependent_span_eq_top` · `Mathlib.Analysis.Normed.Affine.AddTorsorBases`

The statement is `∃ s ⊆ u, AffineIndependent ℝ ((↑) : s → P) ∧ affineSpan ℝ s = ⊤`, for an open `u` in a real normed torsor `P`. It needs no finite dimension: the extension of `t` uses a basis of any dimension. The general form `IsOpen.exists_between_affineIndependent_span_eq_top` extends a given affinely independent `s ⊆ u`. The consequence `IsOpen.affineSpan_eq_top` states that the affine span of a nonempty open set is `⊤`.

<?decl IsOpen.exists_subset_affineIndependent_span_eq_top?>
:::

**Corollary 6 (Convex hulls with a nonempty interior).** Let $s \subseteq V$. The convex hull of $s$ has a nonempty interior if and only if the affine span of $s$ is $V$.

*Proof.* Assume that the interior $W$ of the convex hull is nonempty. The affine span of the open set $W$ is $V$ by Proposition 5. The set $W$ is in the convex hull of $s$, and the convex hull has the same affine span as $s$. So the affine span of $s$ is $V$. Conversely, if the affine span of $s$ is $V$, then $s$ contains an affine basis $b$ of $V$ (Volume 7). The centroid of $b$ is in the interior of the simplex of $b$, and this simplex is in the convex hull of $s$. $\square$

::: mathlib
`interior_convexHull_nonempty_iff_affineSpan_eq_top` · `Mathlib.Analysis.Normed.Affine.AddTorsorBases`

The statement is `(interior (convexHull ℝ s)).Nonempty ↔ affineSpan ℝ s = ⊤` with `[FiniteDimensional ℝ V]`. The forward direction is `affineSpan_eq_top_of_nonempty_interior`, true in any dimension. The basis in `s` comes from `AffineBasis.exists_affine_subbasis`, and the centroid from `AffineBasis.centroid_mem_interior_convexHull`. For a convex set `s`, `Convex.interior_nonempty_iff_affineSpan_eq_top` gives the same criterion for `interior s`.

<?decl interior_convexHull_nonempty_iff_affineSpan_eq_top?>
:::

**Proposition 7 (Radial functions).** Let $E$ be a seminormed group, $F$ a nonempty type and $f : E \to F$ a radial function, with radial part $g$. Then:

1. $f(x) = g(\|x\|)$ for all $x \in E$;
2. $f(-x) = f(x)$ for all $x$, so $f$ is even;
3. $f \circ \phi = f$ for each isometry $\phi : E \to E$ with $\phi(0) = 0$.

*Proof.* For part 1, $g(\|x\|) = f(y)$ for a point $y$ with $\|y\| = \|x\|$, and $f(y) = f(x)$ because $f$ is radial. Part 2 follows from $\|-x\| = \|x\|$. For part 3, $\|\phi(x)\| = \|\phi(x) - \phi(0)\| = \|x - 0\| = \|x\|$, so $f(\phi(x)) = f(x)$. $\square$

The lemmas are `Function.IsRadial.radialPart_norm`, `Function.IsRadial.even` and `Function.IsRadial.comp_isometry`. Conversely, each function $x \mapsto h(\|x\|)$ is radial, so the radial functions are exactly the functions of the norm.

### Examples


**Example (The real line).** In $\mathbb{R}$, the closed ball $\bar B(x, r)$ with $r > 0$ is the interval $[x - r, x + r]$. Its interior is $(x - r, x + r)$ and its frontier is the sphere $\{x - r, x + r\}$, a set of two points. The sphere has an empty interior. For $r = 0$ the closed ball is $\{x\}$, with an empty interior, as the primed form of Proposition 1 states.

**Counterexample (A zero seminorm).** Let $E \ne \{0\}$ be a real space with the zero seminorm. The sphere $\{y : \|y - x\| = 0\}$ is the full space, so its interior is not empty. The hypothesis $r \ne 0$ of the seminormed form of Proposition 3 is necessary.

**Counterexample (The zero space).** Let $E = \{0\}$. The closed ball $\bar B(0, 0) = \{0\}$ is the full space, so it is open and equal to its interior. The open ball $B(0, 0)$ is empty. So the interior of the closed ball is not the open ball, and the hypothesis $E \ne \{0\}$ of the primed forms is necessary.

**Example (The standard triangle).** In $\mathbb{R}^2$, let $b_0 = (0, 0)$, $b_1 = (1, 0)$ and $b_2 = (0, 1)$. A point $(s, t)$ has the barycentric coordinates $\lambda_0 = 1 - s - t$, $\lambda_1 = s$ and $\lambda_2 = t$. The simplex is the closed triangle $\{s \ge 0, t \ge 0, s + t \le 1\}$, and its interior is the open triangle $\{s > 0, t > 0, s + t < 1\}$. The centroid $(1/3, 1/3)$ is in the interior.

**Example (A segment in the plane).** Let $s = \{(0, 0), (1, 0)\}$ in $\mathbb{R}^2$. The convex hull of $s$ is a segment, and its interior in $\mathbb{R}^2$ is empty. By Corollary 6 the affine span of $s$ is not $\mathbb{R}^2$: it is the line $t = 0$.

**Example (Radial functions).** On a real normed space, $f(x) = e^{-\|x\|^2}$ is radial, with radial part $g(t) = e^{-t^2}$ on $[0, \infty)$. On $\mathbb{R}^2$ with the norm $\|\cdot\|_\infty$, the function $f(a, b) = \max(|a|, |b|)$ is radial, but the function $f(a, b) = |a|$ is not: $f(1, 0) = 1$ and $f(0, 1) = 0$, but both points have norm $1$.

### The library around it

- `interior_closedBall'`: the form of Proposition 1 for a nontrivial normed space and any radius.
- `frontier_closedBall`: the frontier of a closed ball of radius $r \ne 0$ is the sphere.
- `frontier_closedBall'`: the frontier of a closed ball in a nontrivial normed space is the sphere, for any radius.
- `interior_sphere'`: a sphere in a nontrivial normed space has an empty interior, for any radius.
- `frontier_sphere`: the frontier of a sphere of radius $r \ne 0$ is the sphere.
- `frontier_sphere'`: the frontier of a sphere in a nontrivial normed space is the sphere, for any radius.
- `isOpenMap_barycentric_coord`: a barycentric coordinate of a basis with at least two points is an open map.
- `AffineBasis.interior_convexHull`: the interior of a simplex is the set of points with positive barycentric coordinates.
- `IsOpen.affineSpan_eq_top`: the affine span of a nonempty open set is the full space.
- `Convex.interior_nonempty_iff_affineSpan_eq_top`: a convex set has a nonempty interior if and only if its affine span is the full space.
- `Function.IsRadial.comp_isometry`: a radial function is invariant under the isometries that fix $0$.

The facts on the geometry of balls, the rays and the connectedness of spheres are in Section 8.

### Exercises

1. (A) In $\mathbb{R}^2$ with the norm $\|\cdot\|_1$, describe the closed ball $\bar B(0, 1)$, its interior and its frontier.
2. (A) Let $b$ be an affine basis of $\mathbb{R}$ with the two points $0$ and $1$. Compute the barycentric coordinates of a point $t$, and show directly that they are continuous and open.
3. (B) In a discrete metric space with at least two points, find a ball whose closure is not the closed ball with the same center and radius. Explain which step of the proof of Proposition 1 fails.
4. (B) Show that a sphere of radius $r > 0$ in a real normed space $E \ne \{0\}$ is not open, and deduce that it is not equal to an open ball.
5. (B) Let $f : \mathbb{R}^n \to \mathbb{R}$ be radial for the Euclidean norm and continuous. Show that its radial part is continuous on $[0, \infty)$.
6. (C) Let $K \subseteq \mathbb{R}^n$ be a convex set with a nonempty interior, let $p$ be in the interior and $q$ in the closure of $K$. Show that each point of the open segment from $p$ to $q$ is in the interior of $K$.
7. (C) Show that an open set $u \ne \emptyset$ in $\mathbb{R}^n$ contains a simplex with a nonempty interior.

### Notes and history

The facts on balls are true in every normed space over $\mathbb{R}$ or $\mathbb{C}$, and they fail in a general metric space. This difference is one reason to work with segments in a normed space. The criterion of Corollary 6 is the base of the relative interior of a convex set, the interior in its affine span, which is a central tool of convex analysis. Radial functions appear in the theory of the Fourier transform and in the study of the Laplacian.

### Reference

<?reference?>
