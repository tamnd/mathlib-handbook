---
title: Tangent spheres, poles and polars
kind: theory
modules:
  - Mathlib.Geometry.Euclidean.Sphere.Tangent
  - Mathlib.Geometry.Euclidean.Sphere.PolePolar
explains:
  E3: [EuclideanGeometry.Sphere.mem_polar_iff_mem_polar]
  E2: [EuclideanGeometry.Sphere.polar, EuclideanGeometry.Sphere.pole, EuclideanGeometry.Sphere.tangentSet, EuclideanGeometry.Sphere.tangentsFrom, EuclideanGeometry.Sphere.commonTangents, EuclideanGeometry.Sphere.commonIntTangents, EuclideanGeometry.Sphere.commonExtTangents, EuclideanGeometry.Sphere.IsExtTangentAt, EuclideanGeometry.Sphere.IsIntTangentAt, EuclideanGeometry.Sphere.IsExtTangent, EuclideanGeometry.Sphere.IsIntTangent]
  E1: auto
lower:
  EuclideanGeometry.Sphere.polar: "a definition used to state La Hire's theorem, EuclideanGeometry.Sphere.mem_polar_iff_mem_polar, which has the full treatment"
  EuclideanGeometry.Sphere.pole: "the inverse construction of EuclideanGeometry.Sphere.polar, with the one lemma pole_polar"
  EuclideanGeometry.Sphere.tangentSet: "the image of the sphere under EuclideanGeometry.Sphere.orthRadius, a set of tangent hyperplanes used only to define the other tangent sets"
  EuclideanGeometry.Sphere.tangentsFrom: "the tangent hyperplanes through a point, described by the polar in tangentsFrom_eq_image_orthRadius_inter_polar"
  EuclideanGeometry.Sphere.commonTangents: "the intersection of two tangent sets, with only basic membership lemmas"
  EuclideanGeometry.Sphere.commonIntTangents: "the common tangents that meet the segment of the centres, a filter of commonTangents with basic lemmas"
  EuclideanGeometry.Sphere.commonExtTangents: "the common tangents that miss the open segment of the centres, a filter of commonTangents with basic lemmas"
  EuclideanGeometry.Sphere.IsExtTangentAt: "a structure of three fields for spheres that touch from outside, characterized by isExtTangent_iff_dist_center"
  EuclideanGeometry.Sphere.IsIntTangentAt: "a structure of three fields for spheres that touch from inside, characterized by isIntTangent_iff_dist_center"
  EuclideanGeometry.Sphere.IsExtTangent: "the existential form of EuclideanGeometry.Sphere.IsExtTangentAt"
  EuclideanGeometry.Sphere.IsIntTangent: "the existential form of EuclideanGeometry.Sphere.IsIntTangentAt"
families: []
requires: [V07, V13, V16.C06, V16.C07, V22.C01, V22.C02, V22.C03]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Tangent spheres, poles and polars

### Overview

Section 1 defined the hyperplane $T_p$ orthogonal to the radius at a point $p$, and the tangency of an affine subspace to a sphere at a point. This section continues that study in three directions. First, it collects the tangent hyperplanes of a sphere into sets: all tangent hyperplanes, the tangent hyperplanes through a given point, and the common tangent hyperplanes of two spheres. Second, it defines when two spheres touch each other, from outside or from inside, and finds the distance of the centres. Third, it defines the polar of a point and the pole of a hyperplane, and proves the main theorem of the section, the theorem of La Hire: $p$ is on the polar of $q$ if and only if $q$ is on the polar of $p$.

The polar connects the other two subjects. For a point $p$ outside a sphere, the tangent hyperplanes through $p$ touch the sphere exactly at the points of the polar of $p$. In the plane, this gives the classical construction of the two tangents from an outside point.

The section works in a Euclidean affine space $P$ over a real inner product space $V$, as in Section 1. The sphere is $s = S(c, r)$, the vector from $q$ to $p$ is $p - q$, and $T_p = \{x \in P : \langle x - p, p - c\rangle = 0\}$. Note that $T_c = P$, because the radius vector $c - c$ is zero. The inversion $\iota$ with centre $c$ and radius $r$ is the map of Section 2.

### Definitions

**Definition (Tangent set, tangents from a point).** The *tangent set* of $s$ is the set of the affine subspaces $T_q$ with $q \in s$. For $p \in P$, the set of the *tangents from* $p$ is the set of the $T_q$ with $q \in s$ and $p \in T_q$.

A member of the tangent set is a maximal tangent space: by Section 1, each affine subspace tangent to $s$ at $q$ is inside $T_q$. When $r > 0$ and $\dim V \ge 1$, the members are the tangent hyperplanes, and in the plane they are the tangent lines. The set of tangents from $p$ is empty when $p$ is inside the sphere, and it is $\{T_p\}$ when $p \in s$.

**Definition (Common tangents).** Let $s_1 = S(c_1, r_1)$ and $s_2 = S(c_2, r_2)$. The *common tangents* of $s_1$ and $s_2$ are the affine subspaces in the tangent sets of both spheres. A common tangent $A$ is *internal* if some point of $A$ is weakly between $c_1$ and $c_2$. It is *external* if no point of $A$ is strictly between $c_1$ and $c_2$.

An internal common tangent passes between the two centres, and an external one does not cross the open segment between them. The two conditions are not exclusive: a common tangent that contains $c_1$ or $c_2$ and no point strictly between them is both. This happens only when a radius is $0$, because $T_q$ with $q \in s_1$ contains $c_1$ only if $r_1 = 0$.

**Definition (Tangent spheres).** Let $p \in P$. The spheres $s_1$ and $s_2$ are *externally tangent at* $p$ if $p \in s_1$, $p \in s_2$ and $p$ is weakly between $c_1$ and $c_2$. The sphere $s_1$ is *internally tangent to* $s_2$ *at* $p$ if $p \in s_1$, $p \in s_2$ and $c_1$ is weakly between $c_2$ and $p$. The spheres are *externally tangent* (or $s_1$ is *internally tangent* to $s_2$) if such a point $p$ exists.

External tangency is symmetric in $s_1$ and $s_2$, because betweenness is symmetric in the two ends. Internal tangency is not symmetric: it says that $s_1$ lies inside $s_2$. Each sphere is internally tangent to itself at each of its points, since $c_1$ is weakly between $c_1$ and $p$.

**Definition (Polar and pole).** The *polar* of a point $p$ with respect to $s$ is $\mathrm{pol}_s(p) = T_{\iota(p)}$, the affine subspace through $\iota(p)$ orthogonal to the radius vector $\iota(p) - c$. Let $A$ be a nonempty affine subspace whose direction has an orthogonal projection, and let $f$ be the foot of the perpendicular from $c$ to $A$. The *pole* of $A$ is $\iota(f)$.

For $p \ne c$ and $r \ne 0$, the vector $\iota(p) - c = \tfrac{r^2}{d(p, c)^2}(p - c)$ is a nonzero multiple of $p - c$, so the polar of $p$ is a hyperplane orthogonal to the line $cp$. For $p = c$ or $r = 0$, the point $\iota(p)$ is $c$, and the polar is all of $P$. The pole reverses the polar: the theorems below show that the pole of the polar of $p$ is $p$ when $r \ne 0$.

### Theorems and proofs

**Lemma (Equation of the polar).** Let $p, q \in P$. Then $q \in \mathrm{pol}_s(p)$ if and only if $r = 0$, or $p = c$, or $\langle q - c, p - c\rangle = r^2$.

*Proof.* If $r = 0$ or $p = c$, then $\iota(p) = c$, so the polar is $T_c = P$ and both sides hold. Now let $r \ne 0$ and $p \ne c$, and put $d = d(p, c) > 0$ and $\lambda = r^2 / d^2 > 0$. Then $\iota(p) - c = \lambda (p - c)$. By definition, $q \in T_{\iota(p)}$ if and only if $\langle q - \iota(p), \iota(p) - c\rangle = 0$. Write $q - \iota(p) = (q - c) - \lambda(p - c)$. The condition becomes $\lambda \langle q - c, p - c\rangle - \lambda^2 d^2 = 0$. Divide by $\lambda \ne 0$: the condition is $\langle q - c, p - c\rangle = \lambda d^2 = r^2$. $\square$

In the plane with $c = (0, 0)$ and $p = (a, b) \ne c$, the lemma says that the polar of $p$ is the line $a x + b y = r^2$. For $p$ on the circle, this is the tangent line at $p$, as in Exercise 2 of Section 1.

**Theorem (La Hire).** Let $p, q \in P$ with $p \ne c$ and $q \ne c$. Then $p$ is on the polar of $q$ with respect to $s$ if and only if $q$ is on the polar of $p$.

::: mathlib
`EuclideanGeometry.Sphere.mem_polar_iff_mem_polar` · `Mathlib.Geometry.Euclidean.Sphere.PolePolar`

The statement is `p₁ ∈ s.polar p₂ ↔ p₂ ∈ s.polar p₁` with the hypotheses `p₁ ≠ s.center` and `p₂ ≠ s.center`. The radius can be any real number, and the case `s.radius = 0` is true because both polars are `⊤`. The proof in the file is one call of `simp` with `mem_polar_iff_inner` and the symmetry of the real inner product.

<?decl EuclideanGeometry.Sphere.mem_polar_iff_mem_polar?>
:::

*Proof.* By the lemma on the equation of the polar, with $p \ne c$, the point $q$ is on the polar of $p$ if and only if $r = 0$ or $\langle q - c, p - c\rangle = r^2$. In the same way, with $q \ne c$, the point $p$ is on the polar of $q$ if and only if $r = 0$ or $\langle p - c, q - c\rangle = r^2$. The real inner product is symmetric, so $\langle q - c, p - c\rangle = \langle p - c, q - c\rangle$. Hence the two conditions are the same. $\square$

Each hypothesis is needed. Let $r \ne 0$ and $q \ne c$. The polar of $c$ is $P$, so $q$ is on the polar of $c$. But $c$ is on the polar of $q$ only if $\langle c - c, q - c\rangle = 0$ equals $r^2$, which is false. So the theorem fails for the pair $(c, q)$.

**Proposition (Pole of the polar).** Let $r \ne 0$ and $p \in P$. Then the pole of the polar of $p$ is $p$.

*Proof.* Put $q = \iota(p)$, so the polar of $p$ is $T_q$. The direction of $T_q$ is the orthogonal complement of $\mathbb{R}(q - c)$, and $c - q$ is in $\mathbb{R}(q - c)$. So $q \in T_q$ and $c - q$ is orthogonal to the direction of $T_q$. Hence $q$ is the foot of the perpendicular from $c$ to $T_q$, and the pole of $T_q$ is $\iota(q) = \iota(\iota(p))$. By Section 2, $\iota$ is an involution when $r \ne 0$, so $\iota(\iota(p)) = p$. $\square$

**Proposition (Tangents from a point).** Let $p \in P$ with $p \ne c$, and let $q \in s$. Then $T_q$ is a tangent from $p$ if and only if $q$ is on the polar of $p$. So the tangents from $p$ are exactly the spaces $T_q$ with $q \in s \cap \mathrm{pol}_s(p)$.

*Proof.* If $r = 0$, then $q = c$, so $T_q = P$ contains $p$, and the polar of $p$ is $P$ and contains $q$. Let $r \ne 0$. Then $p \in T_q$ means $\langle p - q, q - c\rangle = 0$. Write $p - q = (p - c) - (q - c)$ and use $\langle q - c, q - c\rangle = r^2$: the condition is $\langle p - c, q - c\rangle = r^2$. By the lemma on the equation of the polar, with $p \ne c$, this is $q \in \mathrm{pol}_s(p)$. The second sentence follows, because $q \mapsto T_q$ is injective on $P$. $\square$

In the plane, the polar of a point $p$ outside a circle of positive radius is a line that meets the circle in exactly two points. So exactly two tangent lines pass through $p$, and the polar is the line through the two points of contact.

**Proposition (Distance of the centres).** If $s_1$ and $s_2$ are externally tangent, then $d(c_1, c_2) = r_1 + r_2$. If $s_1$ is internally tangent to $s_2$, then $d(c_1, c_2) = r_2 - r_1$.

*Proof.* If $y$ is weakly between $x$ and $z$, then $y = x + t(z - x)$ for some $t \in [0, 1]$. So $d(x, y) = t\, d(x, z)$ and $d(y, z) = (1 - t)\, d(x, z)$, and $d(x, y) + d(y, z) = d(x, z)$. In the external case, apply this to $c_1, p, c_2$: then $d(c_1, c_2) = d(c_1, p) + d(p, c_2) = r_1 + r_2$. In the internal case, apply it to $c_2, c_1, p$: then $d(c_2, c_1) + d(c_1, p) = d(c_2, p)$, that is, $d(c_1, c_2) + r_1 = r_2$. $\square$

The converse is also true. If $d(c_1, c_2) = r_1 + r_2$ with $r_1, r_2 \ge 0$, the point $p = c_1 + \tfrac{r_1}{r_1 + r_2}(c_2 - c_1)$ is on both spheres and weakly between the centres (if $r_1 + r_2 = 0$, take $p = c_1 = c_2$). The internal case uses the point $c_2 + \tfrac{r_2}{r_2 - r_1}(c_1 - c_2)$ when $c_1 \ne c_2$.

**Proposition (Internal and external tangents).** Each common tangent of $s_1$ and $s_2$ is internal or external.

*Proof.* Let $A$ be a common tangent that is not internal. Then no point of $A$ is weakly between $c_1$ and $c_2$. A point strictly between them is also weakly between them, so no point of $A$ is strictly between $c_1$ and $c_2$, and $A$ is external. $\square$

### Examples

**Example (A polar and the points of contact).** Let $s$ be the circle $x^2 + y^2 = 25$ in $\mathbb{R}^2$ and $p = (7, 1)$. By the lemma, the polar of $p$ is the line $7x + y = 25$. Put $y = 25 - 7x$ in the equation of the circle: $x^2 + (25 - 7x)^2 = 25$, so $50 x^2 - 350 x + 600 = 0$ and $x^2 - 7x + 12 = 0$. The roots are $x = 3$ and $x = 4$, so the polar meets $s$ at $(3, 4)$ and $(4, -3)$. The tangent lines at these points are $3x + 4y = 25$ and $4x - 3y = 25$. Both pass through $p$: $21 + 4 = 25$ and $28 - 3 = 25$. These are the two tangents from $p$, as the proposition says.

**Example (La Hire in coordinates).** With the same circle, let $q = (2, 11)$. Then $\langle q, p\rangle = 14 + 11 = 25$, so $q$ is on the polar $7x + y = 25$ of $p$. The polar of $q$ is $2x + 11 y = 25$, and $p$ is on it: $14 + 11 = 25$. The point $q$ is outside the circle, and its polar passes through $p$. Each point of the polar of $p$ has a polar through $p$, so the polars of the points of a line all pass through one point, the pole of the line.

**Example (A pole).** Let $s$ be the circle $x^2 + y^2 = r^2$ with $r > 0$, and let $A$ be the line $x = a$ with $a > 0$. The foot of the perpendicular from the origin to $A$ is $f = (a, 0)$, and $\iota(f) = \tfrac{r^2}{a^2}(a, 0) = (r^2 / a, 0)$. So the pole of $A$ is $(r^2/a, 0)$. Its polar is the line $\tfrac{r^2}{a} x = r^2$, that is, $x = a$, which is $A$ again.

**Example (Tangent circles).** Let $s_1$ have centre $(0, 0)$ and radius $1$, and $s_2$ have centre $(3, 0)$ and radius $2$. The point $p = (1, 0)$ is on both circles and $p = (0, 0) + \tfrac13 (3, 0)$, so $p$ is weakly between the centres. The circles are externally tangent at $p$, and $d(c_1, c_2) = 3 = 1 + 2$. Now let $s_1$ have centre $(1, 0)$ and radius $2$, and $s_2$ have centre $(0, 0)$ and radius $3$. The point $p = (3, 0)$ is on both, and $c_1 = (1, 0)$ is weakly between $c_2 = (0, 0)$ and $p$. So $s_1$ is internally tangent to $s_2$ at $p$, and $d(c_1, c_2) = 1 = 3 - 2$.

**Example (Common tangents of two unit circles).** Let $s_1$ and $s_2$ have radius $1$ and centres $(0, 0)$ and $(4, 0)$. The lines $y = 1$ and $y = -1$ touch both circles at $(0, \pm 1)$ and $(4, \pm 1)$. They do not meet the segment of the centres, so they are external common tangents. A line through the midpoint $(2, 0)$ with slope $m$ is $m x - y - 2m = 0$, and its distance from $(0, 0)$ is $|2m| / \sqrt{1 + m^2}$. This is $1$ when $4 m^2 = 1 + m^2$, that is, $m = \pm 1/\sqrt{3}$. By symmetry the distance from $(4, 0)$ is also $1$. These two lines contain the point $(2, 0)$ between the centres, so they are internal common tangents. In total the two circles have four common tangents.

### The library around it

- `EuclideanGeometry.Sphere.polar`: `s.polar p` is `s.orthRadius (inversion s.center s.radius p)`, and `mem_polar_iff_inner` is the lemma on the equation of the polar.
- `EuclideanGeometry.Sphere.pole`: `s.pole as` is `inversion s.center s.radius (orthogonalProjection as s.center)`, and `pole_polar` is the proposition on the pole of the polar.
- `EuclideanGeometry.Sphere.tangentSet`: `s.tangentSet` is the image `s.orthRadius '' s`, and `mem_tangentSet_iff` unfolds it.
- `EuclideanGeometry.Sphere.tangentsFrom`: `s.tangentsFrom p` is `{as ∈ s.tangentSet | p ∈ as}`, and `tangentsFrom_eq_image_orthRadius_inter_polar` is the proposition on the tangents from a point.
- `EuclideanGeometry.Sphere.commonTangents`: `s₁.commonTangents s₂` is `s₁.tangentSet ∩ s₂.tangentSet`, and `commonTangents_comm` swaps the spheres.
- `EuclideanGeometry.Sphere.commonIntTangents`: the common tangents with a point `p` such that `Wbtw ℝ s₁.center p s₂.center`.
- `EuclideanGeometry.Sphere.commonExtTangents`: the common tangents with no point `p` such that `Sbtw ℝ s₁.center p s₂.center`, and `commonIntTangents_union_commonExtTangents` is the proposition on internal and external tangents.
- `EuclideanGeometry.Sphere.IsExtTangentAt`: a structure with the fields `mem_left`, `mem_right` and `wbtw : Wbtw ℝ s₁.center p s₂.center`, and `IsExtTangentAt.symm` swaps the spheres.
- `EuclideanGeometry.Sphere.IsIntTangentAt`: a structure with the fields `mem_left`, `mem_right` and `wbtw : Wbtw ℝ s₂.center s₁.center p`, and `isIntTangentAt_self_iff_mem` is the case of one sphere.
- `EuclideanGeometry.Sphere.IsExtTangent`: the predicate `∃ p, s₁.IsExtTangentAt s₂ p`, and `IsExtTangent.dist_center` is the first half of the proposition on the distance of the centres.
- `EuclideanGeometry.Sphere.IsIntTangent`: the predicate `∃ p, s₁.IsIntTangentAt s₂ p`, and `IsIntTangent.dist_center` is the second half.

Section 1 gives the full characterizations `isExtTangent_iff_dist_center` and `isIntTangent_iff_dist_center`, which add the converse with the condition that both radii are nonnegative. The internal form asks for `Nontrivial V`, because in a space of one point each sphere of positive radius is empty. In the plane, `ncard_inter_polar_eq_two_of_radius_lt_dist` says that the polar of a point outside a circle of positive radius meets the circle in two points, and `orthRadius_mem_tangentsFrom_iff_mem_and_mem_polar` is the first sentence of the proposition on the tangents from a point. The lemmas `polar_center` and `polar_zero_radius` give the two cases where the polar is `⊤`.

### Exercises

1. (A) Find the polar of $(3, -6)$ with respect to the circle $x^2 + y^2 = 9$, and the two points of contact of the tangents from $(3, -6)$.
2. (A) Let $p \ne c$. Show that the polar of $p$ contains $p$ if and only if $p \in s$, when $r > 0$.
3. (B) Use the theorem of La Hire to show: if $p \ne c$ moves on a line $\ell$ that does not contain $c$, then the polars of the points $p$ all pass through the pole of $\ell$.
4. (B) Let $r > 0$ and $d(p, c) > r$. Show that the distance from $c$ to the polar of $p$ is $r^2 / d(p, c)$, and that the polar meets the open segment from $c$ to $p$.
5. (B) Let $r \ge 0$ and $V \ne 0$. Show that each $T_q$ with $q \in s$ contains $p$ if and only if $r = 0$.
6. (B) Two spheres of radii $r_1, r_2 > 0$ are externally tangent at $p$. Show that $T_p$ for $s_1$ equals $T_p$ for $s_2$, and that it is an internal common tangent.
7. (C) Two circles in the plane have radii $r_1 > r_2 > 0$ and $d(c_1, c_2) > r_1 + r_2$. Show that the external common tangents meet on the line $c_1 c_2$ at the point $c_1 + \tfrac{r_1}{r_1 - r_2}(c_2 - c_1)$.

### Notes and history

The theorem on the reciprocity of poles and polars has the name of La Hire in the textbooks. Pole and polar are the basis of the projective theory of conics, where the polar of a point with respect to a conic is defined in the same way and the theorem of La Hire has the same form. In Mathlib the polar is defined in a Euclidean space of any dimension, through the inversion in the sphere, and the degenerate cases $p = c$ and $r = 0$ give the whole space instead of a line at infinity.

### Reference

<?reference?>
