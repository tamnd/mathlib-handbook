---
title: Concyclic points
kind: theory
modules:
  - Mathlib.Geometry.Euclidean.Sphere.Basic
  - Mathlib.Geometry.Euclidean.Angle.Sphere
explains:
  E3: [EuclideanGeometry.Concyclic, Orientation.two_zsmul_oangle_sub_eq_two_zsmul_oangle_sub_of_norm_eq]
  E2: []
  E1: auto
families: []
requires: [V07, V15.C06, V16.C06, V22.C02, V22.C03, V22.C04]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Concyclic points

### Overview

A set of points is concyclic if it lies on one circle. In a space of dimension $3$ or more, a sphere contains sets that are not on one circle, so the definition asks two things: the set is cospherical, and it is coplanar. This section gives the basic properties of concyclic sets and proves the vector form of the theorem on angles in the same segment: for four vectors of the same norm in an oriented plane, two inscribed angles on the same chord are equal modulo $\pi$.

The section uses the spheres of Section 1, the inscribed angle theorem of Section 2, the coplanar sets of Chapter 2, Section 3, and the oriented angle $\measuredangle(x, y) \in \mathbb{R}/2\pi\mathbb{Z}$ of Chapter 4, Section 1. As in Section 2, the equation $2\theta = 2\varphi$ in $\mathbb{R}/2\pi\mathbb{Z}$ says that $\theta = \varphi$ modulo $\pi$.

### Definitions

**Definition (concyclic set).** Let $P$ be a Euclidean affine space over $V$. A set $S \subseteq P$ is *concyclic* if it is cospherical and coplanar: there are $c \in P$ and $r \in \mathbb{R}$ with $d(p, c) = r$ for each $p \in S$, and the vector span of $S$ has dimension at most $2$.

If $S$ is concyclic and has two points, the sphere and the plane through $S$ meet in a circle, which contains $S$. This is the reason for the name. The definition does not fix the circle: for a set of two points there are many circles.

::: mathlib
`EuclideanGeometry.Concyclic` · `Mathlib.Geometry.Euclidean.Sphere.Basic`

`Concyclic ps` is a structure in `Prop` with two fields, `Cospherical : Cospherical ps` and `Coplanar : Coplanar ℝ ps`. Here `Coplanar ℝ ps` is `Module.rank ℝ (vectorSpan ℝ ps) ≤ 2`, as in Chapter 2. The docstring says that most results are stated with `Cospherical` instead, since in the plane the two notions agree.

<?decl EuclideanGeometry.Concyclic?>
:::

### Theorems and proofs

**Theorem (basic properties).** Let $P$ be a Euclidean affine space over $V$.

1. A subset of a concyclic set is concyclic.
2. The empty set, each set $\{p\}$ and each set $\{p, q\}$ are concyclic.
3. If $\dim V = 2$, then a set is concyclic if and only if it is cospherical.

*Proof.* (1) Let $T \subseteq S$ with $S$ concyclic. The sphere that contains $S$ contains $T$. The vector span is monotone: the vectors $p - q$ with $p, q \in T$ are among those for $S$, so the vector span of $T$ is a subspace of the vector span of $S$, and its dimension is at most $2$. (2) The vector span of each of these sets is spanned by at most one vector, $q - p$, so it has dimension at most $1$. For cospherical: an affine space is not empty, so the empty set is in the sphere $S(p, 0)$ for some $p$. The set $\{p\}$ is in $S(p, 0)$. The set $\{p, q\}$ is in the sphere with centre $\operatorname{mid}(p, q)$ and radius $d(p, q)/2$, since $d(p, \operatorname{mid}(p, q)) = d(q, \operatorname{mid}(p, q)) = d(p, q)/2$. (3) If $\dim V = 2$, the vector span of each set is a subspace of $V$, so its dimension is at most $2$. So each set is coplanar, and only the condition of cospherical is left. $\square$

Item 3 is why the plane theorems of Section 2 use `Cospherical`, and why Mathlib gets `Concyclic` from them with `coplanar_of_fact_finrank_eq_two`.

**Lemma (central angle, vector form).** Let $V$ be an oriented inner product space of dimension $2$, and let $x, y, z \in V$ with $x \ne y$, $x \ne z$ and $\|x\| = \|y\| = \|z\|$. Then
$$\measuredangle(y, z) = 2\,\measuredangle(y - x, z - x).$$

*Proof.* View $V$ as a Euclidean affine plane over itself, with $A - B$ the difference of vectors. Let $r = \|x\|$ and let $s = S(0, r)$. Then $x, y, z \in s$. The inscribed angle theorem of Section 2, with the centre $o = 0$, $a = y$, $b = x$ and $c = z$, needs $b \ne a$ and $b \ne c$, which are the hypotheses. It gives $\measuredangle\, y\, 0\, z = 2\,\measuredangle\, y\, x\, z$. By the definition of the oriented angle at a point in Chapter 4, $\measuredangle\, y\, 0\, z = \measuredangle(y - 0, z - 0) = \measuredangle(y, z)$ and $\measuredangle\, y\, x\, z = \measuredangle(y - x, z - x)$. $\square$

**Theorem (angles in the same segment, vector form).** Let $V$ be an oriented inner product space of dimension $2$, let $r \in \mathbb{R}$, and let $x_1, x_2, y, z \in V$ with $\|x_1\| = \|x_2\| = \|y\| = \|z\| = r$, $x_1 \ne y$, $x_1 \ne z$, $x_2 \ne y$ and $x_2 \ne z$. Then
$$2\,\measuredangle(y - x_1, z - x_1) = 2\,\measuredangle(y - x_2, z - x_2).$$

*Proof.* The lemma with $x = x_1$ gives $\measuredangle(y, z) = 2\,\measuredangle(y - x_1, z - x_1)$, and the lemma with $x = x_2$ gives $\measuredangle(y, z) = 2\,\measuredangle(y - x_2, z - x_2)$. $\square$

The four vectors are on the circle $S(0, r)$, and $y - x_1$, $z - x_1$ are the directions from $x_1$ to the ends of the chord $yz$. So the theorem says: two angles that stand on the same chord are equal modulo $\pi$. When $x_1$ and $x_2$ are on the same arc, the oriented angles are equal. When they are on different arcs, they differ by $\pi$, and the unoriented angles add to $\pi$. This is the theorem on the opposite angles of a cyclic quadrilateral. The equation modulo $\pi$ holds both cases, and no case split on the arcs is necessary.

::: mathlib
`Orientation.two_zsmul_oangle_sub_eq_two_zsmul_oangle_sub_of_norm_eq` · `Mathlib.Geometry.Euclidean.Angle.Sphere`

For `o : Orientation ℝ V (Fin 2)` with `Fact (finrank ℝ V = 2)`, the hypotheses are `x₁ ≠ y`, `x₁ ≠ z`, `x₂ ≠ y`, `x₂ ≠ z` and `‖x₁‖ = r`, `‖x₂‖ = r`, `‖y‖ = r`, `‖z‖ = r`. The conclusion is `(2 : ℤ) • o.oangle (y - x₁) (z - x₁) = (2 : ℤ) • o.oangle (y - x₂) (z - x₂)`. Mathlib proves it from `Orientation.oangle_eq_two_zsmul_oangle_sub_of_norm_eq_real`, the lemma above. The point form for a sphere, `Sphere.two_zsmul_oangle_eq` of Section 2, is proved from it.

<?decl Orientation.two_zsmul_oangle_sub_eq_two_zsmul_oangle_sub_of_norm_eq?>
:::

The hypotheses $x_i \ne y$ and $x_i \ne z$ are necessary. If $x_1 = y$, then $y - x_1 = 0$ and $\measuredangle(0, z - x_1) = 0$ by the convention of Chapter 4, which in general is not equal to $2\,\measuredangle(y - x_2, z - x_2)$.

### Examples

**Example (the vertices of a square).** In $\mathbb{R}^3$ let $S = \{(1, 0, 0), (0, 1, 0), (-1, 0, 0), (0, -1, 0)\}$. Each point is at distance $1$ from $0$, so $S$ is cospherical. Each point has third coordinate $0$, so each difference of two points of $S$ is in the plane $\{(u, v, 0)\}$ of dimension $2$, and $S$ is coplanar. So $S$ is concyclic.

**Counterexample (cospherical but not concyclic).** In $\mathbb{R}^3$ let $S = \{(1, 0, 0), (0, 1, 0), (0, 0, 1), (-1, 0, 0)\}$. These four points are on the unit sphere. The differences from $(1, 0, 0)$ are $(-1, 1, 0)$, $(-1, 0, 1)$ and $(-2, 0, 0)$. They are linearly independent, so the vector span is $\mathbb{R}^3$, of dimension $3$. So $S$ is not coplanar and not concyclic, but each subset of three points is concyclic.

**Counterexample (coplanar but not concyclic).** In $\mathbb{R}^2$ let $S = \{(0, 0), (1, 0), (0, 1), (1, 2)\}$. A circle through the first three points has its centre on the perpendicular bisectors $u = 1/2$ and $v = 1/2$, so it is the circle with centre $(1/2, 1/2)$ and squared radius $1/2$. The point $(1, 2)$ has squared distance $1/4 + 9/4 = 5/2$ from the centre. So $S$ is not cospherical, by item 3 not concyclic.

**Example (equal angles on one arc).** In $\mathbb{R}^2 = \mathbb{C}$ with the usual orientation, let $y = (1, 0)$, $z = (0, 1)$, $x_1 = (-1, 0)$ and $x_2 = (0, -1)$, on the unit circle. Then $\measuredangle(y - x_1, z - x_1) = \measuredangle((2, 0), (1, 1)) = \pi/4$, and $\measuredangle(y - x_2, z - x_2) = \measuredangle((1, 1), (0, 2)) = \pi/4$. Both doubled angles are $\pi/2 = \measuredangle(y, z)$, as the lemma says.

**Example (angles on different arcs).** Keep $y$ and $z$, and let $x_3 = (3/5, 4/5)$, on the short arc between $y$ and $z$. Then $y - x_3 = (2/5, -4/5)$ and $z - x_3 = (-3/5, 1/5)$. With complex coordinates, $\overline{(2 - 4i)}\,(-3 + i) = (2 + 4i)(-3 + i) = -10 - 10i$, so $\measuredangle(y - x_3, z - x_3) = -3\pi/4$. Twice this is $-3\pi/2 = \pi/2$ in $\mathbb{R}/2\pi\mathbb{Z}$, the same as for $x_1$. The unoriented angle at $x_3$ is $3\pi/4 = \pi - \pi/4$, so the angles at $x_1$ and $x_3$ of the cyclic quadrilateral $y\, x_3\, z\, x_1$ add to $\pi$.

### The library around it

The basic properties are `Concyclic.subset`, `concyclic_empty`, `concyclic_singleton` and `concyclic_pair`, with the field projections `Concyclic.Cospherical` and `Concyclic.Coplanar`. The cospherical part of the pair is `cospherical_pair`, with centre the midpoint, and the coplanar part comes from `Coplanar.subset` and `coplanar_of_finrank_eq_two`, which says that each set is coplanar when `finrank ℝ V = 2`. The class form `coplanar_of_fact_finrank_eq_two` reads the dimension from the instance `Fact (finrank ℝ V = 2)`.

The central angle lemma is `Orientation.oangle_eq_two_zsmul_oangle_sub_of_norm_eq`, with the hypotheses `‖x‖ = ‖y‖` and `‖x‖ = ‖z‖`, and the form with a named radius is `Orientation.oangle_eq_two_zsmul_oangle_sub_of_norm_eq_real`. The point forms are in Section 2: `Sphere.two_zsmul_oangle_eq` for a sphere and `Cospherical.two_zsmul_oangle_eq` for a cospherical set of four points. The converse gives a concyclic set: `concyclic_of_two_zsmul_oangle_eq_of_not_collinear` says that if $2\,\measuredangle\, p_1 p_2 p_4 = 2\,\measuredangle\, p_1 p_3 p_4$ and $p_1, p_2, p_4$ are not collinear, then $\{p_1, p_2, p_3, p_4\}$ is concyclic. Three points that are not collinear are always concyclic, by the circumsphere of Section 3.

### Exercises

1. (A) Show that the four vertices of a rectangle in $\mathbb{R}^3$ are concyclic. Find the centre and the radius of a sphere through them.
2. (A) Show that three distinct points of a line are coplanar but not concyclic. Hint: Section 1.
3. (A) In the example on equal angles, take $x_4 = (-3/5, -4/5)$. Compute $\measuredangle(y - x_4, z - x_4)$ and check the theorem.
4. (B) Let $S \subseteq \mathbb{R}^3$ be a set of at least two points on the unit sphere that is coplanar. Show that $S$ is in a circle: the intersection of the sphere with a plane.
5. (B) Show that the image of a concyclic set under an affine isometry is concyclic.
6. (B) Let $x, y, z$ be distinct vectors of norm $1$ in $\mathbb{R}^2$ with $z = -y$. Use the lemma to show $2\,\measuredangle(y - x, z - x) = \pi$, and deduce Thales' theorem of Section 2 for the unit circle.
7. (C) Show that the hypothesis on the norm of $x_2$ is necessary: in $\mathbb{R}^2$ with $y = (1, 0)$, $z = (0, 1)$ and $x_1 = (-1, 0)$, find $x_2$ with $\|x_2\| \ne 1$ and $2\,\measuredangle(y - x_2, z - x_2) \ne 2\,\measuredangle(y - x_1, z - x_1)$. Then show that the set of $x_2 \notin \{y, z\}$ with equality is the unit circle with $y$ and $z$ removed. Hint: for $x_2$ on the line through $y$ and $z$, the doubled angle is $0$.

### Notes and history

The theorem on angles in the same segment is Proposition 21 of Book III of Euclid's *Elements*, and the theorem on the opposite angles of a cyclic quadrilateral is Proposition 22 of the same book. The use of angles modulo $\pi$ to join the two statements is the method of directed angles of Section 2. The files `Mathlib.Geometry.Euclidean.Sphere.Basic` and `Mathlib.Geometry.Euclidean.Angle.Sphere` have Joseph Myers in their headers.

### Reference

<?reference?>
