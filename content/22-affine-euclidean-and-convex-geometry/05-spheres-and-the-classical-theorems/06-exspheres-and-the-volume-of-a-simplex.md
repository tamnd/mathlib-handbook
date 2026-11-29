---
title: Exspheres and the volume of a simplex
kind: theory
modules:
  - Mathlib.Geometry.Euclidean.Volume.Measure
  - Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
  - Mathlib.Geometry.Euclidean.Volume.Basic
  - Mathlib.Geometry.Euclidean.Volume.Triangle
  - Mathlib.Geometry.Euclidean.Volume.Incenter
  - Mathlib.Geometry.Euclidean.Incenter.Basic
explains:
  E3: [MeasureTheory.Measure.euclideanHausdorffMeasure, Affine.Simplex.volume_eq_euclideanHausdorffMeasure_real_closedInterior]
  E2: [Affine.Simplex.ExcenterExists, Affine.Simplex.excenterWeights, Affine.Simplex.exsphere, Affine.Simplex.excenter, Affine.Simplex.exradius, Affine.Simplex.touchpoint, Affine.Simplex.touchpointWeights, Affine.Simplex.excenterWeightsFace, Affine.Simplex.excenterWeights_eq_excenterWeightsFace_div, Affine.Simplex.ExcenterExists.volume_eq_exradius_mul, Affine.Simplex.volume_eq, Affine.Triangle.volume_eq_height_mul, Affine.Triangle.volume_eq_mul_sin, Affine.Simplex.euclideanHausdorffMeasure_real_closedInterior, AffineSubspace.euclideanHausdorffMeasure_coe_image, EuclideanGeometry.measurePreserving_vaddConst]
  E1: auto
lower:
  Affine.Simplex.ExcenterExists: "the condition that a sum of signed weights is not zero, a hypothesis of the lemmas on exspheres"
  Affine.Simplex.excenterWeights: "the normalized barycentric weights of an excentre, an auxiliary function of the definition Affine.Simplex.exsphere"
  Affine.Simplex.exsphere: "the generalization of Affine.Simplex.insphere to a set of signs, with the same proofs"
  Affine.Simplex.excenter: "the centre field of Affine.Simplex.exsphere"
  Affine.Simplex.exradius: "the radius field of Affine.Simplex.exsphere"
  Affine.Simplex.touchpoint: "the foot of the perpendicular from an excentre to a face, an auxiliary point for tangency"
  Affine.Simplex.touchpointWeights: "the barycentric coordinates of Affine.Simplex.touchpoint, chosen by the axiom of choice"
  Affine.Simplex.excenterWeightsFace: "signed face volumes, a second form of the excentre weights"
  Affine.Simplex.excenterWeights_eq_excenterWeightsFace_div: "a two line computation from the base and height formula Affine.Simplex.volume_eq"
  Affine.Simplex.ExcenterExists.volume_eq_exradius_mul: "a short corollary of the formula for the exradius and Affine.Simplex.excenterWeights_eq_excenterWeightsFace_div"
  Affine.Simplex.volume_eq: "a corollary of the main theorem Affine.Simplex.volume_eq_euclideanHausdorffMeasure_real_closedInterior and the slicing lemma"
  Affine.Triangle.volume_eq_height_mul: "the case of a triangle of Affine.Simplex.volume_eq"
  Affine.Triangle.volume_eq_mul_sin: "a one line corollary of Affine.Triangle.volume_eq_height_mul and Affine.Triangle.height_eq_sin_mul_dist"
  Affine.Simplex.euclideanHausdorffMeasure_real_closedInterior: "the slicing lemma, the main step of the proof of Affine.Simplex.volume_eq_euclideanHausdorffMeasure_real_closedInterior"
  AffineSubspace.euclideanHausdorffMeasure_coe_image: "a first property of the measure MeasureTheory.Measure.euclideanHausdorffMeasure, which has the full treatment"
  EuclideanGeometry.measurePreserving_vaddConst: "a first property of the measure MeasureTheory.Measure.euclideanHausdorffMeasure, which has the full treatment"
families: []
requires: [V07, V16.C06, V16.C07, V18.C03, V18.C06, V22.C02, V22.C03, V22.C04]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Exspheres and the volume of a simplex

### Overview

Section 3 defined the volume of a simplex by a recursion: the volume of a point is $1$, and the volume of an $(n+1)$-simplex is $\frac{1}{n+1}$ times the height from $p_0$ times the volume of the face opposite $p_0$. This definition is algebraic. It uses one special vertex, and it says nothing about the measure of the set of points of the simplex. This section proves that the definition gives the right number. The main theorem says that the volume of an $n$-simplex is the $n$-dimensional Euclidean Hausdorff measure of the closed simplex. A corollary is that the base of the recursion can be the face opposite any vertex. For a triangle this gives the two area formulas $\frac12 h a$ and $\frac12 a b \sin\gamma$.

The second subject is the exspheres. Section 3 constructed the insphere from the weights $h_j^{-1}$. A change of the signs of some weights gives other spheres that touch the hyperplanes of all faces, the exspheres. The volumes of the faces give a second form of the weights, and this gives the formula of Section 3 for the volume with the inradius in a general form.

The section uses the simplices of Chapter 2, the heights and altitudes of Section 3, and from Volume 18 the Hausdorff measure, the uniqueness of the Lebesgue measure and the theorem of Tonelli.

### Definitions

Let $s$ be an $n$-simplex with $n \ge 1$ in a Euclidean affine space $P$, with vertices $p_0, \dots, p_n$, heights $h_0, \dots, h_n$, and faces $F_0, \dots, F_n$, where $F_i$ is the face opposite $p_i$. Write $V(s)$ for the volume of Section 3.

**Definition (Euclidean Hausdorff measure).** Let $d \in \mathbb{N}$ and let $\mathcal{H}^d$ be the $d$-dimensional Hausdorff measure of Volume 18. Let $c_d > 0$ be the constant with $c_d \mathcal{H}^d = \lambda_d$ on $\mathbb{R}^d$ with the Euclidean distance, where $\lambda_d$ is the Lebesgue measure. The *Euclidean Hausdorff measure* of dimension $d$ on a metric space $X$ is $\mathcal{H}^d_E = c_d \mathcal{H}^d$.

::: mathlib
`MeasureTheory.Measure.euclideanHausdorffMeasure` · `Mathlib.Geometry.Euclidean.Volume.Measure`

`euclideanHausdorffMeasure d` is `addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d] • μH[d]`, with the notation `μHE[d]`. It is defined on each extended metric space with its Borel sets, and the dimension is a natural number. The constant has no closed form in the file: it is the factor that the uniqueness of Haar measure gives.

<?decl MeasureTheory.Measure.euclideanHausdorffMeasure?>
:::

The constant exists. On $\mathbb{R}^d$ the measure $\mathcal{H}^d$ is invariant under translations, because translations are isometries, and it is finite and positive on the unit cube. By the theorem on translation invariant measures of Volume 18, Chapter 3, Section 2, $\lambda_d$ is a positive multiple of $\mathcal{H}^d$. Mathlib normalizes $\mathcal{H}^d$ without the factor of the textbooks, so $c_d$ is not always $1$.

The measure has three first properties. First, an isometry $f$ keeps it: $\mathcal{H}^d_E(f(A)) = \mathcal{H}^d_E(A)$, since $\mathcal{H}^d$ is defined from diameters. Second, on a Euclidean affine space $P$ of dimension $d$ with vector space $V$, the map $v \mapsto v + p$ carries $\lambda$ on $V$ to $\mathcal{H}^d_E$ on $P$: an orthonormal basis gives an isometry of $V$ with $\mathbb{R}^d$, and then the first property applies. Third, for an affine subspace $Q$ of $P$ and $A \subseteq Q$, the measure of $A$ in $Q$ equals the measure of $A$ in $P$, because the inclusion of $Q$ is an isometry. So $\mathcal{H}^d_E$ measures a $d$-dimensional set in a space of any dimension, and it gives the usual area or volume. A homothety of ratio $t \ne 0$ multiplies the measure by $|t|^d$, since it multiplies all diameters by $|t|$.

**Definition (Signs, excentres and exspheres).** Let $J \subseteq \{0, \dots, n\}$, and put $\kappa_i = -1$ for $i \in J$ and $\kappa_i = 1$ for $i \notin J$. The *unnormalized weights* are $u_i = \kappa_i h_i^{-1}$, and the *excentre exists* for $J$ if $u = \sum_j u_j \ne 0$. Then the *excentre weights* are $w_i = u_i / u$, the *excentre* is $e_J = \sum_i w_i p_i$, the *exradius* is $\rho_J = |u|^{-1}$, and the *exsphere* is $S(e_J, \rho_J)$. The *touchpoint* $t_{J, i}$ is the foot of the perpendicular from $e_J$ to the affine span of $F_i$, and the *touchpoint weights* are its barycentric coordinates with respect to $p_0, \dots, p_n$.

For $J = \emptyset$ all weights are positive, and the exsphere is the insphere of Section 3. The sets $J$ and its complement give the same weights $w_i$, so they give the same sphere. For a triangle and $J = \{i\}$, the exsphere is the excircle opposite $p_i$. In dimension $3$ or more some sets $J$ give no excentre, and which ones depends on the simplex. The touchpoint weights exist and are unique by affine independence, and the weight of $p_i$ in $t_{J, i}$ is $0$.

**Definition (Signed face volumes).** The *signed face volumes* for $J$ are $\kappa_i V(F_i)$.

They give the excentre weights from the volumes of the faces, without the heights. This is the form of the weights that the classical formula $(a p_0 + b p_1 + c p_2)/(a + b + c)$ for the incentre of a triangle uses.

### Theorems and proofs

The proof of the main theorem cuts the simplex into slices parallel to a face. Each slice is a smaller copy of the face, so its measure is a power of the ratio times the measure of the face. An integral over the ratio gives the factor $\frac{1}{n+1}$.

**Lemma (Slices of a simplex).** Let $s$ be an $(n+1)$-simplex, $i$ a vertex, $f$ the foot of the altitude from $p_i$, and $v = f - p_i$, so $|v| = h_i$. For $x \in \mathbb{R}$ let $H_x$ be the hyperplane of the span of $s$ through $p_i + x v$ orthogonal to $v$. Then the slice $s \cap H_x$ is empty for $x \notin [0, 1]$, and it is the image of $F_i$ under the homothety with centre $p_i$ and ratio $x$ for $x \in [0, 1]$.

*Proof.* Let $\varphi(q) = \langle q - p_i, v\rangle / h_i^2$ on the span of $s$. Then $\varphi$ is affine, $\varphi(p_i) = 0$, and $\varphi = 1$ on the span of $F_i$, because $f$ is in that span and $v$ is orthogonal to its direction. The hyperplane $H_x$ is the set where $\varphi = x$. A point $q = \sum_j a_j p_j$ of the span has $\varphi(q) = \sum_{j \ne i} a_j = 1 - a_i$. On the closed simplex $a_i \in [0, 1]$, so $\varphi \in [0, 1]$ and the slice is empty for $x \notin [0, 1]$. Let $x \in (0, 1]$. A point $q$ of the simplex is in $H_x$ if and only if $a_i = 1 - x$. Then $q = p_i + x(y - p_i)$ with $y = \sum_{j \ne i} (a_j / x) p_j$, and $y$ is in $F_i$ because its weights are nonnegative with sum $1$. Conversely, for $y \in F_i$ the point $p_i + x(y - p_i)$ has weight $1 - x$ at $p_i$ and is in the simplex. For $x = 0$ the slice is $\{p_i\}$, the image of $F_i$ under the homothety of ratio $0$. $\square$

**Lemma (Base and height for the measure).** Let $s$ be an $(n+1)$-simplex and $i$ a vertex. Then $\mathcal{H}^{n+1}_E(s) = \frac{1}{n+1}\, h_i\, \mathcal{H}^n_E(F_i)$, where $s$ and $F_i$ also denote the closed simplices.

*Proof.* By the third property, the measures can be computed in the span $A$ of $s$, which has dimension $n + 1$. By the second property, $\mathcal{H}^{n+1}_E$ on $A$ is the Lebesgue measure in coordinates. Choose an orthonormal basis of the direction of $A$ with first vector $v / h_i$. In these coordinates the theorem of Tonelli (Volume 18, Chapter 6, Section 2) gives $\mathcal{H}^{n+1}_E(s) = h_i \int_{\mathbb{R}} \mathcal{H}^n_E(s \cap H_x)\, dx$, where the factor $h_i$ comes from the change of variable from the first coordinate to $x$. The slices are measured by $\mathcal{H}^n_E$ because each $H_x$ is isometric to $\mathbb{R}^n$. By the lemma on slices and the scaling under a homothety, the integrand is $x^n \mathcal{H}^n_E(F_i)$ for $x \in (0, 1]$ and $0$ outside $[0, 1]$. The point $x = 0$ has measure zero. So $\mathcal{H}^{n+1}_E(s) = h_i \mathcal{H}^n_E(F_i) \int_0^1 x^n\, dx = \frac{1}{n+1} h_i \mathcal{H}^n_E(F_i)$. $\square$

**Theorem (Volume as a measure).** For each $n$-simplex $s$, the volume $V(s)$ is the $n$-dimensional Euclidean Hausdorff measure of the closed simplex.

::: mathlib
`Affine.Simplex.volume_eq_euclideanHausdorffMeasure_real_closedInterior` · `Mathlib.Geometry.Euclidean.Volume.MeasureSimplex`

The statement is `s.volume = μHE[n].real s.closedInterior`, where `closedInterior` is the set of affine combinations with weights in $[0, 1]$ and `.real` is the measure as a real number. The proof in the file is the induction below, with `euclideanHausdorffMeasure_real_closedInterior` as the step. When the simplex fills its space, `volume_eq_volume_real_closedInterior` gives the Lebesgue measure.

<?decl Affine.Simplex.volume_eq_euclideanHausdorffMeasure_real_closedInterior?>
:::

*Proof.* Induction on $n$. For $n = 0$ the closed simplex is one point $\{p_0\}$. The constant $c_0$ is $1$, because $\mathbb{R}^0$ is one point, its Lebesgue measure is $1$, and $\mathcal{H}^0$ counts points (Volume 18, Chapter 3, Section 6). So the measure is $1 = V(s)$. For the step, let $s$ be an $(n+1)$-simplex. The lemma on the base and height with $i = 0$, and the induction hypothesis for the face $F_0$, give $\mathcal{H}^{n+1}_E(s) = \frac{1}{n+1} h_0 \mathcal{H}^n_E(F_0) = \frac{1}{n+1} h_0 V(F_0)$. This is the recursion of the definition, so it equals $V(s)$. The measures are finite at each step, so the real values agree. $\square$

**Corollary (Base and height from any vertex).** For an $n$-simplex with $n \ge 1$ and each $i$, $V(s) = \frac1n h_i V(F_i)$.

*Proof.* Apply the lemma on the base and height at the vertex $i$, and replace each measure by the volume with the theorem. $\square$

**Corollary (Area of a triangle).** Let $t$ be a triangle and $i_1, i_2, i_3$ distinct. Then $V(t) = \frac12 h_{i_1}\, d(p_{i_2}, p_{i_3})$ and $V(t) = \frac12 d(p_{i_1}, p_{i_2})\, d(p_{i_2}, p_{i_3}) \sin \angle p_{i_1} p_{i_2} p_{i_3}$.

*Proof.* The face opposite $p_{i_1}$ is the segment from $p_{i_2}$ to $p_{i_3}$. Its volume is $1 \cdot h \cdot 1$, where $h$ is the height of a segment, the distance of its ends. The first corollary with $n = 2$ gives the first formula. Let $f$ be the foot of the altitude from $p_{i_1}$. In the right triangle $p_{i_1} f p_{i_2}$, the height is $h_{i_1} = d(p_{i_1}, p_{i_2}) \sin \angle p_{i_1} p_{i_2} f$. The angle at $p_{i_2}$ is $\angle p_{i_1} p_{i_2} p_{i_3}$ or its supplement, with the same sine (and if $f = p_{i_2}$ the angle is a right angle). This gives the second formula. $\square$

**Proposition (Exspheres touch the faces).** If the excentre exists for $J$, then for each $i$ the distance from $e_J$ to the span of $F_i$ is $\rho_J$, it equals $d(e_J, t_{J, i})$, and the span of $F_i$ is tangent to the exsphere at $t_{J, i}$.

*Proof.* Let $\delta_i$ be the signed distance to the span of $F_i$, positive on the side of $p_i$, as in the proof of the theorem on the incentre in Section 3. It is affine, $0$ at the vertices of $F_i$ and $h_i$ at $p_i$. The weights $w_j$ sum to $1$, so $\delta_i(e_J) = w_i h_i = \kappa_i / u$. Its absolute value is $|u|^{-1} = \rho_J$. The foot $t_{J, i}$ is the nearest point, so $d(e_J, t_{J, i}) = \rho_J$ and $t_{J, i}$ is on the exsphere. The vector $e_J - t_{J, i}$ is orthogonal to the span of $F_i$, so this span is inside the hyperplane orthogonal to the radius at $t_{J, i}$, which is the definition of tangency of Section 1. $\square$

**Proposition (Weights from the faces).** Let $n \ge 1$. Then $\kappa_i V(F_i) = n V(s)\, u_i$ for each $i$. Hence the excentre exists if and only if $\sum_j \kappa_j V(F_j) \ne 0$, and then $w_i = \kappa_i V(F_i) / \sum_j \kappa_j V(F_j)$.

*Proof.* The corollary on base and height gives $V(F_i) = n V(s) h_i^{-1}$. Multiply by $\kappa_i$. Since $n V(s) > 0$, the sum $\sum_j \kappa_j V(F_j) = n V(s)\, u$ is zero if and only if $u$ is zero, and the factor $n V(s)$ cancels in $w_i = u_i / u$. $\square$

**Corollary (Volume and exradius).** If the excentre exists for $J$, then $V(s) = \frac1n\, \rho_J\, \big|\sum_j \kappa_j V(F_j)\big|$.

*Proof.* By the proposition, $|\sum_j \kappa_j V(F_j)| = n V(s)\, |u| = n V(s) / \rho_J$. $\square$

For $J = \emptyset$ this is the formula $V = \frac1n r \sum_j F_j$ of Section 3. For a triangle and $J = \{0\}$ it gives $\text{area} = \rho_0 (\sigma - a)$, where $a$ is the side opposite $p_0$ and $\sigma$ the semiperimeter.

### Examples

**Example (The measure in dimension $0$).** The constant $c_0$ is $1$, as in the proof of the theorem. So $\mathcal{H}^0_E$ is the counting measure on each metric space: a finite set of $k$ points has measure $k$, and an infinite set has measure $\infty$.

**Example (Length of a segment).** On $\mathbb{R}$, the measure $\mathcal{H}^1$ is the Lebesgue measure (Volume 18, Chapter 3, Section 6), so $c_1 = 1$. Let $x \ne y$ be points of a Euclidean space and $\ell = d(x, y)$. The map $u \mapsto x + \tfrac{u}{\ell}(y - x)$ is an isometry from $[0, \ell]$ onto the segment. By the first property, $\mathcal{H}^1_E$ of the segment is $\lambda_1([0, \ell]) = \ell$. This is also $V$ of the 1-simplex $(x, y)$, as the theorem says.

**Example (A triangle in space).** Let $p_0 = (0, 0, 0)$, $p_1 = (2, 0, 0)$ and $p_2 = (0, 3, 0)$ in $\mathbb{R}^3$. The closed triangle lies in the plane $z = 0$, which is isometric to $\mathbb{R}^2$. By the third property, $\mathcal{H}^2_E$ of the triangle is its Lebesgue area in that plane, $\frac12 \cdot 2 \cdot 3 = 3$. The definition gives the same number: $h_0$ is the distance from $p_0$ to the line $p_1 p_2$, which is $6/\sqrt{13}$, and $V(F_0) = d(p_1, p_2) = \sqrt{13}$, so $V = \frac12 \cdot \frac{6}{\sqrt{13}} \cdot \sqrt{13} = 3$. The formula with the sine at $p_0$ gives $\frac12 \cdot 2 \cdot 3 \cdot \sin\frac{\pi}{2} = 3$.

**Counterexample (The wrong dimension).** The segment from $(0, 0)$ to $(1, 0)$ has $\mathcal{H}^1_E$ measure $1$, which is finite. For $1 < 2$, the measure $\mathcal{H}^2$ of a set is $0$ when its $\mathcal{H}^1$ measure is finite (Volume 18, Chapter 3, Section 6). So $\mathcal{H}^2_E$ of the segment is $0$. This is why the theorem uses the dimension $n$ of the simplex and not the dimension of the space.

**Example (An excircle).** Let $p_0 = (0, 0)$, $p_1 = (4, 0)$, $p_2 = (0, 3)$. The sides opposite $p_0, p_1, p_2$ are $5, 3, 4$, the area is $6$, and the heights are $h_0 = 12/5$, $h_1 = 4$, $h_2 = 3$. For $J = \{0\}$, $u = -\frac{5}{12} + \frac14 + \frac13 = \frac16$, so $\rho_0 = 6$, and $w = (-\frac52, \frac32, 2)$. The excentre is $-\frac52 (0, 0) + \frac32 (4, 0) + 2(0, 3) = (6, 6)$. Its distance to both axes and to the line $3x + 4y = 12$ is $6$: the last one is $(18 + 24 - 12)/5 = 6$. The corollary gives $6 = \frac12 \cdot 6 \cdot |-5 + 3 + 4|$.

### The library around it

- `AffineSubspace.euclideanHausdorffMeasure_coe_image`: the third property, `μHE[d] (Subtype.val '' t) = μHE[d] t` for `t` a set of the subspace.
- `EuclideanGeometry.measurePreserving_vaddConst`: the second property, `IsometryEquiv.vaddConst p` is measure preserving from `volume` on `V` to `μHE[finrank ℝ V]` on `P`.
- `Affine.Simplex.euclideanHausdorffMeasure_real_closedInterior`: the lemma on base and height for the measure, as an equation of real numbers.
- `Affine.Simplex.volume_eq`: the corollary on base and height from any vertex, with `[NeZero n]`.
- `Affine.Triangle.volume_eq_height_mul`: the first area formula, for indices with `i₁ ≠ i₂`, `i₁ ≠ i₃` and `i₂ ≠ i₃`.
- `Affine.Triangle.volume_eq_mul_sin`: the second area formula; the height step is `Affine.Triangle.height_eq_sin_mul_dist`.
- `Affine.Simplex.ExcenterExists`: the predicate `∑ i, s.excenterWeightsUnnorm signs i ≠ 0` for a `Finset` of signs.
- `Affine.Simplex.excenterWeights`: the normalized weights `w`; their sum is `1` when the excentre exists.
- `Affine.Simplex.exsphere`: the sphere with centre the affine combination with `excenterWeights` and radius `|(∑ i, s.excenterWeightsUnnorm signs i)⁻¹|`; it is a sphere of radius `0` when no excentre exists.
- `Affine.Simplex.excenter` and `Affine.Simplex.exradius`: the two fields of `exsphere`; `ExcenterExists.dist_excenter` is the distance part of the proposition on exspheres.
- `Affine.Simplex.touchpoint`: the projection of the excentre onto the span of a face; `ExcenterExists.isTangentAt_touchpoint` is the tangency part of the proposition.
- `Affine.Simplex.touchpointWeights`: the weights of the touchpoint, chosen by choice from the span, with `sum_touchpointWeights` and `affineCombination_touchpointWeights`.
- `Affine.Simplex.excenterWeightsFace`: the signed face volumes; `excenterExists_iff_sum_excenterWeightsFace_ne_zero` is the second sentence of the proposition on weights.
- `Affine.Simplex.excenterWeights_eq_excenterWeightsFace_div`: the formula for `w` in the proposition on weights.
- `Affine.Simplex.ExcenterExists.volume_eq_exradius_mul`: the corollary on volume and exradius.

The lemma `excenterExists_singleton` says that the excentre opposite each vertex exists when $n \ge 2$. Its proof uses `inv_height_lt_sum_inv_height`, the inequality $h_i^{-1} < \sum_{j \ne i} h_j^{-1}$. The scaling under a homothety is `MeasureTheory.euclideanHausdorffMeasure_homothety_image`, and the slicing formula of the proof is `AffineSubspace.euclideanHausdorffMeasure_eq_lintegral`.

### Exercises

1. (A) Use the theorem to compute $\mathcal{H}^3_E$ of the tetrahedron with vertices $0$, $e_1$, $e_2$, $e_3$ in $\mathbb{R}^3$, and check it with the recursion of the definition.
2. (A) Show that $\mathcal{H}^1_E$ of the boundary of a triangle is its perimeter.
3. (B) Show that $\mathcal{H}^d_E(A) = 0$ for each set $A$ in an affine subspace of dimension less than $d$ in a Euclidean space.
4. (B) Prove the second property of the Euclidean Hausdorff measure from the first one and an orthonormal basis.
5. (B) For the triangle $(0, 0)$, $(4, 0)$, $(0, 3)$, find the excentres for $J = \{1\}$ and $J = \{2\}$ and their exradii, and check the corollary on volume and exradius.
6. (B) Show that for a triangle with sides $a, b, c$ the exradius opposite $p_0$ is $\text{area}/(\sigma - a)$, and that $\frac{1}{r} = \frac{1}{\rho_0} + \frac{1}{\rho_1} + \frac{1}{\rho_2}$.
7. (C) Let $s$ be a regular tetrahedron. Show that the excentre for $J = \{0, 1\}$ does not exist.

### Notes and history

The formula of a third of the base times the height for a pyramid is in Book XII of Euclid's *Elements*, with a proof by exhaustion. The proof of this section by slices is the principle of Cavalieri in the language of measure theory. The Hausdorff measure has the name of Hausdorff. The excircles of a triangle and the formula $\text{area} = \rho_a (\sigma - a)$ are in all textbooks of triangle geometry.

### Reference

<?reference?>
