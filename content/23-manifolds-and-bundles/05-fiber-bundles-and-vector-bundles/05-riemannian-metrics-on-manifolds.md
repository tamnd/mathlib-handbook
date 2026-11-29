---
title: Riemannian metrics on manifolds
kind: theory
modules:
  - Mathlib.Geometry.Manifold.VectorBundle.Riemannian
  - Mathlib.Geometry.Manifold.Riemannian.Basic
  - Mathlib.Geometry.Manifold.Riemannian.PathELength
explains:
  E3: [Bundle.ContMDiffRiemannianMetric, IsRiemannianManifold]
  E2: [Bundle.ContMDiffRiemannianMetric.toRiemannianMetric, Bundle.ContMDiffRiemannianMetric.toContinuousRiemannianMetric, riemannianMetricVectorSpace, Manifold.riemannianEDist_comm, Manifold.riemannianEDist_self, IsRiemannianManifold.out]
  E1: auto
families: []
requires: [V23.C02, V23.C03, V23.C04, V16.C06, V17.C04, V18.C08]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Riemannian metrics on manifolds

### Overview

A Riemannian metric on a real manifold $M$ is an inner product on each tangent space $T_xM$ that depends smoothly on $x$. It measures the length of a tangent vector, so the length of a path is the integral of the length of its velocity. The Riemannian distance of two points is the infimum of the lengths of the $C^1$ paths that join them.

Section 2 defined Riemannian metrics on topological vector bundles, and Section 3 gave a short account of the Riemannian distance. This section gives the full definitions for manifolds. It proves that a smooth metric is in particular a Riemannian metric in the sense of Section 2, that the Riemannian distance satisfies the axioms of an extended pseudo-distance, and that an inner product space with its constant metric is a Riemannian manifold. It uses the Hom bundle of Section 4, the tangent bundle of Section 3 and the integral of Volume 18.

### Definitions

Let $B$ be a manifold with a model with corners $I_B$ over $\mathbb{R}$, and $E$ a real vector bundle over $B$ with fiber $F$, a normed space. Assume that the fibers $E_b$ are topological additive groups with continuous scalar multiplication. By Section 4, the bundle $\mathrm{Hom}(E, \mathrm{Hom}(E, B \times \mathbb{R}))$ of continuous bilinear forms on the fibers is a vector bundle with fiber $L(F, L(F, \mathbb{R}))$.

**Definition (Riemannian metric of class $C^n$).** A Riemannian metric of class $C^n$ on $E$ is a family $g = (g_b)_{b \in B}$ of continuous bilinear forms $g_b$ on $E_b$ such that:

1. each $g_b$ is symmetric and positive: $g_b(v, w) = g_b(w, v)$, and $g_b(v, v) > 0$ for $v \neq 0$;
2. each set $\{v \in E_b : g_b(v, v) < 1\}$ is bounded in the sense of von Neumann;
3. the section $b \mapsto g_b$ of the bundle of bilinear forms is $C^n$ as a map from $B$ to the total space.

For $E = TM$, the tangent bundle of a real manifold $M$, it is a Riemannian metric of class $C^n$ on $M$.

::: mathlib
`Bundle.ContMDiffRiemannianMetric` · `Mathlib.Geometry.Manifold.VectorBundle.Riemannian`

`Bundle.ContMDiffRiemannianMetric IB n F E` is a structure with the fields `inner`, `symm`, `pos`, `isVonNBounded` and `contMDiff`. The last field asks that `fun b ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) b (inner b)` is `ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n`. The definitions `Bundle.ContMDiffRiemannianMetric.toContinuousRiemannianMetric` and `Bundle.ContMDiffRiemannianMetric.toRiemannianMetric` forget the smoothness. With `RiemannianBundle E := ⟨g.toRiemannianMetric⟩`, an instance gives `IsContMDiffRiemannianBundle IB n F E`.

<?decl Bundle.ContMDiffRiemannianMetric?>
<?decl Bundle.ContMDiffRiemannianMetric.toRiemannianMetric?>
<?decl Bundle.ContMDiffRiemannianMetric.toContinuousRiemannianMetric?>
<?decl IsContMDiffRiemannianBundle?>
:::

The structure has no field for the continuity at $0$ of $v \mapsto g_b(v, v)$, which is condition 3 of a Riemannian metric in Section 2. The first theorem below proves it from the smoothness. The structure is data, not a class, for the reason of Section 2: the inner products give a norm on each fiber, and a type must not carry two norms. One registers a metric with the class `RiemannianBundle`, and then the fibers are inner product spaces. Two metrics $g$ and $c\,g$ with a constant $c > 0$ are different structures with the same topology on each fiber. A metric restricts to every open subset of $B$, and the sum of two metrics of class $C^n$ is a metric of class $C^n$.

Let now $M$ be a real manifold with model $I$ on $E$, such that each $T_xM$ is an inner product space by a class `RiemannianBundle`. Write $|v|$ for the norm of $v \in T_xM$.

**Definition (Length and Riemannian distance).** The length of a $C^1$ path $\gamma : [0, 1] \to M$ is
$$L(\gamma) = \int_0^1 |D\gamma(t)(1)| \, dt \in [0, \infty],$$
where $D\gamma(t)(1) \in T_{\gamma(t)}M$ is the velocity. The Riemannian distance $d_R(x, y)$ is the infimum of $L(\gamma)$ over the $C^1$ paths from $x$ to $y$, with the value $\infty$ if there is no such path.

**Definition (Riemannian manifold).** Let $M$ carry an extended distance $d$. Then $M$ is a Riemannian manifold if $d(x, y) = d_R(x, y)$ for all $x, y \in M$.

::: mathlib
`IsRiemannianManifold` · `Mathlib.Geometry.Manifold.Riemannian.Basic`

`IsRiemannianManifold I M` is a `Prop` class over `[PseudoEMetricSpace M]` and `[RiemannianBundle (fun x : M ↦ TangentSpace I x)]`. Its one field `IsRiemannianManifold.out` says `edist x y = Manifold.riemannianEDist I x y` for all `x y`. The distance `Manifold.riemannianEDist I x y` is the infimum over `γ : Path x y` with `ContMDiff` of order $1$ of the integral of `‖mfderiv γ t 1‖ₑ`. The class adds no data: to make the distance from a metric, use `EMetricSpace.ofRiemannianMetric`.

<?decl IsRiemannianManifold?>
<?decl IsRiemannianManifold.out?>
<?decl Manifold.riemannianEDist?>
<?decl EMetricSpace.ofRiemannianMetric?>
:::

The class is a condition and not a construction because a manifold often has a distance already, for example a normed space or a subset of one. A second distance from the metric would be a second instance on the same type. The class says that the two agree. The order of smoothness of the metric is a separate class, `IsContMDiffRiemannianBundle`, so that a statement can ask for the order it needs. The file header of `Mathlib.Geometry.Manifold.Riemannian.Basic` gives the standard list of hypotheses for a $C^\infty$ Riemannian manifold. It has `EMetricSpace M`, `IsManifold I ∞ M`, `RiemannianBundle`, `IsContMDiffRiemannianBundle I ∞ E` for the tangent bundle, and `IsRiemannianManifold I M`.

### Theorems and proofs

**Theorem (Smooth metrics are metrics).** Let $g$ be a Riemannian metric of class $C^n$ on $E$. Then $b \mapsto g_b$ is continuous, and for each $b$ the map $v \mapsto g_b(v, v)$ is continuous on $E_b$. So $g$ is a continuous Riemannian metric in the sense of Section 2.

*Proof.* A $C^n$ map is continuous (Chapter 3), so the section $b \mapsto g_b$ is continuous. Fix $b$, and let $e$ be the trivialization of the atlas at $b$. By Section 2, $\varepsilon = e_b : E_b \to F$ is a continuous linear isomorphism with continuous inverse. Put $h(x, y) = g_b(\varepsilon^{-1} x, \varepsilon^{-1} y)$ for $x, y \in F$. Then $h$ is bilinear. Each $h(x, \cdot)$ is continuous, and $x \mapsto h(x, \cdot)$ is the composite of $\varepsilon^{-1}$, of the continuous linear map $g_b : E_b \to L(E_b, \mathbb{R})$ and of the map $L(E_b, \mathbb{R}) \to L(F, \mathbb{R})$, $\ell \mapsto \ell \circ \varepsilon^{-1}$. So $h$ is a continuous bilinear map on the normed space $F$, and $|h(x, x)| \le \|h\| \|x\|^2$. Hence $x \mapsto h(x, x)$ is continuous on $F$. Now $g_b(v, v) = h(\varepsilon v, \varepsilon v)$, the composite of two continuous maps. In particular it is continuous at $0$, which is condition 3 of Section 2. The other conditions are the same. $\square$

Mathlib proves the continuity at $0$ in `Bundle.ContinuousRiemannianMetric.toRiemannianMetric` in the same way, with the trivialization at $b$.

**Theorem (The Riemannian distance).** Let $M$ be a real manifold of class $C^1$ with inner products on its tangent spaces. Then for all $x, y, z \in M$:

1. $d_R(x, x) = 0$;
2. $d_R(x, y) = d_R(y, x)$;
3. $d_R(x, z) \le d_R(x, y) + d_R(y, z)$.

*Proof.* (1) The constant path at $x$ is $C^1$ with velocity $0$, so its length is $0$.

(2) For a $C^1$ path $\gamma$ from $x$ to $y$, the path $\bar\gamma(t) = \gamma(1 - t)$ is $C^1$ from $y$ to $x$, with $D\bar\gamma(t)(1) = -D\gamma(1 - t)(1)$ by the chain rule of Chapter 4. The substitution $s = 1 - t$ gives $L(\bar\gamma) = L(\gamma)$. So the two infima are over the same set of values.

(3) Fix a $C^\infty$ map $\varphi : [0, 1] \to [0, 1]$ that is nondecreasing, $0$ on $[0, 1/3]$ and $1$ on $[2/3, 1]$. For a $C^1$ path $\gamma$, the path $\gamma \circ \varphi$ is $C^1$ with the same ends, and it is constant near $0$ and near $1$. Its velocity at $t$ is $\varphi'(t)\, D\gamma(\varphi(t))(1)$ with $\varphi'(t) \ge 0$, so the substitution $s = \varphi(t)$ gives
$$L(\gamma \circ \varphi) = \int_0^1 |D\gamma(\varphi(t))(1)|\, \varphi'(t)\, dt = \int_0^1 |D\gamma(s)(1)|\, ds = L(\gamma).$$
So $d_R$ is also the infimum over the paths that are constant near their ends. Let $r > d_R(x, y) + d_R(y, z)$. If the right side is $\infty$ there is nothing to prove. Otherwise choose such paths $\gamma_1$ from $x$ to $y$ and $\gamma_2$ from $y$ to $z$ with $L(\gamma_1) + L(\gamma_2) < r$. Put $\gamma(t) = \gamma_1(2t)$ for $t \le 1/2$ and $\gamma(t) = \gamma_2(2t - 1)$ for $t \ge 1/2$. Near $t = 1/2$ both pieces are constant with value $y$, so $\gamma$ is $C^1$. The substitutions $s = 2t$ and $s = 2t - 1$ give $L(\gamma) = L(\gamma_1) + L(\gamma_2) < r$. So $d_R(x, z) < r$ for every such $r$. $\square$

The reparametrization in (3) is needed: the two pieces of a concatenation of arbitrary $C^1$ paths can meet with two different velocities, and the result is then not $C^1$. Mathlib proves this step as `exists_lt_locally_constant_of_riemannianEDist_lt`.

**Theorem (Inner product spaces).** Let $F$ be a real inner product space, with the trivial model and the constant metric $g_x = \langle \cdot, \cdot \rangle$ for each $x \in F$. Then $g$ is an analytic Riemannian metric, and $F$ with the distance $\|x - y\|$ is a Riemannian manifold.

*Proof.* The bundle of bilinear forms on $TF$ has the identity as its trivialization, so the section $x \mapsto g_x$ is a constant map in this trivialization, and it is analytic. The set $\{v : \langle v, v \rangle < 1\}$ is the open unit ball, which is bounded. So $g$ is a metric of class $\omega$.

Let $\gamma$ be a $C^1$ path from $x$ to $y$. By the fundamental theorem of calculus of Volume 18, $y - x = \int_0^1 \gamma'(t)\, dt$, and the norm of an integral is at most the integral of the norm. So
$$\|y - x\| \le \int_0^1 \|\gamma'(t)\|\, dt = L(\gamma),$$
and $\|y - x\| \le d_R(x, y)$. The segment $\sigma(t) = x + t(y - x)$ is $C^1$ with $\sigma'(t) = y - x$, so $L(\sigma) = \|y - x\|$ and $d_R(x, y) \le \|y - x\|$. $\square$

::: mathlib
`IsRiemannianManifold` · `Mathlib.Geometry.Manifold.Riemannian.Basic`

The metric of the theorem is `riemannianMetricVectorSpace F`, a `ContMDiffRiemannianMetric 𝓘(ℝ, F) ω F` on the tangent bundle. An instance registers it with `RiemannianBundle`, and the instance `instIsRiemannianManifoldModelWithCornersSelfReal` is the theorem: `IsRiemannianManifold 𝓘(ℝ, F) F`. Its proof uses `lintegral_fderiv_lineMap_eq_edist` for the length of the segment. The axioms of the distance are `Manifold.riemannianEDist_self`, `Manifold.riemannianEDist_comm` and `Manifold.riemannianEDist_triangle`.

<?decl riemannianMetricVectorSpace?>
<?decl instIsRiemannianManifoldModelWithCornersSelfReal?>
<?decl lintegral_fderiv_lineMap_eq_edist?>
<?decl Manifold.riemannianEDist_self?>
<?decl Manifold.riemannianEDist_comm?>
<?decl Manifold.riemannianEDist_triangle?>
:::

### Examples

**Example (A scaled metric).** Let $c > 0$ and $g_x = c \langle \cdot, \cdot \rangle$ on $F = \mathbb{R}^m$. It is a metric of class $\omega$, as in the last theorem. The length of a path is $\sqrt{c}$ times its length for the constant metric, so $d_R(x, y) = \sqrt{c}\, \|x - y\|$. With the distance of the norm, $\mathbb{R}^m$ is a Riemannian manifold for $g$ only if $c = 1$. With the distance $\sqrt{c}\, \|x - y\|$ it is a Riemannian manifold for every $c$. So `IsRiemannianManifold` depends on both the metric and the distance.

**Example (The upper half plane).** Let $M = \{(u, w) \in \mathbb{R}^2 : w > 0\}$, an open subset of $\mathbb{R}^2$ with the trivial model. Put $g_{(u, w)}(v, v') = \langle v, v' \rangle / w^2$. The map $(u, w) \mapsto 1/w^2$ is analytic on $M$, so $g$ is a metric of class $\omega$. The vertical path $\gamma(t) = (0, a + t(b - a))$ with $0 < a < b$ has length
$$\int_0^1 \frac{b - a}{a + t(b - a)}\, dt = \operatorname{log}(b / a).$$
Every $C^1$ path $\gamma = (\gamma_1, \gamma_2)$ from $(0, a)$ to $(0, b)$ is at least as long, because its length is at least $\int_0^1 |\gamma_2'(t)| / \gamma_2(t)\, dt \ge \operatorname{log}(b / a)$. So $d_R((0, a), (0, b)) = \operatorname{log}(b / a)$. As $a \to 0$ this tends to $\infty$, while the Euclidean distance of the ends stays below $b$. So the distance of $\mathbb{R}^2$ restricted to $M$ does not make $M$ a Riemannian manifold for $g$. The distance `EMetricSpace.ofRiemannianMetric` does, and it has the same topology as $M$.

**Example (A Riemannian metric of class $C^0$ only).** On $B = \mathbb{R}$ with the trivial bundle $\mathbb{R} \times \mathbb{R}$, put $g_t(v, w) = (1 + |t|)\, v w$. Conditions 1 and 2 hold, and $t \mapsto 1 + |t|$ is continuous, so $g$ is of class $C^0$. It is not of class $C^1$, because $t \mapsto 1 + |t|$ is not differentiable at $0$. The theorems of this section that need only a continuous metric, such as the triangle inequality, apply to it.

**Counterexample (A positive form that is not a metric).** Let $E$ be the trivial bundle over a point with fiber $\ell^2$, and $g(v, w) = \sum_n v_n w_n / n^2$, as in Section 2. This $g$ is smooth in $b$, symmetric and positive, but condition 2 fails. So it is not a `ContMDiffRiemannianMetric`. The field `isVonNBounded` is the only condition that excludes it.

### The library around it

The module `Mathlib.Geometry.Manifold.Riemannian.PathELength` defines `Manifold.pathELength I γ a b`, the length of `γ` on `Icc a b`, and proves `Manifold.riemannianEDist_le_pathELength`. The module `Mathlib.Geometry.Manifold.Riemannian.Basic` proves that the Riemannian distance defines the topology of $M$ on a regular space, and so builds `PseudoEMetricSpace.ofRiemannianMetric` and `EMetricSpace.ofRiemannianMetric`, with the topology equal by definition to the topology of $M$.

::: mathlib
`ContMDiff.inner_bundle` · `Mathlib.Geometry.Manifold.VectorBundle.Riemannian`

`ContMDiff.inner_bundle` says that if $v$ and $w$ are $C^n$ sections of a bundle with a $C^n$ metric, then $b \mapsto g_b(v(b), w(b))$ is a $C^n$ real function. The proof applies `ContMDiff.clm_bundle_apply` of Section 4 twice. The forms at a point, within a set and on a set exist too, and the `MDifferentiable` forms.

<?decl ContMDiff.inner_bundle?>
<?decl Manifold.pathELength?>
<?decl Manifold.riemannianEDist_le_pathELength?>
<?decl PseudoEMetricSpace.ofRiemannianMetric?>
:::

Common errors of a learner:

- Declaring `[IsRiemannianManifold I M]` without `[RiemannianBundle (fun x : M ↦ TangentSpace I x)]`. The class needs the norms on the tangent spaces.
- Expecting `IsContinuousRiemannianBundle` from `IsContMDiffRiemannianBundle I n E`. Lean cannot guess `n`, so the header of `Mathlib.Geometry.Manifold.Riemannian.Basic` asks to add both.
- Using `EMetricSpace.ofRiemannianMetric` as an instance on a type with a distance, such as a normed space. It gives a second distance; use the class `IsRiemannianManifold` instead.

### Exercises

1. (A) Show that the sum of two Riemannian metrics of class $C^n$ on $E$ is one, and that so is $c\, g$ for a constant $c > 0$. Which field of `Bundle.ContMDiffRiemannianMetric` needs an argument beyond linearity?
2. (A) Compute the length of the path $\gamma(t) = (\cos(\pi t), \sin(\pi t))$ in $\mathbb{R}^2$ with the constant metric, and compare it with the distance of its ends.
3. (B) Let $g$ be a metric of class $C^n$ and $f : B \to \mathbb{R}$ a $C^n$ function with $f > 0$. Prove that $f g$ is a metric of class $C^n$. Hint: in a trivialization, the section $f g$ is the product of $f$ and the section $g$.
4. (C) In the upper half plane of the examples, the horizontal segment from $(0, 1)$ to $(1, 1)$ has length $1$. Compute the length of the arc of the circle with center $(1/2, 0)$ from $(0, 1)$ to $(1, 1)$, and show that it is less than $1$. Hint: with $u = 1/2 + r\cos\theta$ and $w = r\sin\theta$, the length is $\int d\theta / \sin\theta$.
5. (B) Let $M$ be a Riemannian manifold and $x, y \in M$ two points that no $C^1$ path joins. Show that $d(x, y) = \infty$. Give an example with $M$ the disjoint union of two copies of $\mathbb{R}$, as in Chapter 2.
6. (B) Prove that `IsRiemannianManifold` holds for $\mathbb{R}$ with the distance $|x - y|$ and the metric $g_t(v, w) = v w$, without the general theorem. Hint: a $C^1$ path $\gamma$ from $x$ to $y$ has $|y - x| = |\int_0^1 \gamma'| \le \int_0^1 |\gamma'|$.
7. (C) Let $M$ be a Riemannian manifold and $U \subseteq M$ open. Show that the Riemannian distance of $U$, with the restricted metric, is at least the distance of $M$ restricted to $U$. Give an example where the two differ. Hint: take $U = \mathbb{R}^2 \setminus \{(0, w) : w \le 0\}$ and two points on the two sides of the removed half line.
8. (C) For the metric $g_t(v, w) = (1 + |t|)\, v w$ on $\mathbb{R}$, compute $d_R(0, x)$ for $x > 0$. Hint: a path from $0$ to $x$ covers $[0, x]$, and the monotone path is the shortest.

### Notes and history

The metrics carry the name of Bernhard Riemann. The distance as the infimum of the lengths of paths is the classical definition. The headers of the three modules of this section name Sébastien Gouëzel as author. The documentation of `Mathlib.Geometry.Manifold.Riemannian.PathELength` remarks that `riemannianEDist` does not use the inner product, so the same definition covers Finsler manifolds.

### Reference

<?reference?>
