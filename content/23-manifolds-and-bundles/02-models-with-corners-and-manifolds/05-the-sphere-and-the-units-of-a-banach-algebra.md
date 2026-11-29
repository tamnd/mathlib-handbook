---
title: The sphere and the units of a Banach algebra
kind: theory
modules:
  - Mathlib.Geometry.Manifold.Instances.Sphere
  - Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
explains:
  E3: [EuclideanSpace.instIsManifoldSphere, Units.instLieGroupModelWithCornersSelf]
  E2: [stereoToFun, stereoInvFunAux, stereoInvFun, stereoInvFunAux_mem, stereo_left_inv, stereo_right_inv, contDiffOn_stereoToFun, contDiff_stereoInvFunAux, stereographic'_source, stereographic'_target, EuclideanSpace.instChartedSpaceSphere, sphere_ext_iff, contMDiff_coe_sphere]
  E1: auto
lower:
  contMDiff_coe_sphere: "an API lemma of the instance EuclideanSpace.instIsManifoldSphere, the smoothness of the inclusion from contDiff_stereoInvFunAux"
families: []
requires: [V23.C01, V16.C02, V16.C06, V16.C07, V17.C04, V17.C07]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The sphere and the units of a Banach algebra

### Overview

Section 3 named two standard manifolds of Mathlib without proof: the unit sphere of a Euclidean space and the group of units of a Banach algebra. This section proves both. The sphere is an analytic manifold, with the stereographic projections as charts. The proof checks the two formulas of the projection and its inverse, and then reads the changes of charts as compositions of analytic maps. The units $R^\times$ of a complete normed algebra $R$ form an open subset of $R$, so they are a manifold with one chart. Multiplication and inversion are $C^n$ in this chart, so $R^\times$ is a Lie group. The general linear group of a Banach space is the main example.

### Definitions

Let $E$ be a real inner product space and $S = \{x \in E : \|x\| = 1\}$ its unit sphere, with the induced topology. For a unit vector $v$, write $v^\perp$ for the orthogonal complement of $\mathbb{R} v$ and $p_v$ for the orthogonal projection onto $v^\perp$ of Volume 16, Chapter 7. Each $x \in E$ is $x = p_v(x) + \langle v, x \rangle v$.

**Definition (Stereographic projection).** Let $v \in S$. The *stereographic projection* from $v$ is the map $\sigma_v : S \setminus \{v\} \to v^\perp$,
$$\sigma_v(x) = \frac{2}{1 - \langle v, x \rangle}\, p_v(x).$$
Its candidate inverse is $\tau_v : v^\perp \to E$,
$$\tau_v(w) = \frac{1}{\|w\|^2 + 4}\big(4w + (\|w\|^2 - 4)v\big).$$

The line through $v$ and $x$ meets the hyperplane $\{y : \langle v, y \rangle = -1\}$ at the point $\sigma_v(x) - v$ (Exercise 3), so $\sigma_v$ is the projection from $v$ onto the tangent hyperplane at $-v$, read in $v^\perp$. For $x \in S$, $\langle v, x \rangle = 1$ holds only for $x = v$, by the case of equality in the inequality of Cauchy and Schwarz. So $\sigma_v$ is defined on all of $S \setminus \{v\}$.

::: mathlib
`stereoToFun` · `Mathlib.Geometry.Manifold.Instances.Sphere`

`stereoToFun v` is the formula of $\sigma_v$ on all of `E`, with values in `(ℝ ∙ v)ᗮ`. `stereoInvFunAux v` is the formula of $\tau_v$ on `E`, and `stereoInvFun hv` is its restriction to `(ℝ ∙ v)ᗮ` with values in the sphere, under `hv : ‖v‖ = 1`. The partial homeomorphism is `stereographic hv`, with the source `{v}ᶜ` and the target `univ`.

<?decl stereoToFun?>
<?decl stereoInvFun?>
<?decl stereographic?>
:::

### Theorems and proofs

**Lemma (The inverse of the projection).** Let $v \in S$. Then $\tau_v$ maps $v^\perp$ into $S \setminus \{v\}$, $\sigma_v(\tau_v(w)) = w$ for $w \in v^\perp$, and $\tau_v(\sigma_v(x)) = x$ for $x \in S \setminus \{v\}$. So $\sigma_v$ is a homeomorphism from $S \setminus \{v\}$ onto $v^\perp$.

*Proof.* Let $w \in v^\perp$ and put $q = \|w\|^2$. Since $w \perp v$ and $\|v\| = 1$, $\|4w + (q - 4)v\|^2 = 16q + (q - 4)^2 = (q + 4)^2$. So $\|\tau_v(w)\| = 1$. Also $\langle v, \tau_v(w) \rangle = (q - 4)/(q + 4) < 1$, so $\tau_v(w) \neq v$. Then $1 - \langle v, \tau_v(w) \rangle = 8/(q + 4)$ and $p_v(\tau_v(w)) = 4w/(q + 4)$. So $\sigma_v(\tau_v(w)) = \frac{2(q + 4)}{8} \cdot \frac{4w}{q + 4} = w$.

Let $x \in S \setminus \{v\}$. Put $t = \langle v, x \rangle$ and $p = p_v(x)$, so $x = p + tv$ and $\|p\|^2 = 1 - t^2$, with $t < 1$. Then $w = \sigma_v(x) = 2p/(1 - t)$ has $\|w\|^2 = 4(1 - t^2)/(1 - t)^2 = 4(1 + t)/(1 - t)$. So $\|w\|^2 + 4 = 8/(1 - t)$ and $\|w\|^2 - 4 = 8t/(1 - t)$. This gives $\tau_v(w) = \frac{1 - t}{8}\big(\frac{8p}{1 - t} + \frac{8t}{1 - t} v\big) = p + tv = x$.

The map $\sigma_v$ is continuous on $S \setminus \{v\}$, since $p_v$ and the inner product are continuous and $1 - \langle v, x \rangle \neq 0$ there. The map $\tau_v$ is continuous, since $\|w\|^2 + 4 > 0$. The set $S \setminus \{v\}$ is open in $S$. So $\sigma_v$ is a partial homeomorphism of $S$ onto $v^\perp$ with the source $S \setminus \{v\}$ and the target $v^\perp$. $\square$

::: mathlib
`stereo_left_inv` · `Mathlib.Geometry.Manifold.Instances.Sphere`

The three claims are `stereoInvFunAux_mem`, `stereo_right_inv` and `stereo_left_inv`. The analytic forms of the two formulas are `contDiffOn_stereoToFun`, on the set `{x | innerSL ℝ v x ≠ 1}`, and `contDiff_stereoInvFunAux`, for every order.

<?decl stereo_left_inv?>
<?decl stereo_right_inv?>
<?decl stereoInvFunAux_mem?>
<?decl contDiffOn_stereoToFun?>
<?decl contDiff_stereoInvFunAux?>
:::

**Theorem (The sphere is an analytic manifold).** Let $E$ be a real inner product space of dimension $n + 1$, and $S$ its unit sphere. For each $v \in S$, fix a linear isometry $U_v : v^\perp \to \mathbb{R}^n$. The charts $\psi_v = U_v \circ \sigma_v$, with the chart $\psi_{-x}$ at $x$, make $S$ a $C^\omega$ manifold with the model $\mathcal{R}^n$.

*Proof.* The space $v^\perp$ has dimension $n$, so a linear isometry $U_v$ exists. This is a well known consequence of the process of Gram and Schmidt: two real inner product spaces of the same finite dimension are isometric. By the lemma, $\psi_v$ is a partial homeomorphism with the source $S \setminus \{v\}$ and the target $\mathbb{R}^n$. The point $x$ is in the source of $\psi_{-x}$, since $x \neq -x$. So the charts make $S$ a charted space over $\mathbb{R}^n$.

Let $v, v' \in S$. The change of charts $\psi_v^{-1} \gg \psi_{v'}$ is the map $y \mapsto U_{v'}(\sigma_{v'}(\tau_v(U_v^{-1}(y))))$, on the set of $y$ with $\tau_v(U_v^{-1}(y)) \neq v'$. Its source is open, since it is the preimage of $\{x \in E : \langle v', x \rangle \neq 1\}$ under a continuous map. Each factor is analytic. The isometries are continuous linear maps. The map $\tau_v$ is built from the inner product, sums, scalar products and $s \mapsto 1/s$ on $s > 0$. The formula of $\sigma_{v'}$ on $E$ is built from $p_{v'}$, the inner product and $s \mapsto 1/s$ on $s \neq 0$, and it is analytic on the open set $\{\langle v', x \rangle \neq 1\}$. By the composition of analytic maps of Volume 17, Chapter 7, Section 3, the change of charts is analytic on its open source, so it is $C^\omega$ there. The inverse change of charts is $\psi_{v'}^{-1} \gg \psi_v$, which is of the same form. So every change of charts is in the groupoid $G_\omega(\mathcal{R}^n)$ of Section 1. $\square$

::: mathlib
`EuclideanSpace.instIsManifoldSphere` · `Mathlib.Geometry.Manifold.Instances.Sphere`

`EuclideanSpace.instIsManifoldSphere` is an instance `IsManifold (𝓡 n) ω (sphere (0 : E) 1)` under `[Fact (finrank ℝ E = n + 1)]`. The charted space is `EuclideanSpace.instChartedSpaceSphere`, with the charts `stereographic' n v` and the chart `stereographic' n (-v)` at `v`. The isometry $U_v$ is the `repr` of `OrthonormalBasis.fromOrthogonalSpanSingleton n`. The proof applies `isManifold_of_contDiffOn` and composes `contDiffOn_stereoToFun` with `contDiff_stereoInvFunAux`. The lemma `sphere_ext_iff` turns the condition $x \neq v'$ into $\langle v', x \rangle \neq 1$. An unnamed instance covers the sphere of `EuclideanSpace ℝ (Fin (n + 1))` directly.

<?decl EuclideanSpace.instIsManifoldSphere?>
<?decl EuclideanSpace.instChartedSpaceSphere?>
<?decl stereographic'_source?>
<?decl stereographic'_target?>
<?decl sphere_ext_iff?>
:::

**Proposition (The inclusion of the sphere).** The inclusion $\iota : S \to E$ is $C^m$ for every order $m$, for the model $\mathcal{R}^n$ on $S$ and the trivial model on $E$, in the sense of Chapter 3.

*Proof.* The map $\iota$ is continuous. Let $x \in S$. The chart of $E$ is the identity, and the chart of $S$ at $x$ is $\psi_{-x}$ with the target $\mathbb{R}^n$. Read in these charts, $\iota$ is the map $y \mapsto \tau_{-x}(U_{-x}^{-1}(y))$ on $\mathbb{R}^n$. The map $U_{-x}^{-1}$ is continuous and linear, and $\tau_{-x}$ is analytic on $E$, as in the proof of the theorem. So the composite is $C^m$ on $\mathbb{R}^n$ for every $m$. $\square$

::: mathlib
`contMDiff_coe_sphere` · `Mathlib.Geometry.Manifold.Instances.Sphere`

`contMDiff_coe_sphere` states `ContMDiff (𝓡 n) 𝓘(ℝ, E) m (Subtype.val : sphere (0 : E) 1 → E)` for every `m`, under `[Fact (finrank ℝ E = n + 1)]`. Its proof uses `contDiff_stereoInvFunAux`, as above.

<?decl contMDiff_coe_sphere?>
:::

Let $R$ be a complete normed ring and a normed algebra over $\mathbb{K}$. Its group of units $R^\times$ is an open subset of $R$ (`Units.isOpen`, Volume 16, Chapter 2), and the inclusion $R^\times \to R$ is a homeomorphism onto it. Section 3 makes $R^\times$ a manifold with one chart, the inclusion, and the trivial model of $R$.

**Theorem (The units form a Lie group).** For every order $n$, the maps $(a, b) \mapsto ab$ from $R^\times \times R^\times$ to $R^\times$ and $a \mapsto a^{-1}$ from $R^\times$ to $R^\times$ are $C^n$ when read in the chart. So $R^\times$ is a Lie group with the trivial model of $R$.

*Proof.* The chart of $R^\times$ is the inclusion, and the chart of $R^\times \times R^\times$ is the product of the inclusions. Read in these charts, the multiplication is the restriction to the open set $R^\times \times R^\times$ of the map $(a, b) \mapsto ab$ on $R \times R$. This map is continuous and bilinear, so it is $C^n$ for every $n$ by Volume 17, Chapter 4. Read in the chart, the inversion is the restriction to $R^\times$ of the map $\mathrm{inv} : R \to R$ that sends a unit to its inverse and the other elements to $0$. By Volume 17, Chapter 4, Section 3, this map is $C^n$ at every unit, for every $n$, since $R$ is complete. Its derivative at $a$ is $h \mapsto -a^{-1} h a^{-1}$ (Volume 17, Chapter 2, Section 2). So both maps are $C^n$ on the open sets where they are read. Chapter 3 shows that a map between manifolds that is $C^n$ in charts is a $C^n$ map, and Chapter 8, Section 3 defines a Lie group as a group with a $C^n$ manifold structure where multiplication and inversion are $C^n$ maps. $\square$

::: mathlib
`Units.instLieGroupModelWithCornersSelf` · `Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra`

The instance `Units.instLieGroupModelWithCornersSelf` gives `LieGroup 𝓘(𝕜, R) n Rˣ` under `[NormedRing R] [CompleteSpace R] [NormedAlgebra 𝕜 R]`. The proof reduces both fields to `R` with `ContMDiff.of_comp_isOpenEmbedding` and `Units.isOpenEmbedding_val`, and applies `contDiff_mul` and `contDiffAt_ringInverse`. The map $\mathrm{inv}$ of the proof is `Ring.inverse`. The chart of `Units.instChartedSpace` is `Topology.IsOpenEmbedding.singletonChartedSpace`.

<?decl Units.instLieGroupModelWithCornersSelf?>
<?decl LieGroup?>
<?decl contDiffAt_ringInverse?>
<?decl Ring.inverse?>
:::

### Examples

**Example (The circle).** Take $E = \mathbb{R}^2$, $n = 1$ and $v = (0, 1)$. Then $v^\perp = \mathbb{R} \times \{0\}$ and $p_v(u, s) = (u, 0)$, so $\sigma_v(u, s) = 2u/(1 - s)$, read in $\mathbb{R}$. This is twice the chart $\sigma_N$ of Chapter 1, Section 1. The inverse is $\tau_v(w) = (4w, w^2 - 4)/(w^2 + 4)$. The change of charts between $\sigma_v$ and $\sigma_{-v}$ is $w \mapsto 4/w$ on $w \neq 0$, an analytic map.

**Example (The sphere of dimension $2$).** Take $E = \mathbb{R}^3$ and the north pole $v = (0, 0, 1)$. The projection is $\sigma_v(a, b, c) = \frac{2}{1 - c}(a, b)$, a homeomorphism from $S^2 \setminus \{v\}$ onto $\mathbb{R}^2$. The chart of Mathlib at the south pole $-v$ is this projection from $v$. The instance gives `IsManifold (𝓡 2) ω (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)`.

**Example (Invertible matrices).** Let $R$ be the algebra of $d \times d$ real matrices with the operator norm. It is complete, since it has finite dimension. Its units form the group $\mathrm{GL}_d(\mathbb{R})$ of invertible matrices, an open subset of $\mathbb{R}^{d^2}$ and a Lie group of dimension $d^2$. Read in the chart, the inversion is $A \mapsto A^{-1}$, whose entries are rational functions of the entries of $A$ by the rule of Cramer.

**Example (The general linear group of a Banach space).** Let $V$ be a Banach space over $\mathbb{K}$. The continuous linear maps $V \to V$ form a complete normed algebra, and its units are the invertible continuous linear maps. By the theorem, they form a Lie group modelled on the space of continuous linear maps. The docstring examples of the module state this as `LieGroup 𝓘(𝕜, V →L[𝕜] V) n (V →L[𝕜] V)ˣ`, and the action on $V$ is $C^n$.

**Counterexample (Inversion outside the units).** Take $R = \mathbb{R}$. The map $\mathrm{inv}$ of the proof sends $t \neq 0$ to $1/t$ and $0$ to $0$. It is not continuous at $0$, so it is not $C^n$ on $\mathbb{R}$. This is why the theorem reads the inversion on the open set $R^\times$ only, where $\mathrm{inv}$ is $C^n$ at every point.

### The library around it

The sphere module also proves that the inclusion of the sphere in $E$ is analytic (`contMDiff_coe_sphere`, proved above), that the antipodal map is analytic (`contMDiff_neg_sphere`), and that the unit circle of $\mathbb{C}$ is a Lie group with the model $\mathcal{R}^1$. The units module shows that a smooth action of $R$ on a manifold restricts to a smooth action of $R^\times$ (`Units.contMDiffSMul`). Chapter 8, Section 3 studies Lie groups and their Lie algebras.

Common errors of a learner:

- Writing the sphere of `EuclideanSpace ℝ (Fin n)` with the model `𝓡 n`. The sphere of $\mathbb{R}^{n+1}$ has the model `𝓡 n`, and the instance for a general `E` asks for `[Fact (finrank ℝ E = n + 1)]`.
- Expecting the sphere to be a manifold of class `∞` only. The instance has the order `ω`, and `IsManifold.of_le` lowers it.
- Forgetting `[CompleteSpace R]` for the Lie group of units. The proof of the smoothness of the inversion needs it.

### Exercises

1. (A) Check the identity $\|4w + (q - 4)v\|^2 = (q + 4)^2$ of the lemma, for $w \perp v$, $\|v\| = 1$ and $q = \|w\|^2$.
2. (A) Compute the change of charts $\sigma_{-v} \circ \sigma_v^{-1}$ on $v^\perp \setminus \{0\}$ in general, and show that it is $w \mapsto 4w/\|w\|^2$.
3. (B) Let $x \in S \setminus \{v\}$. Show that the point $\sigma_v(x) - v$ lies on the line through $v$ and $x$ and on the hyperplane $\{y : \langle v, y \rangle = -1\}$. Hint: write it as $v + s(x - v)$ with $s = 2/(1 - \langle v, x \rangle)$.
4. (B) Show that the antipodal map $x \mapsto -x$ of $S$ is a structomorphism for the groupoid $G_\omega(\mathcal{R}^n)$. Hint: compute $\psi_{-v} \circ (-\mathrm{id}) \circ \psi_v^{-1}$.
5. (A) Show that the map $a \mapsto a^{-1}$ on $\mathrm{GL}_2(\mathbb{R})$ is $C^\infty$, with the formula of the inverse of a $2 \times 2$ matrix.
6. (B) Let $R$ be a complete normed algebra. Show that the inclusion $R^\times \to R$ and the map $a \mapsto (a, a^{-1})$ from $R^\times$ to $R \times R$ are $C^n$ in charts. Show that the image of the second map is the closed set $\{(a, b) : ab = ba = 1\}$.
7. (B) Show that the group $\mathbb{C}^\times$ is a Lie group over $\mathbb{C}$ with the trivial model of $\mathbb{C}$, as the units of the complete normed algebra $\mathbb{C}$. Compute the derivative of the inversion at $a$.
8. (C) Let $R$ be a complete normed algebra and $a \in R^\times$. Show that the left multiplication $b \mapsto ab$ is a structomorphism of $R^\times$ for $G_\omega$ of the trivial model.

### Notes and history

The stereographic projection is classical. The proof of Mathlib avoids the explicit formula of the changes of charts: it composes the analytic formula of $\sigma_{v'}$ on an open subset of $E$ with the analytic formula of $\tau_v$ on $v^\perp$. The general linear group of a Banach space is a Lie group modelled on a Banach space of operators, so the theory of Lie groups in Mathlib starts with an infinite dimensional example.

### Reference

<?reference?>
