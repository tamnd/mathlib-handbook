---
title: Polars and the seminorms of a weak topology
kind: theory
modules:
  - Mathlib.Analysis.LocallyConvex.Polar
  - Mathlib.Analysis.LocallyConvex.WeakDual
  - Mathlib.Analysis.LocallyConvex.WeakOperatorTopology
explains:
  E3: [LinearMap.polar]
  E2: [LinearMap.polar_eq_iInter, LinearMap.polar_isClosed, LinearMap.subset_bipolar, LinearMap.toSeminorm, LinearMap.toSeminormFamily, LinearMap.hasBasis_weakBilin, WeakBilin.locallyConvexSpace, LinearMap.rightDualEquiv, LinearMap.leftDualEquiv, ContinuousLinearMapWOT.withSeminorms]
  E1: auto
lower:
  LinearMap.polar_eq_iInter: "the form of the definition LinearMap.polar as an intersection of sets, the first step of the proof of LinearMap.polar_isClosed"
  LinearMap.polar_isClosed: "a first property of the definition LinearMap.polar, a direct consequence of LinearMap.polar_eq_iInter"
  LinearMap.subset_bipolar: "a first property of the definition LinearMap.polar with a proof of one line; the full bipolar theorem needs the separation theorem and is not in this module"
  LinearMap.toSeminorm: "a building block of LinearMap.toSeminormFamily: the seminorm of a single linear functional"
  LinearMap.toSeminormFamily: "the family of seminorms behind LinearMap.weakBilin_withSeminorms, a tool to apply the theory of seminorms to WeakBilin"
  LinearMap.hasBasis_weakBilin: "a consequence of LinearMap.weakBilin_withSeminorms: it states the basis of neighborhoods of 0 that the seminorms give"
  WeakBilin.locallyConvexSpace: "a consequence of LinearMap.weakBilin_withSeminorms and WithSeminorms.toLocallyConvexSpace, stated as an instance"
  LinearMap.rightDualEquiv: "the bundled form of LinearMap.dualEmbedding_surjective and LinearMap.dualEmbedding_injective_of_separatingRight"
  LinearMap.leftDualEquiv: "the form of LinearMap.rightDualEquiv for the flipped pairing LinearMap.flip"
  ContinuousLinearMapWOT.withSeminorms: "the analogue of LinearMap.weakBilin_withSeminorms for the weak operator topology ContinuousLinearMapWOT"
families: []
requires: [V07, V13, V14, V16.C01, V16.C05, V16.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Polars and the seminorms of a weak topology

### Overview

Section 4 of this chapter introduced weak topologies and polars and listed the library. This section proves the first results about them. A bilinear pairing $B : E \times F \to \mathbb{K}$ gives two objects. The first object is a family of seminorms on $E$, the maps $x \mapsto |B(x, y)|$ for $y \in F$. The topology of this family is the weak topology $\sigma(E, F)$, so the theory of seminorms of Section 2 applies to it. In particular a weak topology is locally convex. The second object is the polar of a set. The polar of $s \subseteq E$ is the set of $y \in F$ with $|B(x, y)| \le 1$ for each $x \in s$. Polars are the tool of duality: they turn statements about neighborhoods of $0$ in $E$ into statements about bounded sets in $F$, and back.

The results fit together as follows. The definition of the polar as an intersection gives at once that the polar is closed for the weak topology $\sigma(F, E)$. The definition also gives that each set lies in the polar of its polar. The seminorms give a basis of neighborhoods of $0$ for the weak topology. From this basis comes the main theorem of the section: when $B$ separates the points of $F$, the continuous linear functionals on $(E, \sigma(E, F))$ are exactly the maps $x \mapsto B(x, y)$, so $F$ is the dual of $E$ for the weak topology. The same method describes the weak operator topology by seminorms.

### Definitions

In this section $\mathbb{K}$ is a normed field, $E$ and $F$ are vector spaces over $\mathbb{K}$, and $B : E \times F \to \mathbb{K}$ is bilinear. The flipped pairing $B^t : F \times E \to \mathbb{K}$ is $B^t(y, x) = B(x, y)$. The weak topology $\sigma(E, F)$ is the coarsest topology on $E$ for which each map $x \mapsto B(x, y)$ is continuous. The pairing *separates the points of $F$* if $B(x, y) = 0$ for all $x \in E$ implies $y = 0$.

**Definition (seminorm of a functional).** For a linear functional $f : E \to \mathbb{K}$, the seminorm of $f$ is $p_f(x) = |f(x)|$.

The map $p_f$ is a seminorm since $|f(x + x')| \le |f(x)| + |f(x')|$ and $|f(cx)| = |c|\,|f(x)|$. Its kernel is the kernel of $f$, so it is a norm only when $E$ has dimension at most $1$.

**Definition (seminorms of a pairing).** The family of seminorms of $B$ is $(p_y)_{y \in F}$, with $p_y(x) = |B(x, y)|$ for $x \in E$.

So $p_y$ is the seminorm of the functional $B(\cdot, y)$. This family is the bridge from weak topologies to the theory of seminorms of Sections 1 and 2.

::: mathlib
`LinearMap.toSeminormFamily` · `Mathlib.Analysis.LocallyConvex.WeakDual`

`LinearMap.toSeminorm f : Seminorm 𝕜 E` is $x \mapsto \|f x\|$, by `LinearMap.toSeminorm_apply`. `LinearMap.toSeminormFamily B : SeminormFamily 𝕜 E F` is the family indexed by $F$, with `LinearMap.toSeminormFamily_apply : (B.toSeminormFamily y) x = ‖(B x) y‖`.

<?decl LinearMap.toSeminormFamily?>
:::

**Definition (polar).** Let $s \subseteq E$. The *polar* of $s$ with respect to $B$ is
$$s^\circ = \{y \in F : |B(x, y)| \le 1 \text{ for all } x \in s\}.$$

The polar is the set of functionals $B(\cdot, y)$ that are bounded by $1$ on $s$. A neighborhood of $0$ in a normed space has a polar that is bounded in the dual, and a bounded set has a polar that is a neighborhood of $0$. So the polar exchanges the two kinds of sets. This is the absolute polar: some books use the condition $\operatorname{Re} B(x, y) \le 1$ instead, which gives a different set when $s$ is not balanced.

The first properties follow from the definition.

1. *Order.* If $s \subseteq t$, then $t^\circ \subseteq s^\circ$, since the condition for $t$ has more cases.
2. *Unions.* $(s \cup t)^\circ = s^\circ \cap t^\circ$, and in the same way the polar of a union of any family is the intersection of the polars.
3. *Small sets.* The polar of $\{0\}$ is all of $F$, since $B(0, y) = 0$. Each polar contains $0$.
4. *Large sets.* If $B$ separates the points of $F$ and $\mathbb{K}$ is nontrivially normed, the polar of $E$ is $\{0\}$. Indeed, if $B(x, y) \ne 0$ for some $x$, choose $c \in \mathbb{K}$ with $|c| > 1 / |B(x, y)|$. Then $|B(cx, y)| > 1$.
5. *Subspaces.* If $M$ is a subspace of $E$ and $\mathbb{K}$ is nontrivially normed, $M^\circ$ is the annihilator $\{y : B(x, y) = 0 \text{ for all } x \in M\}$. The argument is the one of property 4, applied to $cx \in M$.
6. *Convexity.* For $\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$, $s^\circ$ is absolutely convex. If $y_1, y_2 \in s^\circ$ and $|a| + |b| \le 1$, then $|B(x, a y_1 + b y_2)| \le |a| + |b| \le 1$ for $x \in s$.

::: mathlib
`LinearMap.polar` · `Mathlib.Analysis.LocallyConvex.Polar`

`LinearMap.polar B s : Set F` for `B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜` over a normed commutative ring `𝕜`, with `LinearMap.polar_mem_iff` as the defining property. The properties are `LinearMap.polar_antitone`, `LinearMap.polar_union` and `LinearMap.polar_iUnion`, `LinearMap.polar_zero`, `LinearMap.polar_univ` (under `B.SeparatingRight`), `LinearMap.polar_subMulAction` and `LinearMap.polar_AbsConvex`. For a space and its dual, `StrongDual.polar 𝕜 s` is the polar for `topDualPairing`.

<?decl LinearMap.polar?>
:::

### Theorems and proofs

**Proposition.** For each $s \subseteq E$,
$$s^\circ = \bigcap_{x \in s} \{y \in F : |B(x, y)| \le 1\}.$$

*Proof.* A point $y$ is in the right side if and only if $|B(x, y)| \le 1$ for each $x \in s$. This is the definition of $s^\circ$. $\square$

::: mathlib
`LinearMap.polar_eq_iInter` · `Mathlib.Analysis.LocallyConvex.Polar`

`LinearMap.polar_eq_iInter B : B.polar s = ⋂ x ∈ s, {y | ‖(B x) y‖ ≤ 1}`. The form `LinearMap.polar_eq_biInter_preimage` writes each set as the preimage of the closed unit disc under `B x`.

<?decl LinearMap.polar_eq_iInter?>
:::

**Proposition.** For each $s \subseteq E$, the polar $s^\circ$ is closed in $F$ for the weak topology $\sigma(F, E)$.

*Proof.* For $x \in s$, the map $y \mapsto B(x, y)$ is continuous for $\sigma(F, E)$, by the definition of this topology. The closed unit disc of $\mathbb{K}$ is closed. So its preimage $\{y : |B(x, y)| \le 1\}$ is closed. By the previous proposition, $s^\circ$ is an intersection of closed sets, so it is closed. $\square$

The topology $\sigma(F, E)$ is the weakest topology in which the proof works. So $s^\circ$ is closed for each topology on $F$ that is finer, for example for the norm topology on the dual of a normed space.

::: mathlib
`LinearMap.polar_isClosed` · `Mathlib.Analysis.LocallyConvex.Polar`

`LinearMap.polar_isClosed B s : IsClosed (X := WeakBilin B.flip) (B.polar s)`. The set is seen in the type `WeakBilin B.flip`, which is $F$ with the topology $\sigma(F, E)$.

<?decl LinearMap.polar_isClosed?>
:::

**Proposition.** For each $s \subseteq E$, the set $s$ lies in the polar of $s^\circ$ with respect to the flipped pairing $B^t$.

*Proof.* Let $x \in s$. For each $y \in s^\circ$, $|B^t(y, x)| = |B(x, y)| \le 1$. So $x$ is in the polar of $s^\circ$ for $B^t$. $\square$

The bipolar theorem states more: for a locally convex topology on $E$ that is compatible with the pairing, the polar of $s^\circ$ is the closed absolutely convex hull of $s$. Its proof needs the separation theorem of Chapter 5. The inclusion of this proposition and the order property give the identity $s^{\circ\circ\circ} = s^\circ$ of Section 4 with no topology at all.

::: mathlib
`LinearMap.subset_bipolar` · `Mathlib.Analysis.LocallyConvex.Polar`

`LinearMap.subset_bipolar B s : s ⊆ B.flip.polar (B.polar s)`. With `LinearMap.polar_antitone` it gives `LinearMap.tripolar_eq_polar`.

<?decl LinearMap.subset_bipolar?>
:::

The next results concern the topology $\sigma(E, F)$ on $E$. Section 4 states that this topology is the topology of the family $(p_y)_{y \in F}$. The proof is short. The topology $\sigma(E, F)$ is the initial topology of the maps $x \mapsto B(x, y)$, and a map to $\mathbb{K}$ is continuous at $0$ if and only if its absolute value is. So both topologies have the same basic neighborhoods of $0$, and both are translation invariant.

**Corollary.** The sets
$$U(T, r) = \{x \in E : |B(x, y)| < r \text{ for all } y \in T\},$$
for a finite set $T \subseteq F$ and $r > 0$, form a basis of neighborhoods of $0$ for $\sigma(E, F)$.

*Proof.* A basic open set of the initial topology that contains $0$ contains a finite intersection $\bigcap_{i} \{x : |B(x, y_i)| < r_i\}$, and this set contains $U(\{y_1, \dots, y_n\}, \min_i r_i)$. Conversely, each $U(T, r)$ is a finite intersection of preimages of open discs under continuous maps, so it is an open set that contains $0$. $\square$

The set $U(T, r)$ is the open ball of radius $r$ of the seminorm $\max_{y \in T} p_y$. A ball of a seminorm is convex and balanced. So the corollary gives at once the next result.

**Corollary.** For $\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$, the space $E$ with the topology $\sigma(E, F)$ is a locally convex space.

*Proof.* By the previous corollary, $0$ has a basis of neighborhoods that are balls of seminorms. Each such ball is convex, since $p(tx + (1 - t)x') \le t\,p(x) + (1 - t)\,p(x')$ for a seminorm $p$ and $0 \le t \le 1$. The translates of these balls form a basis at each point, since the topology is translation invariant. $\square$

::: mathlib
`LinearMap.hasBasis_weakBilin` · `Mathlib.Analysis.LocallyConvex.WeakDual`

`LinearMap.hasBasis_weakBilin B : (nhds 0).HasBasis (· ∈ B.toSeminormFamily.basisSets) id` in `WeakBilin B`, the type $E$ with the topology $\sigma(E, F)$. The sets of `SeminormFamily.basisSets` are the balls of finite suprema of the seminorms. The instance `WeakBilin.locallyConvexSpace` is the second corollary, from `LinearMap.weakBilin_withSeminorms` and `WithSeminorms.toLocallyConvexSpace`.

<?decl LinearMap.hasBasis_weakBilin?>
:::

**Theorem (dual of a weak topology).** Let $\mathbb{K}$ be nontrivially normed, and assume that $B$ separates the points of $F$. Then the map $y \mapsto B(\cdot, y)$ is a linear bijection from $F$ onto the space of continuous linear functionals on $(E, \sigma(E, F))$.

*Proof.* The functional $B(\cdot, y)$ is continuous for $\sigma(E, F)$, by the definition of this topology. The map $y \mapsto B(\cdot, y)$ is linear since $B$ is bilinear, and it is injective since $B$ separates the points of $F$.

For surjectivity, let $\varphi$ be a continuous linear functional. The set $\{x : |\varphi(x)| < 1\}$ is a neighborhood of $0$, so by the first corollary it contains some $U(T, r)$ with $T = \{y_1, \dots, y_n\}$. Let $x \in E$ with $B(x, y_i) = 0$ for all $i$. Then $cx \in U(T, r)$ for each $c \in \mathbb{K}$, so $|c|\,|\varphi(x)| < 1$ for each $c$. Since $\mathbb{K}$ has elements of large norm, $\varphi(x) = 0$. So $\varphi$ vanishes on the intersection of the kernels of the functionals $B(\cdot, y_i)$. A standard lemma of linear algebra then gives scalars $c_i$ with $\varphi = \sum_i c_i B(\cdot, y_i)$. This is $B(\cdot, y)$ for $y = \sum_i c_i y_i$. $\square$

The lemma of linear algebra is the statement of `LinearMap.mem_span_iff_continuous` in Section 4, in the form for kernels. Without separation the map is still surjective, but two points $y \ne y'$ with $B(\cdot, y) = B(\cdot, y')$ give the same functional.

**Corollary.** If $B$ separates the points of $E$, then $x \mapsto B(x, \cdot)$ is a linear bijection from $E$ onto the continuous linear functionals on $(F, \sigma(F, E))$.

*Proof.* Apply the theorem to the flipped pairing $B^t$. $\square$

::: mathlib
`LinearMap.rightDualEquiv` · `Mathlib.Analysis.LocallyConvex.WeakDual`

`LinearMap.rightDualEquiv B hr : F ≃ₗ[𝕜] StrongDual 𝕜 (WeakBilin B)` for `hr : B.SeparatingRight`, over a `NontriviallyNormedField`. It combines `LinearMap.dualEmbedding_injective_of_separatingRight` and `LinearMap.dualEmbedding_surjective`. The corollary is `LinearMap.leftDualEquiv B hl : E ≃ₗ[𝕜] StrongDual 𝕜 (WeakBilin B.flip)` for `hl : B.SeparatingLeft`.

<?decl LinearMap.rightDualEquiv?>
:::

The same method applies to spaces of operators. Let $E$ and $F$ be topological vector spaces and let $F'$ be the dual of $F$. The weak operator topology on the continuous linear maps from $E$ to $F$ is the coarsest topology for which each map $A \mapsto y(Ax)$ is continuous, for $x \in E$ and $y \in F'$.

**Proposition.** The weak operator topology is the topology of the family of seminorms $p_{x, y}(A) = |y(Ax)|$, for $(x, y) \in E \times F'$.

*Proof.* Each $p_{x, y}$ is the seminorm of the linear functional $A \mapsto y(Ax)$. The weak operator topology is the initial topology of these functionals. The argument of the first corollary shows that the two topologies have the same basis of neighborhoods of $0$, and both are translation invariant. $\square$

::: mathlib
`ContinuousLinearMapWOT.withSeminorms` · `Mathlib.Analysis.LocallyConvex.WeakOperatorTopology`

`ContinuousLinearMapWOT.withSeminorms : WithSeminorms (ContinuousLinearMapWOT.seminormFamily σ E F)`, where the family is indexed by `E × StrongDual 𝕜₂ F` and `ContinuousLinearMapWOT.seminorm x y` is $A \mapsto \|y (A x)\|$. The proof in Mathlib goes through an embedding into a product of copies of the field.

<?decl ContinuousLinearMapWOT.withSeminorms?>
:::

### Examples

In these examples $E = F = \mathbb{R}^2$ and $B(x, y) = x_1 y_1 + x_2 y_2$ is the dot product.

**Example (the Euclidean disc).** Let $s$ be the closed unit disc $\{x : x_1^2 + x_2^2 \le 1\}$. If $|y| \le 1$ and $x \in s$, the inequality of Cauchy and Schwarz gives $|B(x, y)| \le |x|\,|y| \le 1$. If $|y| > 1$, the point $x = y / |y|$ is in $s$ and $B(x, y) = |y| > 1$. So $s^\circ = s$: the disc is its own polar.

**Example (the square and the diamond).** Let $s = [-1, 1]^2$. For $x \in s$, $|B(x, y)| \le |x_1|\,|y_1| + |x_2|\,|y_2| \le |y_1| + |y_2|$. The point $x = (\pm 1, \pm 1)$ with the signs of $y_1$ and $y_2$ gives equality. So
$$s^\circ = \{y : |y_1| + |y_2| \le 1\},$$
the diamond with vertices $(\pm 1, 0)$ and $(0, \pm 1)$. In the same way the polar of the diamond is the square. The four vertices of the diamond correspond to the four sides of the square.

**Example (a line).** Let $M = \{(t, 0) : t \in \mathbb{R}\}$. A point $y$ is in $M^\circ$ if and only if $|t y_1| \le 1$ for all $t$, that is $y_1 = 0$. So $M^\circ = \{(0, t)\}$, the annihilator of $M$, as property 5 states.

**Example (a weak neighborhood in $\ell^2$).** Let $E = F = \ell^2$ with the inner product. The set $U(\{e_1\}, 1) = \{x : |x_1| < 1\}$ is a neighborhood of $0$ for the weak topology. It contains the whole subspace $\{x : x_1 = 0\}$. Each set $U(T, r)$ contains the subspace of $x$ orthogonal to all $y \in T$, which has finite codimension. So in infinite dimension no weak neighborhood of $0$ is bounded, and the weak topology is not the norm topology.

### The library around it

- `LinearMap.polar`: the polar of a set for a bilinear map, with values in a normed commutative ring.
- `LinearMap.polar_eq_iInter`: the polar is the intersection over $x \in s$ of the sets $\{y : \|B x y\| \le 1\}$.
- `LinearMap.polar_isClosed`: the polar is closed in `WeakBilin B.flip`.
- `LinearMap.subset_bipolar`: each set lies in the polar of its polar for the flipped pairing.
- `LinearMap.toSeminorm`: the seminorm $x \mapsto \|f x\|$ of a linear functional $f$.
- `LinearMap.toSeminormFamily`: the family of seminorms $x \mapsto \|B x y\|$, indexed by $y \in F$.
- `LinearMap.hasBasis_weakBilin`: the balls of finite suprema of these seminorms form a basis of neighborhoods of $0$ in `WeakBilin B`.
- `WeakBilin.locallyConvexSpace`: the instance that `WeakBilin B` is a locally convex real space.
- `LinearMap.rightDualEquiv`: for a pairing that separates the points of $F$, the linear equivalence of $F$ with the dual of `WeakBilin B`.
- `LinearMap.leftDualEquiv`: for a pairing that separates the points of $E$, the linear equivalence of $E$ with the dual of `WeakBilin B.flip`.
- `ContinuousLinearMapWOT.withSeminorms`: the weak operator topology is the topology of the seminorms $A \mapsto \|y (A x)\|$.

Common errors:

- The type `WeakBilin B` is $E$, not $F$. The polar `LinearMap.polar B s` lies in $F$, so its weak topology is the one of `WeakBilin B.flip`.
- `LinearMap.polar_univ` and `LinearMap.polar_subMulAction` need a `NontriviallyNormedField`. Over a field with the trivial norm, the polar of $E$ need not be $\{0\}$.

### Exercises

1. (A) Compute the polar of the closed disc of radius $r > 0$ in $\mathbb{R}^2$ for the dot product.
2. (A) Show that $(s \cup t)^\circ = s^\circ \cap t^\circ$ and that $s \subseteq t$ implies $t^\circ \subseteq s^\circ$.
3. (A) Compute the polar of the segment from $(1, 0)$ to $(0, 1)$ in $\mathbb{R}^2$ for the dot product, and draw it.
4. (B) Show that the polar of $s$ equals the polar of its absolutely convex hull, for $\mathbb{K} = \mathbb{R}$.
5. (B) Use the proposition on the bipolar and the order property to prove $s^{\circ\circ\circ} = s^\circ$.
6. (B) Let $E$ be a normed space, $F = E'$ and $B(x, y) = y(x)$. Show that the polar of the closed unit ball of $E$ is the closed unit ball of $E'$.
7. (B) Show that a linear functional on $\mathbb{R}^n$ that is continuous for $\sigma(\mathbb{R}^n, \mathbb{R}^n)$, with the dot product, is $x \mapsto x \cdot y$ for exactly one $y$.
8. (C) Let $E = \ell^2$ with the weak topology. Show that the unit sphere is dense in the closed unit ball, by the description of the neighborhoods $U(T, r)$.

### Notes and history

Polars and the bipolar theorem are the basic tools of the duality theory of locally convex spaces. The book of Schaefer on topological vector spaces, which the module `Mathlib.Analysis.LocallyConvex.Polar` cites, uses the absolute polar of this section. The theorem on the dual of a weak topology is in the books of Bourbaki and of Rudin on functional analysis.

### Reference

<?reference?>
