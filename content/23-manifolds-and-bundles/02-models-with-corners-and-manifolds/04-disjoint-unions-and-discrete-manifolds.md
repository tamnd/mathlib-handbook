---
title: Disjoint unions and discrete manifolds
kind: theory
modules:
  - Mathlib.Geometry.Manifold.IsManifold.Basic
  - Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
explains:
  E3: [IsManifold.disjointUnion, IsManifold.of_discreteTopology]
  E2: [ChartedSpace.sum, ChartedSpace.sumOfNonempty, ChartedSpace.mem_atlas_sum, ChartedSpace.sum_chartAt_inl, ChartedSpace.sum_chartAt_inr, ChartedSpace.ofDiscreteTopology, ContDiffGroupoid.mem_of_source_eq_empty, ModelWithCorners.interior_disjointUnion, ModelWithCorners.boundary_disjointUnion, ModelWithCorners.boundaryless_disjointUnion]
  E1: auto
lower:
  ModelWithCorners.interior_disjointUnion: "the computation of ModelWithCorners.interior for the disjoint union of IsManifold.disjointUnion, from the preferred charts of ChartedSpace.sum"
  ModelWithCorners.boundary_disjointUnion: "the complement form of ModelWithCorners.interior_disjointUnion"
  ModelWithCorners.boundaryless_disjointUnion: "the instance of BoundarylessManifold for a disjoint union, a direct corollary of ModelWithCorners.boundary_disjointUnion"
families: []
requires: [V23.C01, V16.C01, V17.C04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Disjoint unions and discrete manifolds

### Overview

Two constructions of manifolds need no calculus at all. The disjoint union of two manifolds with the same model is a manifold: a chart of one part never meets a chart of the other part, so the only changes of charts are those of the parts and maps with an empty source. A discrete space is a manifold of dimension $0$: its model is the zero space, and every map into the zero space is smooth. This section builds the charts of both constructions, proves that they give $C^n$ manifolds for every $n$, and computes the interior and the boundary of a disjoint union.

### Definitions

Let $M$ and $M'$ be topological spaces, and let $M \sqcup M'$ be their disjoint union, with the inclusions $\iota : M \to M \sqcup M'$ and $\iota' : M' \to M \sqcup M'$. A set is open in $M \sqcup M'$ if its preimages under $\iota$ and $\iota'$ are open. So $\iota$ and $\iota'$ are open embeddings, and their images are disjoint and cover $M \sqcup M'$.

**Definition (Lift of a chart).** Let $e$ be a partial homeomorphism from $M$ to $H$. Its *lift* $e^\iota$ is the partial homeomorphism from $M \sqcup M'$ to $H$ with the source $\iota(e.\mathrm{source})$, the target $e.\mathrm{target}$, the map $e \circ \iota^{-1}$ on the source and the inverse $\iota \circ e^{-1}$ on the target.

The source is open since $\iota$ is an open embedding, and the two maps are continuous on the source and the target since $\iota$ is a homeomorphism onto its open image. The lift needs a point of $H$ to define the map outside the source, so $H$ must be nonempty.

**Definition (Disjoint union of charted spaces).** Let $M$ and $M'$ be charted spaces over the same model $H$. The charted space $M \sqcup M'$ over $H$ has the atlas of the lifts $e^\iota$ of the charts $e$ of $M$ and the lifts $f^{\iota'}$ of the charts $f$ of $M'$. Its preferred chart at $\iota(x)$ is $\varphi_x^\iota$, and at $\iota'(y)$ it is $\varphi_y^{\iota'}$.

If $H$ is empty, then $M$ and $M'$ are empty, since each point lies in the source of a chart with values in $H$. Then $M \sqcup M'$ is empty, and its atlas is empty.

::: mathlib
`ChartedSpace.sum` · `Mathlib.Geometry.Manifold.ChartedSpace`

`ChartedSpace.sum` is an instance `ChartedSpace H (M ⊕ M')`. It splits on `Nonempty H`. If `H` is nonempty, it is `ChartedSpace.sumOfNonempty`, with the lifts `OpenPartialHomeomorph.lift_openEmbedding` along `Topology.IsOpenEmbedding.inl` and `Topology.IsOpenEmbedding.inr`. Otherwise `isEmpty_of_chartedSpace` makes `M` and `M'` empty. The charts are given by `ChartedSpace.sum_chartAt_inl` and `ChartedSpace.sum_chartAt_inr`, and `ChartedSpace.mem_atlas_sum` says that a member of the atlas is the lift of a member of one of the two atlases.

<?decl ChartedSpace.sum?>
<?decl ChartedSpace.sumOfNonempty?>
<?decl ChartedSpace.sum_chartAt_inl?>
<?decl ChartedSpace.mem_atlas_sum?>
:::

**Definition (Charted space of a discrete space).** Let $M$ be a discrete space and let $H = \{*\}$ be a one point space. The charted space structure of $M$ over $H$ has, at each point $x$, the chart with the source $\{x\}$, the target $\{*\}$ and the map $x \mapsto *$. The atlas is the set of these charts.

Each source $\{x\}$ is open since $M$ is discrete. Chapter 1, Section 1 shows the converse: a charted space over a point is discrete. For a manifold the model space is a normed space, so the one point space is the zero space $E = \{0\}$, with the trivial model $\mathrm{id}_E$.

::: mathlib
`ChartedSpace.ofDiscreteTopology` · `Mathlib.Geometry.Manifold.ChartedSpace`

`ChartedSpace.ofDiscreteTopology` gives `ChartedSpace H M` under `[DiscreteTopology M]` and `[Unique H]`. Its charts are the constant maps `OpenPartialHomeomorph.const`. It is a definition and not an instance, so a proof that uses it writes `attribute [local instance] ChartedSpace.ofDiscreteTopology`.

<?decl ChartedSpace.ofDiscreteTopology?>
:::

### Theorems and proofs

Fix a model with corners $I : H \to E$ over $\mathbb{K}$ and an order $n$. Write $G_n(I)$ for the groupoid of $C^n$ maps of Section 1.

**Lemma (Empty sources).** A partial homeomorphism $e$ of $H$ with an empty source is in $G_n(I)$.

*Proof.* The map $e$ sends its source onto its target, so the target is empty. By Section 1, $e \in G_n(I)$ when $I \circ e \circ I^{-1}$ is $C^n$ on $I(e.\mathrm{source})$ and $I \circ e^{-1} \circ I^{-1}$ is $C^n$ on $I(e.\mathrm{target})$. Both sets are empty, and every map is $C^n$ on the empty set. $\square$

::: mathlib
`ContDiffGroupoid.mem_of_source_eq_empty` · `Mathlib.Geometry.Manifold.IsManifold.Basic`

The lemma is `ContDiffGroupoid.mem_of_source_eq_empty f h : f ∈ contDiffGroupoid n I` for `h : f.source = ∅`.

<?decl ContDiffGroupoid.mem_of_source_eq_empty?>
:::

**Lemma (Changes of charts of a disjoint union).** Let $e$ and $f$ be charts of $M$, and let $f'$ be a chart of $M'$. Then:

1. $(e^\iota)^{-1} \gg f^\iota = e^{-1} \gg f$;
2. $(e^\iota)^{-1} \gg f'^{\iota'}$ has an empty source.

*Proof.* 1. The source of $(e^\iota)^{-1} \gg f^\iota$ is the set of $z \in e.\mathrm{target}$ with $\iota(e^{-1}(z)) \in \iota(f.\mathrm{source})$. Since $\iota$ is injective, this is the condition $e^{-1}(z) \in f.\mathrm{source}$, so the source is the source of $e^{-1} \gg f$. On it the map is $z \mapsto f(\iota^{-1}(\iota(e^{-1}(z)))) = f(e^{-1}(z))$. The two partial homeomorphisms have the same source and the same values on it. The same computation holds for the inverses, and the targets agree since a partial homeomorphism maps its source onto its target.

2. The source is the set of $z \in e.\mathrm{target}$ with $\iota(e^{-1}(z)) \in \iota'(f'.\mathrm{source})$. The images of $\iota$ and $\iota'$ are disjoint, so this set is empty. $\square$

**Theorem (Disjoint unions of manifolds).** Let $M$ and $M'$ be $C^n$ manifolds with the same model $I$. Then $M \sqcup M'$ is a $C^n$ manifold with the model $I$.

*Proof.* If $H$ is empty, then $M \sqcup M'$ has an empty atlas and the condition is empty. Otherwise let $c$ and $c'$ be in the atlas of $M \sqcup M'$. Each of them is the lift of a chart of $M$ or of a chart of $M'$. If both are lifts of charts $e$ and $f$ of $M$, then $c^{-1} \gg c' = e^{-1} \gg f$ by part 1 of the lemma, and this is in $G_n(I)$ since $M$ is a $C^n$ manifold. The case of two charts of $M'$ is the same. If one is a lift from $M$ and the other a lift from $M'$, then $c^{-1} \gg c'$ has an empty source by part 2 of the lemma, or by the same argument with $M$ and $M'$ exchanged. So it is in $G_n(I)$ by the lemma on empty sources. $\square$

::: mathlib
`IsManifold.disjointUnion` · `Mathlib.Geometry.Manifold.IsManifold.Basic`

`IsManifold.disjointUnion` is an instance `IsManifold I n (M ⊕ M')` under `[IsManifold I n M]` and `[IsManifold I n M']`. Its proof follows the proof above: it splits on `isEmpty_or_nonempty H`, uses `ChartedSpace.mem_atlas_sum` on both charts, rewrites with `OpenPartialHomeomorph.lift_openEmbedding_trans` in the two cases with one side, and applies `ContDiffGroupoid.mem_of_source_eq_empty` in the two mixed cases.

<?decl IsManifold.disjointUnion?>
:::

**Theorem (Discrete spaces are manifolds).** Let $M$ be a discrete space and $E = \{0\}$ the zero space over $\mathbb{K}$. With the charted space of a discrete space, $M$ is a $C^n$ manifold with the trivial model of $E$, for every $n$.

*Proof.* Let $e$ and $e'$ be charts of $M$. The change of charts $e^{-1} \gg e'$ is a partial homeomorphism of $E$. Read through the trivial model it is a map from a subset of $E$ to $E$, and so is its inverse. A map into the space $\{0\}$ is constant, and a constant map is $C^n$ for every $n$ by Volume 17. So $e^{-1} \gg e'$ and its inverse are $C^n$ on their sets, and $e^{-1} \gg e' \in G_n(\mathrm{id}_E)$. $\square$

::: mathlib
`IsManifold.of_discreteTopology` · `Mathlib.Geometry.Manifold.IsManifold.Basic`

`IsManifold.of_discreteTopology n` gives `IsManifold 𝓘(𝕜, E) n M` under `[DiscreteTopology M]` and `[Unique E]`, for the charted space `ChartedSpace.ofDiscreteTopology`, which the statement makes a local instance. The proof is one line: `isManifold_of_contDiffOn` with `contDiff_of_subsingleton`, which says that a map into a subsingleton is `ContDiff` of every order. A standard choice of `E` is `EuclideanSpace ℝ (Fin 0)`.

<?decl IsManifold.of_discreteTopology?>
<?decl contDiff_of_subsingleton?>
:::

**Theorem (Interior and boundary of a disjoint union).** Let $M$ and $M'$ be charted spaces over $H$ with a model $I$. Then the interior of $M \sqcup M'$ is $\iota(\mathrm{int}\, M) \cup \iota'(\mathrm{int}\, M')$, and its boundary is $\iota(\partial M) \cup \iota'(\partial M')$.

*Proof.* Let $x \in M$. The preferred chart of $M \sqcup M'$ at $\iota(x)$ is $\varphi_x^\iota$. It has the target $\varphi_x.\mathrm{target}$, and its value at $\iota(x)$ is $\varphi_x(x)$. So the extended chart $I \circ \varphi_x^\iota$ has the same target and the same value at $\iota(x)$ as $I \circ \varphi_x$ at $x$. By the definition of Section 3, $\iota(x)$ is an interior point of $M \sqcup M'$ if and only if $x$ is an interior point of $M$. The same holds for the points of $M'$. Every point of $M \sqcup M'$ is $\iota(x)$ or $\iota'(y)$, which gives the interior. The boundary is the complement of the interior, and $\iota(M)$ and $\iota'(M')$ are disjoint, which gives the boundary. $\square$

**Corollary.** If $M$ and $M'$ are boundaryless for $I$, then $M \sqcup M'$ is boundaryless for $I$.

*Proof.* The boundaries $\partial M$ and $\partial M'$ are empty. By the theorem, $\partial(M \sqcup M') = \iota(\partial M) \cup \iota'(\partial M')$ is empty. A charted space with empty boundary is boundaryless, because each point is interior or boundary. $\square$

::: mathlib
`ModelWithCorners.interior_disjointUnion` · `Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary`

The two formulas are `ModelWithCorners.interior_disjointUnion` and `ModelWithCorners.boundary_disjointUnion`, with the images written `Sum.inl '' I.interior M ∪ Sum.inr '' I.interior M'`. The corollary is the instance `ModelWithCorners.boundaryless_disjointUnion`.

<?decl ModelWithCorners.interior_disjointUnion?>
<?decl ModelWithCorners.boundary_disjointUnion?>
<?decl ModelWithCorners.boundaryless_disjointUnion?>
:::

### Examples

**Example (Two circles).** Let $S^1$ be the circle with the two stereographic charts, a $C^\omega$ manifold with the trivial model of $\mathbb{R}$. By the theorem on disjoint unions, $S^1 \sqcup S^1$ is a $C^\omega$ manifold with the same model. Its atlas has four charts: the lifts of $\sigma_N$ and $\sigma_S$ to each copy. A chart of the first copy and a chart of the second copy have a change of charts with an empty source.

**Example (The sphere of dimension $0$).** The unit sphere of $\mathbb{R}$ is $S^0 = \{-1, 1\}$. It is discrete, so by the theorem on discrete spaces it is a $C^\omega$ manifold with the trivial model of $\mathbb{R}^0 = \{0\}$. It is also the disjoint union of two points, each a manifold over $\mathbb{R}^0$, and the theorem on disjoint unions gives the same charts.

**Example (The integers).** The integers $\mathbb{Z}$, with the discrete topology, form a manifold of dimension $0$. The docstring example of the module is the case of `Fin 2`: with `ChartedSpace.ofDiscreteTopology` as a local instance and `[Unique E]`, the term `IsManifold.of_discreteTopology _` has the type `IsManifold 𝓘(𝕜, E) n (Fin 2)`.

**Example (Two intervals).** By Section 3, $[0, 1]$ is a manifold with the model $\mathcal{R}\partial^1$, with the boundary $\{0, 1\}$. By the theorem on disjoint unions, $[0, 1] \sqcup [0, 1]$ is a manifold with the same model, and its boundary has four points: the two copies of $0$ and the two copies of $1$.

**Counterexample (A discrete space over the line).** A discrete space $M$ with a point $x$ is not a charted space over $\mathbb{R}$. A chart at $x$ has an open source $U \ni x$, and $U$ is discrete. Its target is a nonempty open subset of $\mathbb{R}$, homeomorphic to $U$, so it is discrete. A nonempty open subset of $\mathbb{R}$ contains an interval, which is not discrete. So the model of a discrete manifold must be the zero space.

**Counterexample (Different models).** The theorem on disjoint unions needs one model for both parts. The line $\mathbb{R}$ is a manifold over $\mathbb{R}$ and the plane $\mathbb{R}^2$ is a manifold over $\mathbb{R}^2$. The instance `IsManifold.disjointUnion` does not apply to $\mathbb{R} \sqcup \mathbb{R}^2$, since `ChartedSpace.sum` asks for one type `H` for both parts. A manifold in Mathlib has one model, and so one dimension at all its points.

### The library around it

The module also gives a manifold structure on every empty type. The disjoint union is used in `Mathlib.Geometry.Manifold.Bordism`, where `SingularManifold.sum` adds two singular manifolds with the same model (Section 3). The derivative and the smooth maps of Chapters 3 and 4 do not see the disjoint union: a map on $M \sqcup M'$ is smooth if and only if its two restrictions are smooth, since each chart lies in one part.

Common errors of a learner:

- Expecting an instance `ChartedSpace H M` on a discrete type. `ChartedSpace.ofDiscreteTopology` is a definition. Make it a local instance first.
- Using a model space `E` with more than one point for a discrete manifold. `IsManifold.of_discreteTopology` asks for `[Unique E]`.
- Writing the disjoint union with two models. Both parts must have the same `H` and the same `I`.

### Exercises

1. (A) Let $e$ be a partial homeomorphism from $M$ to a nonempty $H$. Show that its lift $e^\iota$ is a partial homeomorphism from $M \sqcup M'$ to $H$.
2. (A) Show that a partial homeomorphism with an empty source has an empty target, and that it is in every structure groupoid. Hint: use the axiom of locality.
3. (A) Show that a discrete space with the charts of a discrete space is a $C^\omega$ manifold over $\mathbb{R}^0$, and write its atlas for $M = \{a, b, c\}$.
4. (B) Prove by induction that a disjoint union of finitely many $C^n$ manifolds with the same model is a $C^n$ manifold.
5. (B) Show that a $C^n$ manifold with the trivial model of $\mathbb{R}^0$ is discrete, so that the theorem on discrete spaces describes all manifolds of dimension $0$.
6. (B) Compute the interior and the boundary of $[0, 1] \sqcup H^1$, with the model $\mathcal{R}\partial^1$.
7. (B) Show that a map $g : M \sqcup M' \to N$ into a manifold $N$ is continuous if and only if $g \circ \iota$ and $g \circ \iota'$ are continuous, and that it is $C^n$ in charts at $\iota(x)$ if and only if $g \circ \iota$ is $C^n$ in charts at $x$.
8. (C) Let $M$ be a $C^n$ manifold with model $I$, and let $U$ and $V$ be disjoint open sets with $M = U \cup V$. Show that the map $U \sqcup V \to M$ given by the inclusions is a homeomorphism and maps the atlas of $U \sqcup V$ onto the restrictions of charts of $M$.

### Notes and history

A manifold of dimension $0$ is a discrete space in every textbook, and a disjoint union of manifolds of one dimension is again a manifold. In many texts a manifold may have components of different dimensions. Mathlib fixes one model for the whole manifold, so a disjoint union of manifolds of different dimensions is not a manifold in Mathlib. The proof in Mathlib that a disjoint union is a manifold is a case analysis on the two charts, with the empty source lemma for the mixed cases.

### Reference

<?reference?>
