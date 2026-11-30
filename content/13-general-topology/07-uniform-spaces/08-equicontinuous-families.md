---
title: Equicontinuous families
kind: theory
modules:
  - Mathlib.Topology.UniformSpace.Equicontinuity
  - Mathlib.Topology.UniformSpace.UniformConvergenceTopology
  - Mathlib.Topology.UniformSpace.Ascoli
explains:
  E3: [Equicontinuous]
  E2: [EquicontinuousWithinAt, EquicontinuousOn, UniformEquicontinuous, UniformEquicontinuousOn, Set.Equicontinuous, Set.EquicontinuousAt, Set.EquicontinuousWithinAt, Set.EquicontinuousOn, Set.UniformEquicontinuous, Set.UniformEquicontinuousOn, UniformFun.gen, UniformFun.uniformSpace, UniformOnFun.uniformSpace, equicontinuous_iff_continuous, Set.Equicontinuous.closure, Equicontinuous.comap_uniformFun_eq, Equicontinuous.isUniformInducing_uniformFun_iff_pi, Equicontinuous.inducing_uniformFun_iff_pi, Equicontinuous.tendsto_uniformFun_iff_pi, EquicontinuousOn.comap_uniformOnFun_eq, EquicontinuousOn.isUniformInducing_uniformOnFun_iff_pi', EquicontinuousOn.inducing_uniformOnFun_iff_pi', EquicontinuousOn.tendsto_uniformOnFun_iff_pi']
  E1: auto
lower:
  EquicontinuousWithinAt: "the relative form of EquicontinuousAt, with the neighbourhoods of a point within a set"
  EquicontinuousOn: "the relative form of Equicontinuous, built from EquicontinuousWithinAt at each point of the set"
  UniformEquicontinuous: "the uniform variant of Equicontinuous, with one entourage of the source for all points; it is stated and compared with Equicontinuous here"
  UniformEquicontinuousOn: "the relative form of UniformEquicontinuous on a set"
  Set.Equicontinuous: "an abbreviation that applies Equicontinuous to the family of the elements of a set of functions"
  Set.EquicontinuousAt: "an abbreviation that applies EquicontinuousAt to the family of the elements of a set of functions"
  Set.EquicontinuousWithinAt: "an abbreviation that applies EquicontinuousWithinAt to the family of the elements of a set of functions"
  Set.EquicontinuousOn: "an abbreviation that applies EquicontinuousOn to the family of the elements of a set of functions"
  Set.UniformEquicontinuous: "an abbreviation that applies UniformEquicontinuous to the family of the elements of a set of functions"
  Set.UniformEquicontinuousOn: "an abbreviation that applies UniformEquicontinuousOn to the family of the elements of a set of functions"
  UniformFun.gen: "the basic entourages of the uniformity of uniform convergence, a construction step for UniformFun.uniformSpace"
  UniformFun.uniformSpace: "the instance on the type synonym UniformFun; Section 5 describes its API, and here it is defined by its basis UniformFun.gen"
  UniformOnFun.uniformSpace: "the instance on the type synonym UniformOnFun, defined as an infimum of pullbacks of UniformFun.uniformSpace"
  equicontinuous_iff_continuous: "a reformulation of Equicontinuous as continuity of one map to UniformFun, proved by unfolding the basis UniformFun.gen"
  Set.Equicontinuous.closure: "a short closedness argument; the same argument gives Filter.Tendsto.continuous_of_equicontinuous of Section 5"
  Equicontinuous.comap_uniformFun_eq: "the key step of the theorem of Arzela and Ascoli, whose bundled form ArzelaAscoli.isCompact_of_equicontinuous is at E2 in Section 5"
  Equicontinuous.isUniformInducing_uniformFun_iff_pi: "a restatement of Equicontinuous.comap_uniformFun_eq with IsUniformInducing"
  Equicontinuous.inducing_uniformFun_iff_pi: "the topological form of Equicontinuous.comap_uniformFun_eq"
  Equicontinuous.tendsto_uniformFun_iff_pi: "the form of Equicontinuous.comap_uniformFun_eq for convergence along a filter"
  EquicontinuousOn.comap_uniformOnFun_eq: "the extension of Equicontinuous.comap_uniformFun_eq to a family of compact sets, by restriction to each set"
  EquicontinuousOn.isUniformInducing_uniformOnFun_iff_pi': "a restatement of EquicontinuousOn.comap_uniformOnFun_eq with IsUniformInducing"
  EquicontinuousOn.inducing_uniformOnFun_iff_pi': "the topological form of EquicontinuousOn.comap_uniformOnFun_eq"
  EquicontinuousOn.tendsto_uniformOnFun_iff_pi': "the form of EquicontinuousOn.comap_uniformOnFun_eq for convergence along a filter"
families: []
requires: [V13.C01, V13.C02, V13.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Equicontinuous families

### Overview

A family of continuous functions is equicontinuous if one neighbourhood serves all members of the family at once. Equicontinuity is the hypothesis of the theorem of Arzelà and Ascoli, and its effect is a comparison of uniform structures: on an equicontinuous family over a compact space, pointwise convergence is uniform convergence. This section defines equicontinuity and its variants, defines the uniformity of uniform convergence on the function space, and proves this comparison.

Section 5 lists the library of uniform convergence, with the type synonyms `UniformFun` for the functions with the uniformity of uniform convergence and `UniformOnFun` for the functions with the uniformity of uniform convergence on the sets of a family $\mathfrak{S}$. The pointwise uniformity on $\alpha^X$ is the product uniformity of Section 3.

### Definitions

Let $X$ be a topological space, $\alpha$ a uniform space, $\iota$ an index type and $(F_i)_{i \in \iota}$ a family of functions $X \to \alpha$.

**Definition (Equicontinuous family).** The family $(F_i)$ is *equicontinuous at* $x_0 \in X$ if for each entourage $V$ of $\alpha$ there is a neighbourhood $N$ of $x_0$ with $(F_i(x_0), F_i(x)) \in V$ for all $x \in N$ and all $i \in \iota$. The family is *equicontinuous* if it is equicontinuous at each point of $X$.

Continuity of each $F_i$ gives a neighbourhood $N_i$ for each $i$. Equicontinuity asks for one neighbourhood that works for all $i$. For a metric target, it says: for each $x_0$ and $\varepsilon > 0$ there is a neighbourhood $N$ of $x_0$ with $d(F_i(x_0), F_i(x)) < \varepsilon$ for all $x \in N$ and all $i$. The first properties are these.

1. Each member of an equicontinuous family is continuous: take the same $N$ for the one index $i$.
2. A finite family of continuous functions is equicontinuous: take the intersection of the finitely many neighbourhoods $N_i$.
3. A subfamily of an equicontinuous family is equicontinuous, and so is the family $(g \circ F_i)$ for a uniformly continuous $g : \alpha \to \beta$. For the second, given an entourage $W$ of $\beta$, use the entourage $(g \times g)^{-1}(W)$ of $\alpha$.
4. If $X$ is a uniform space and there is, for each entourage $V$ of $\alpha$, an entourage $U$ of $X$ with $(F_i(x), F_i(y)) \in V$ for all $(x, y) \in U$ and all $i$, then the family is equicontinuous: take $N = U[x_0]$. Such a family is called *uniformly equicontinuous*.

::: mathlib
`Equicontinuous` · `Mathlib.Topology.UniformSpace.Equicontinuity`

`Equicontinuous F` is `∀ x₀, EquicontinuousAt F x₀`, and `EquicontinuousAt F x₀` is `∀ U ∈ 𝓤 α, ∀ᶠ x in 𝓝 x₀, ∀ i, (F i x₀, F i x) ∈ U`. Property 1 is `Equicontinuous.continuous`, property 2 is `equicontinuous_finite`, and property 4 is `UniformEquicontinuous.equicontinuous`.

<?decl Equicontinuous?>
:::

**Definition (Relative and uniform forms).** Let $S \subseteq X$. The family is *equicontinuous within $S$ at $x_0$* if the condition above holds with a neighbourhood of $x_0$ within $S$, that is, a set $N \cap S$. It is *equicontinuous on $S$* if it is equicontinuous within $S$ at each point of $S$. For uniform spaces $X$ and $\alpha$, the family is *uniformly equicontinuous* as in property 4, and *uniformly equicontinuous on $S$* if property 4 holds for the pairs $(x, y) \in U$ with $x, y \in S$.

The relative forms let a statement about a family on a subset avoid the subspace type. The uniform form is the equicontinuous analogue of uniform continuity, and on a compact space it is equivalent to equicontinuity, as the theorem of Heine is for one function.

::: mathlib
`EquicontinuousWithinAt` · `Mathlib.Topology.UniformSpace.Equicontinuity`

The condition with the filter `𝓝[S] x₀` in place of `𝓝 x₀`.

<?decl EquicontinuousWithinAt?>
:::

- `EquicontinuousOn`: equicontinuity within $S$ at each point of $S$.
- `UniformEquicontinuous`: for each entourage `U` of the target, eventually for pairs `xy` in `𝓤 β`, `(F i xy.1, F i xy.2) ∈ U` for all `i`. On a compact space, `CompactSpace.uniformEquicontinuous_of_equicontinuous` gives it from equicontinuity.
- `UniformEquicontinuousOn`: the same, with the filter `𝓤 β ⊓ 𝓟 (S ×ˢ S)`.

**Definition (Equicontinuous set of functions).** A set $H$ of functions $X \to \alpha$ is equicontinuous if the family indexed by $H$ itself, $f \mapsto f$, is equicontinuous. The same rule defines the other five predicates for sets.

The set form is the one of the classical statements, such as "a set $H \subseteq C(X, \mathbb{R})$ is relatively compact if and only if it is equicontinuous and pointwise bounded". The family form is more flexible, because the family need not be injective.

::: mathlib
`Set.Equicontinuous` · `Mathlib.Topology.UniformSpace.Equicontinuity`

An abbreviation for `Equicontinuous ((↑) : H → X → α)`.

<?decl Set.Equicontinuous?>
:::

- `Set.EquicontinuousAt`, `Set.EquicontinuousWithinAt`, `Set.EquicontinuousOn`: the pointwise and relative forms for a set of functions.
- `Set.UniformEquicontinuous`, `Set.UniformEquicontinuousOn`: the uniform forms for a set of functions.

**Definition (Uniformity of uniform convergence).** Let $A$ be a set and $\alpha$ a uniform space. For an entourage $V$ of $\alpha$, let $G(V)$ be the set of pairs $(f, g)$ of functions $A \to \alpha$ with $(f(a), g(a)) \in V$ for all $a \in A$. The sets $G(V)$ form a basis of a uniformity on the functions $A \to \alpha$, the *uniformity of uniform convergence*. For a family $\mathfrak{S}$ of subsets of $A$, the *uniformity of uniform convergence on* $\mathfrak{S}$ is the coarsest uniformity on the functions $A \to \alpha$ that makes each restriction map $f \mapsto f|_S$, for $S \in \mathfrak{S}$, uniformly continuous to the functions $S \to \alpha$ with the uniformity of uniform convergence.

The first uniformity makes convergence of a family the same as uniform convergence, and the second makes it uniform convergence on each $S \in \mathfrak{S}$. The axioms for the first follow from $G(V)^{-1} = G(V^{-1})$ and $G(W) \circ G(W) \subseteq G(W \circ W)$.

::: mathlib
`UniformFun.uniformSpace` · `Mathlib.Topology.UniformSpace.UniformConvergenceTopology`

The uniformity of uniform convergence on `α →ᵤ β`. Its basis is `UniformFun.hasBasis_uniformity`.

<?decl UniformFun.uniformSpace?>
:::

- `UniformFun.gen`: the basic entourage $G(V)$.
- `UniformOnFun.uniformSpace`: the uniformity of uniform convergence on the sets of $\mathfrak{S}$, defined as an infimum over $S \in \mathfrak{S}$ of pullbacks along the restriction maps. Its basic entourages are `UniformOnFun.gen`.

### Theorems and proofs

**Theorem (Equicontinuity as continuity).** Let $\Phi : X \to (\iota \to \alpha)$ be the map $\Phi(x)(i) = F_i(x)$, with the uniformity of uniform convergence on the functions $\iota \to \alpha$. Then $(F_i)$ is equicontinuous at $x_0$ if and only if $\Phi$ is continuous at $x_0$. So $(F_i)$ is equicontinuous if and only if $\Phi$ is continuous.

*Proof.* The sets $G(V)[\Phi(x_0)]$, for entourages $V$ of $\alpha$, form a basis of the neighbourhoods of $\Phi(x_0)$. So $\Phi$ is continuous at $x_0$ if and only if for each $V$ the set $\Phi^{-1}(G(V)[\Phi(x_0)])$ is a neighbourhood of $x_0$. By the definition of $G(V)$, a point $x$ is in this set if and only if $(F_i(x_0), F_i(x)) \in V$ for all $i$. So the condition is equicontinuity at $x_0$. $\square$

::: mathlib
`equicontinuous_iff_continuous` · `Mathlib.Topology.UniformSpace.Equicontinuity`

The map $\Phi$ is `UniformFun.ofFun ∘ Function.swap F`. The pointwise form is `equicontinuousAt_iff_continuousAt`.

<?decl equicontinuous_iff_continuous?>
:::

**Proposition (Closure of an equicontinuous set).** Let $H$ be an equicontinuous set of functions $X \to \alpha$. Then the closure of $H$ in the product topology of $\alpha^X$ is equicontinuous.

*Proof.* Let $x_0 \in X$ and let $V$ be an entourage. Choose a closed entourage $W \subseteq V$. Choose a neighbourhood $N$ of $x_0$ with $(f(x_0), f(x)) \in W$ for all $x \in N$ and $f \in H$. For a fixed $x$, the set $\{f : (f(x_0), f(x)) \in W\}$ is closed in $\alpha^X$, because the evaluations at $x_0$ and $x$ are continuous and $W$ is closed. It contains $H$, so it contains the closure of $H$. So $N$ works for the closure and $V$. $\square$

::: mathlib
`Set.Equicontinuous.closure` · `Mathlib.Topology.UniformSpace.Equicontinuity`

The closure is taken in `X → α` with the product topology. The source also has the forms for `EquicontinuousAt` and for uniform equicontinuity.

<?decl Set.Equicontinuous.closure?>
:::

**Theorem (Pointwise and uniform agree on equicontinuous families).** Let $X$ be compact, and let $(F_i)$ be equicontinuous. Then the pullback along $i \mapsto F_i$ of the uniformity of uniform convergence equals the pullback of the pointwise uniformity of $\alpha^X$. In other words, for each entourage $V$ of $\alpha$ there are finitely many points $x_1, \dots, x_n$ and an entourage $W$ such that $(F_i(x_k), F_j(x_k)) \in W$ for all $k$ implies $(F_i(x), F_j(x)) \in V$ for all $x \in X$.

*Proof.* The uniformity of uniform convergence is finer than the pointwise one, since $G(V) \subseteq \{(f, g) : (f(x), g(x)) \in V\}$ for each $x$. For the converse, let $V$ be an entourage and $W$ a symmetric entourage with $W \circ W \circ W \subseteq V$. For each $x \in X$, equicontinuity gives an open neighbourhood $N_x$ of $x$ with $(F_i(x), F_i(y)) \in W$ for all $y \in N_x$ and all $i$. By compactness, finitely many $N_{x_1}, \dots, N_{x_n}$ cover $X$. Suppose that $(F_i(x_k), F_j(x_k)) \in W$ for all $k$. Let $y \in X$, and choose $k$ with $y \in N_{x_k}$. Then $(F_i(y), F_i(x_k))$, $(F_i(x_k), F_j(x_k))$ and $(F_j(x_k), F_j(y))$ are in $W$, so $(F_i(y), F_j(y)) \in V$. So the pointwise entourage defined by $x_1, \dots, x_n$ and $W$ lies in the pullback of $G(V)$. $\square$

::: mathlib
`Equicontinuous.comap_uniformFun_eq` · `Mathlib.Topology.UniformSpace.Ascoli`

The equality `(UniformFun.uniformSpace X α).comap F = (Pi.uniformSpace _).comap F` under `[CompactSpace X]`. The source proof follows the argument above.

<?decl Equicontinuous.comap_uniformFun_eq?>
:::

The theorem has three restatements. Let $\iota$ carry a uniformity or a topology. Then $i \mapsto F_i$ is a uniform inducing map, or an inducing map, to the functions with uniform convergence if and only if it is one to $\alpha^X$. For a filter $\mathcal{F}$ on $\iota$ and a function $f$, the family converges uniformly to $f$ along $\mathcal{F}$ if and only if it converges pointwise to $f$.

- `Equicontinuous.isUniformInducing_uniformFun_iff_pi`: the form with uniform inducing maps.
- `Equicontinuous.inducing_uniformFun_iff_pi`: the form with inducing maps.
- `Equicontinuous.tendsto_uniformFun_iff_pi`: the form with convergence along a filter.

**Corollary (Families of compact sets).** Let $\mathfrak{S}$ be a family of compact subsets of $X$, and let $(F_i)$ be equicontinuous on each $K \in \mathfrak{S}$. Then the pullback along $i \mapsto F_i$ of the uniformity of uniform convergence on $\mathfrak{S}$ equals the pullback along $i \mapsto F_i|_{\bigcup \mathfrak{S}}$ of the pointwise uniformity.

*Proof.* The uniformity of uniform convergence on $\mathfrak{S}$ is the infimum over $K \in \mathfrak{S}$ of the pullbacks along $f \mapsto f|_K$ of the uniformity of uniform convergence on $K$. Pullbacks commute with infima. For each $K$, the restricted family $(F_i|_K)$ is equicontinuous on the compact space $K$, so the theorem replaces the uniform term for $K$ by the pointwise term for $K$. The infimum of the pointwise uniformities on the sets $K$ is the pointwise uniformity on $\bigcup \mathfrak{S}$. $\square$

::: mathlib
`EquicontinuousOn.comap_uniformOnFun_eq` · `Mathlib.Topology.UniformSpace.Ascoli`

The corollary, with the hypotheses `∀ K ∈ 𝔖, IsCompact K` and `∀ K ∈ 𝔖, EquicontinuousOn F K`. The right side is the pullback along `(⋃₀ 𝔖).domRestrict ∘ F`.

<?decl EquicontinuousOn.comap_uniformOnFun_eq?>
:::

- `EquicontinuousOn.isUniformInducing_uniformOnFun_iff_pi'`: the form with uniform inducing maps.
- `EquicontinuousOn.inducing_uniformOnFun_iff_pi'`: the form with inducing maps.
- `EquicontinuousOn.tendsto_uniformOnFun_iff_pi'`: the form with convergence along a filter: on such a family, uniform convergence on each $K \in \mathfrak{S}$ is pointwise convergence on $\bigcup \mathfrak{S}$.

With the theorem of Tychonoff, the corollary gives the theorem of Arzelà and Ascoli: an equicontinuous set of functions whose closure in the pointwise topology is compact is relatively compact for uniform convergence on compact sets. Section 5 lists this result, `ArzelaAscoli.isCompact_of_equicontinuous`, and Chapter 11 proves the form for bounded functions on a compact metric space.

### Examples

**Example (A Lipschitz family).** Let $F_c(x) = \sin(x + c)$ for $c \in \mathbb{R}$, as functions $\mathbb{R} \to \mathbb{R}$. Each $F_c$ is $1$-Lipschitz, since $|\sin a - \sin b| \le |a - b|$. So for $\varepsilon > 0$ the choice $\delta = \varepsilon$ gives $|F_c(x) - F_c(y)| < \varepsilon$ whenever $|x - y| < \delta$, for all $c$. The family is uniformly equicontinuous, and so equicontinuous. The same argument works for each family of $L$-Lipschitz maps with one constant $L$.

**Example (The powers $x^n$).** Let $F_n(x) = x^n$ on $[0, 1]$. The family is not equicontinuous at $1$. Let $N$ be a neighbourhood of $1$, and choose $y < 1$ in $N$. Since $y^n \to 0$, there is $n$ with $y^n < 1/2$, so $|F_n(1) - F_n(y)| > 1/2$. At a point $x_0 < 1$, choose $a$ with $x_0 < a < 1$. On $[0, a]$, $|x^n - y^n| \le n a^{n - 1} |x - y|$, and $n a^{n - 1} \to 0$, so $M = \sup_n n a^{n - 1}$ is finite. So $\delta = \min(a - x_0, \varepsilon / M)$ works for all $n$, and the family is equicontinuous at each $x_0 < 1$. The pointwise limit is $0$ on $[0, 1)$ and $1$ at $1$: the closure in $\alpha^X$ of the family contains a function that is not continuous, and this agrees with the proposition on closures.

**Example (Fast oscillation).** Let $F_n(x) = \sin(n x)$ on $\mathbb{R}$. Each $F_n$ is continuous, and $F_n(0) = 0$. For each neighbourhood $N$ of $0$, the point $\pi / (2n)$ is in $N$ for large $n$, and $F_n(\pi / (2n)) = 1$. So the family is not equicontinuous at $0$.

**Counterexample (Compactness is needed).** Let $F_n(x) = \max(0, 1 - |x - n|)$ on $\mathbb{R}$, a tent of height $1$ at $n$. Each $F_n$ is $1$-Lipschitz, so the family is equicontinuous. For each $x$, $F_n(x) = 0$ once $n > x + 1$, so $F_n \to 0$ pointwise. But $\sup_x F_n(x) = 1$, so the convergence is not uniform. The theorem fails because $\mathbb{R}$ is not compact. On each compact $K = [-m, m]$, the corollary applies, and indeed $F_n = 0$ on $K$ for $n > m + 1$.

### The library around it

- `EquicontinuousAt`: equicontinuity at one point; Section 5 describes it.
- `Equicontinuous.continuous` and `EquicontinuousAt.continuousAt`: the members are continuous.
- `equicontinuous_finite`: a finite family of continuous maps is equicontinuous.
- `UniformEquicontinuous.equicontinuous`: uniform equicontinuity implies equicontinuity.
- `CompactSpace.uniformEquicontinuous_of_equicontinuous`: the converse on a compact space.
- `LipschitzWith.uniformEquicontinuous`: a family of maps with one Lipschitz constant is uniformly equicontinuous.
- `uniformEquicontinuous_iff_uniformContinuous`: the uniform analogue of the theorem on continuity.
- `equicontinuousAt_iff_continuousAt`: the pointwise form of the theorem on continuity.
- `Filter.Tendsto.continuous_of_equicontinuous`: a pointwise limit of an equicontinuous family is continuous.
- `UniformFun.hasBasis_uniformity` and `UniformOnFun.gen`: the bases of the uniformities of uniform convergence.
- `UniformFun.ofFun`: the map from functions to the type synonym.

### Exercises

1. (A) Show that the family $F_n(x) = x / n$ on $\mathbb{R}$ is uniformly equicontinuous.
2. (A) Show that the family $F_n(x) = \sqrt{x + 1/n}$ on $[0, 1]$ is equicontinuous. Use the uniform continuity of $\sqrt{x}$ on $[0, 2]$.
3. (A) Show that the family $F_c(x) = c x$, $c \in \mathbb{R}$, is not equicontinuous at any point of $\mathbb{R}$.
4. (B) Prove that an equicontinuous family on a compact space is uniformly equicontinuous, by the argument of the theorem of Heine in Section 1.
5. (B) Let $(F_n)$ be an equicontinuous sequence on a space $X$ that converges pointwise on a dense set $D$. Show that it converges pointwise on $X$ when $\alpha$ is complete.
6. (B) Use the theorem on pointwise and uniform convergence to show: if an equicontinuous sequence of functions $[0, 1] \to \mathbb{R}$ converges pointwise, then it converges uniformly.
7. (C) Prove the theorem of Arzelà and Ascoli for $C([0, 1], \mathbb{R})$ from the corollary and the theorem of Tychonoff: a closed, bounded and equicontinuous set of functions is compact.
8. (L) State the theorem on equicontinuity as continuity in Lean for the family `fun n : ℕ ↦ fun x : ℝ ↦ x / (n + 1)`, and prove the equicontinuity with `LipschitzWith.uniformEquicontinuous`.

### Notes and history

Equicontinuity appears in the work of Giulio Ascoli and Cesare Arzelà on compact sets of functions on an interval. The general form with uniform spaces and families of compact sets follows Bourbaki, *General Topology*, Chapter X. The Mathlib proofs state each result for a family $F : \iota \to X \to \alpha$ and not for a set, so that the results apply to bundled maps such as `C(X, α)` and to continuous linear maps with no change of type.

### Reference

<?reference?>
