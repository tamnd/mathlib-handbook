---
title: Locality, products and smoothness of immersions
kind: theory
modules:
  - Mathlib.Geometry.Manifold.Immersion
  - Mathlib.Geometry.Manifold.LocalSourceTargetProperty
explains:
  E3: []
  E2: [Manifold.IsImmersionAt.congr_of_eventuallyEq, Manifold.IsImmersionAtOfComplement.congr_F, Manifold.IsImmersionOfComplement.congr_F, IsOpen.isImmersionAtOfComplement, Manifold.IsImmersion.prodMap, Manifold.IsImmersionAt.contMDiffAt, Manifold.IsImmersion.contMDiff, Manifold.IsImmersion.isDiffImmersionAt, Manifold.IsImmersion.mfderiv_injective, ContMDiffAt.iff_comp_isImmersionAt, ContMDiff.iff_comp_isImmersion, Manifold.IsImmersionOfComplement.sumInl, Manifold.IsImmersionOfComplement.sumInr]
  E1: auto
lower:
  Manifold.IsImmersionAt.congr_of_eventuallyEq: "the locality of Manifold.IsImmersionAt, the case of immersions of Manifold.LiftSourceTargetPropertyAt.congr_of_eventuallyEq"
  Manifold.IsImmersionAtOfComplement.congr_F: "the change of complement along a continuous linear isomorphism, Manifold.IsImmersionAtOfComplement.trans_F in both directions"
  Manifold.IsImmersionOfComplement.congr_F: "the global form of Manifold.IsImmersionAtOfComplement.congr_F, applied at each point"
  IsOpen.isImmersionAtOfComplement: "the case of immersions with a fixed complement of IsOpen.liftSourceTargetPropertyAt, the openness of a property of local presentations"
  Manifold.IsImmersion.prodMap: "the global form of Manifold.IsImmersionAt.prodMap, with the product of the two chosen complements"
  Manifold.IsImmersionAt.contMDiffAt: "a consequence of the normal form of Manifold.IsImmersionAt: a continuous linear map in charts is smooth"
  Manifold.IsImmersion.contMDiff: "the global form of Manifold.IsImmersionAt.contMDiffAt, applied at each point"
  Manifold.IsImmersion.isDiffImmersionAt: "the global form of Manifold.IsImmersionAt.isDiffImmersionAt, applied at each point with the chosen complement"
  Manifold.IsImmersion.mfderiv_injective: "the global form of Manifold.IsImmersionAt.mfderiv_injective, applied at each point"
  ContMDiffAt.iff_comp_isImmersionAt: "a smoothness test through Manifold.IsImmersionAt, the left inverse of the normal form applied in charts"
  ContMDiff.iff_comp_isImmersion: "the global form of ContMDiffAt.iff_comp_isImmersionAt, applied at each point"
  Manifold.IsImmersionOfComplement.sumInl: "an example of Manifold.IsImmersionOfComplement with a one point complement, the identity in the lifted charts of IsManifold.disjointUnion"
  Manifold.IsImmersionOfComplement.sumInr: "the mirror of Manifold.IsImmersionOfComplement.sumInl, through Diffeomorph.sumComm and Manifold.IsImmersionOfComplement.comp_diffeomorph"
families: []
requires: [V23.C02, V23.C03, V23.C04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Locality, products and smoothness of immersions

### Overview

Section 1 of this chapter defines an immersion by its local normal form: in suitable charts the map is the inclusion $u \mapsto (u, 0)$, followed by a continuous linear isomorphism. It proves that the set of points where a map is an immersion is open, that products of immersions at points are immersions, and that the differential of an immersion of class $C^n$ with $n \ge 1$ has a continuous left inverse. This section collects the supporting results that the library proves for immersions. Section 3 proves the same results for submersions.

The results answer five questions. First, does the property depend only on the map near the point? Yes. Second, how much does the complement $F$ matter? Only up to a continuous linear isomorphism. Third, do the results at a point give results for immersions, with one complement at all points? Yes, for openness, products, smoothness and the differential. Fourth, is an immersion smooth, and can an immersion test the smoothness of other maps? An immersion of class $C^n$ is a $C^n$ map, and a continuous map $f$ is $C^n$ if $\varphi \circ f$ is $C^n$ for an immersion $\varphi$. Fifth, what are simple examples? The two inclusions of a disjoint union are immersions with a one point complement.

### Definitions

Throughout, $M$ is a $C^n$ manifold modelled on $(E, H, I)$, and $N$ is one modelled on $(E'', G, J)$. For a chart $\varphi$, the extended chart is $\tilde\varphi = I \circ \varphi$. The model maps are $\iota(u) = (u, 0)$ and $\pi_1(u, w) = u$, so $\pi_1 \circ \iota = \mathrm{id}_E$. A *presentation* of an immersion $f$ at $x$ with complement $F$ is a local presentation $(\varphi, \psi)$ at $x$ together with a continuous linear isomorphism $A : E \times F \to E''$ such that $\tilde\psi \circ f \circ \tilde\varphi^{-1} = A \circ \iota$ on $\tilde\varphi(\operatorname{dom}\varphi)$, as in Section 1.

This section adds no new definitions. Mathlib has four predicates: `Manifold.IsImmersionAtOfComplement` for a fixed complement at a point, `Manifold.IsImmersionAt` for some complement at a point, `Manifold.IsImmersionOfComplement` for a fixed complement at all points, and `Manifold.IsImmersion` for one complement at all points.

::: mathlib
`Manifold.IsImmersionOfComplement` · `Mathlib.Geometry.Manifold.Immersion`

`IsImmersionOfComplement F I J n f` is `∀ x, IsImmersionAtOfComplement F I J n f x`. `IsImmersionOfComplement.isImmersion` turns it into `IsImmersion I J n f`, and `IsImmersion.isImmersionOfComplement_complement` goes back with the complement `IsImmersion.complement`. Most global results are proved for `IsImmersionOfComplement` and then moved to `IsImmersion` with these two lemmas.

<?decl Manifold.IsImmersionOfComplement?>
<?decl Manifold.IsImmersionOfComplement.isImmersion?>
<?decl Manifold.IsImmersion.isImmersionOfComplement_complement?>
:::

### Theorems and proofs

**Proposition (Locality).** Let $f$ be an immersion at $x$ with complement $F$, and let $g : M \to N$ agree with $f$ on a neighbourhood of $x$. Then $g$ is an immersion at $x$ with complement $F$. In particular, if $f$ is an immersion at $x$, then $g$ is an immersion at $x$.

*Proof.* Take a presentation $(\varphi, \psi, A)$ of $f$ at $x$ and an open set $U \ni x$ on which $f = g$, and let $\varphi'$ be the restriction of $\varphi$ to $\operatorname{dom}\varphi \cap U$, a chart of the maximal atlas. The normal form of $f$ holds for $(\varphi', \psi)$, because it holds on the larger set $\tilde\varphi(\operatorname{dom}\varphi)$. On $\operatorname{dom}\varphi'$ the maps $f$ and $g$ agree, so $g(\operatorname{dom}\varphi') \subseteq \operatorname{dom}\psi$ and $\tilde\psi \circ g \circ \tilde\varphi'^{-1} = A \circ \iota$ on $\tilde\varphi'(\operatorname{dom}\varphi')$. So $(\varphi', \psi, A)$ is a presentation of $g$ at $x$. $\square$

The proof uses only that the chart condition of immersions is local in the source, in the sense of Section 1, so it is the general lemma on local presentations.

::: mathlib
`Manifold.IsImmersionAt.congr_of_eventuallyEq` · `Mathlib.Geometry.Manifold.Immersion`

The hypothesis is `f =ᶠ[𝓝 x] g`. The proof applies `IsImmersionAtOfComplement.congr_of_eventuallyEq` to the chosen complement, and that lemma is `Manifold.LiftSourceTargetPropertyAt.congr_of_eventuallyEq` for the chart condition of immersions. `IsImmersionAt.congr_iff` gives the equivalence.

<?decl Manifold.IsImmersionAt.congr_of_eventuallyEq?>
<?decl Manifold.IsImmersionAtOfComplement.congr_of_eventuallyEq?>
<?decl Manifold.IsImmersionAt.congr_iff?>
:::

**Proposition (Change of complement).** Let $e : F \to F'$ be a continuous linear isomorphism. Then $f$ is an immersion at $x$ with complement $F$ if and only if it is an immersion at $x$ with complement $F'$. So $f$ is an immersion with complement $F$ if and only if it is an immersion with complement $F'$.

*Proof.* Let $(\varphi, \psi, A)$ be a presentation with complement $F$, and put $A' = A \circ (\mathrm{id}_E \times e^{-1}) : E \times F' \to E''$, a continuous linear isomorphism. Then $A'(u, 0) = A(u, e^{-1}(0)) = A(u, 0)$, so $(\varphi, \psi, A')$ is a presentation with complement $F'$. The converse uses $e^{-1}$ in place of $e$. The global statement follows at each point. $\square$

::: mathlib
`Manifold.IsImmersionAtOfComplement.congr_F` · `Mathlib.Geometry.Manifold.Immersion`

`IsImmersionAtOfComplement.congr_F (e : F ≃L[𝕜] F')` is the equivalence at a point, and `IsImmersionOfComplement.congr_F` is the global equivalence. Both come from `trans_F`, which composes `((ContinuousLinearEquiv.refl 𝕜 E).prodCongr e.symm)` with `h.equiv`.

<?decl Manifold.IsImmersionAtOfComplement.congr_F?>
<?decl Manifold.IsImmersionOfComplement.congr_F?>
<?decl Manifold.IsImmersionAtOfComplement.trans_F?>
<?decl ContinuousLinearEquiv.prodCongr?>
:::

**Proposition (Openness with a fixed complement).** For each $F$, the set of points $x$ at which $f$ is an immersion with complement $F$ is open.

*Proof.* Fix $F$ and take as the property of triples the existence of an isomorphism $A : E \times F \to E''$ with the normal form. The theorem on openness of Section 1 then gives the claim. $\square$

The set of points where $f$ is an immersion for some complement is the union of these open sets over all $F$ in the universe of $E''$, so it is also open. This is `IsOpen.isImmersionAt` of Section 1.

::: mathlib
`IsOpen.isImmersionAtOfComplement` · `Mathlib.Geometry.Manifold.Immersion`

The statement is `IsOpen {x | IsImmersionAtOfComplement F I J n f x}`, and the proof is the general lemma `IsOpen.liftSourceTargetPropertyAt`.

<?decl IsOpen.isImmersionAtOfComplement?>
<?decl IsOpen.liftSourceTargetPropertyAt?>
:::

**Proposition (Products of immersions).** Let $M'$ and $N'$ be $C^n$ manifolds modelled on $(E', H', I')$ and $(E''', G', J')$. If $f : M \to N$ and $g : M' \to N'$ are immersions, then $f \times g : M \times M' \to N \times N'$ is an immersion.

*Proof.* Let $F$ and $F'$ be complements for $f$ and $g$ at all points. Let $(x, x') \in M \times M'$. By the proposition on products of Section 1, $f \times g$ is an immersion at $(x, x')$ with complement $F \times F'$. The complement does not depend on the point, so $f \times g$ is an immersion with complement $F \times F'$. $\square$

::: mathlib
`Manifold.IsImmersion.prodMap` · `Mathlib.Geometry.Manifold.Immersion`

The statement is `IsImmersion (I.prod I') (J.prod J') n (Prod.map f g)`, with `IsManifold` on all four manifolds. The proof applies `IsImmersionOfComplement.prodMap` to the two chosen complements and ends with `IsImmersionOfComplement.isImmersion`. The reordering of the factors is `ContinuousLinearEquiv.prodProdProdComm`.

<?decl Manifold.IsImmersion.prodMap?>
<?decl Manifold.IsImmersionOfComplement.prodMap?>
<?decl ContinuousLinearEquiv.prodProdProdComm?>
:::

**Proposition (Smoothness).** If $f$ is an immersion at $x$ of class $C^n$, then $f$ is $C^n$ at $x$. An immersion of class $C^n$ is a $C^n$ map.

*Proof.* Let $(\varphi, \psi, A)$ be a presentation at $x$. For $y \in \operatorname{dom}\varphi$ the point $f(y)$ lies in $\operatorname{dom}\psi$, so $f(y) = \tilde\psi^{-1}(A(\iota(\tilde\varphi(y))))$, and $f$ is continuous on $\operatorname{dom}\varphi$. In the charts $\varphi$ and $\psi$, the map $f$ reads $A \circ \iota$, a continuous linear map, which is $C^\infty$ on $E$. By the corollary on the independence of the charts of Chapter 3, Section 1, $f$ is $C^n$ at each point of the open set $\operatorname{dom}\varphi$, and in particular at $x$. The global statement follows at each point. $\square$

So the definition needs no hypothesis of differentiability. The example $t \mapsto t^3$ of Section 1 shows that the converse fails.

::: mathlib
`Manifold.IsImmersionAt.contMDiffAt` · `Mathlib.Geometry.Manifold.Immersion`

The conclusion `CMDiffAt n f x` is notation for `ContMDiffAt I J n f x`. The stronger `IsImmersionAtOfComplement.contMDiffOn` gives smoothness on `h.domChart.source`, and `IsImmersion.contMDiff` gives `ContMDiff I J n f`. No `IsManifold` hypothesis is needed.

<?decl Manifold.IsImmersionAt.contMDiffAt?>
<?decl Manifold.IsImmersionAtOfComplement.contMDiffOn?>
<?decl Manifold.IsImmersion.contMDiff?>
:::

**Corollary (Differentials of an immersion).** Let $n \ge 1$, and let $f : M \to N$ be an immersion of class $C^n$. Then at every $x \in M$ the differential $df_x$ has a continuous linear left inverse, and so it is injective.

*Proof.* At each $x$, the map $f$ is an immersion at $x$ with the chosen complement. The theorem on the differential of an immersion of Section 1 gives the left inverse at $x$, and a map with a left inverse is injective. $\square$

::: mathlib
`Manifold.IsImmersion.isDiffImmersionAt` · `Mathlib.Geometry.Manifold.Immersion`

The arguments are `h : IsImmersion I J n f`, `hn : n ≠ 0` and a point `x`, and the result is `IsDiffImmersionAt I J f x`. `IsImmersion.mfderiv_injective` gives `Function.Injective (mfderiv I J f x)` with the same arguments.

<?decl Manifold.IsImmersion.isDiffImmersionAt?>
<?decl Manifold.IsImmersion.mfderiv_injective?>
<?decl IsDiffImmersionAt?>
:::

**Proposition (Smoothness through an immersion).** Let $N'$ be a $C^n$ manifold modelled on $(E''', G', J')$, let $f : M \to N$ be a map, and let $\Phi : N \to N'$ be an immersion at $f(x)$ of class $C^n$. Then $f$ is $C^n$ at $x$ if and only if $f$ is continuous at $x$ and $\Phi \circ f$ is $C^n$ at $x$. If $\Phi$ is an immersion, then $f$ is $C^n$ if and only if $f$ is continuous and $\Phi \circ f$ is $C^n$.

*Proof.* If $f$ is $C^n$ at $x$, it is continuous at $x$, and $\Phi \circ f$ is $C^n$ at $x$ because $\Phi$ is $C^n$ at $f(x)$ by the proposition on smoothness. Conversely, take a presentation $(\varphi, \psi, A)$ of $\Phi$ at $f(x)$, and by continuity an open set $t \ni x$ with $f(t) \subseteq \operatorname{dom}\varphi$. Let $f'$ be $f$ read in the preferred chart at $x$ and in $\varphi$; then $\Phi \circ f$ read in the same chart at $x$ and in $\psi$ is $A \circ \iota \circ f'$, and it is $C^n$ by the corollary on the independence of the charts of Chapter 3, Section 1. So $f' = \pi_1 \circ A^{-1} \circ (A \circ \iota \circ f')$ is $C^n$, because $\pi_1 \circ A^{-1}$ is continuous linear. The same corollary, for the open set $t$, shows that $f$ is $C^n$ at $x$. The global statement follows at each point. $\square$

The hypothesis of continuity cannot be dropped, because an immersion need not be injective. The figure eight below shows this.

::: mathlib
`ContMDiffAt.iff_comp_isImmersionAt` · `Mathlib.Geometry.Manifold.Immersion`

The statement is `CMDiffAt n f x ↔ ContinuousAt f x ∧ CMDiffAt n (φ ∘ f) x` for `hφ : IsImmersionAt J J' n φ (f x)`. It comes from `ContMDiffAt.iff_comp_isImmersionAtOfComplement`. The global form `ContMDiff.iff_comp_isImmersion` asks for `IsImmersion J J' n φ` and gives `CMDiff n f ↔ Continuous f ∧ CMDiff n (φ ∘ f)`. A comment in the source says that `φ` need not be inducing.

<?decl ContMDiffAt.iff_comp_isImmersionAt?>
<?decl ContMDiffAt.iff_comp_isImmersionAtOfComplement?>
<?decl ContMDiff.iff_comp_isImmersion?>
:::

**Proposition (Inclusions of a disjoint union).** Let $M$ and $M'$ be $C^n$ manifolds with the same model $I$, and let $\iota_1 : M \to M \sqcup M'$ and $\iota_2 : M' \to M \sqcup M'$ be the two inclusions, written $\iota$ and $\iota'$ in Chapter 2, Section 4. Then $\iota_1$ and $\iota_2$ are immersions with the one point complement $\{0\}$.

*Proof.* By the theorem on disjoint unions of manifolds of Chapter 2, Section 4, $M \sqcup M'$ is a $C^n$ manifold, and the lift $\varphi_x^{\iota}$ of the preferred chart $\varphi_x$ of $M$ is its preferred chart at $\iota_1(x)$. Take $\varphi = \varphi_x$, $\psi = \varphi_x^{\iota}$, and $A(u, 0) = u$. Then $\iota_1(\operatorname{dom}\varphi_x)$ is the source of $\varphi_x^{\iota}$, and $\tilde\psi \circ \iota_1 \circ \tilde\varphi^{-1}(u) = I(\varphi_x(\varphi_x^{-1}(I^{-1}(u)))) = u = A(u, 0)$ on the target of $\tilde\varphi_x$. For $\iota_2$, the swap $\Phi : M' \sqcup M \to M \sqcup M'$ is a $C^n$ diffeomorphism, because both $\Phi$ and $\Phi^{-1}$ read $u \mapsto u$ in the lifted charts. The inclusion $\iota_2$ is $\Phi$ composed with the first inclusion of $M' \sqcup M$, so it is an immersion by the theorem on the first properties of immersions of Section 1. $\square$

::: mathlib
`Manifold.IsImmersionOfComplement.sumInl` · `Mathlib.Geometry.Manifold.Immersion`

The statement is `IsImmersionOfComplement Unit I I n (@Sum.inl M M')`, with `IsManifold I n` on `M` and `M'`. The proof uses `IsImmersionAtOfComplement.mk_of_continuousAt_of_extChartAt` with the isomorphism `ContinuousLinearEquiv.prodUnique`. `IsImmersionOfComplement.sumInr` rewrites with `Diffeomorph.sumComm_inl` and applies `IsImmersionOfComplement.comp_diffeomorph` to `Diffeomorph.sumComm`.

<?decl Manifold.IsImmersionOfComplement.sumInl?>
<?decl Manifold.IsImmersionOfComplement.sumInr?>
<?decl Manifold.IsImmersionAtOfComplement.mk_of_continuousAt_of_extChartAt?>
<?decl Diffeomorph.sumComm?>
:::

### Examples

**Example (Maps into the circle).** Let $\gamma : \mathbb{R} \to \mathbb{R}^2$, $\gamma(t) = (\cos t, \sin t)$. Section 1 shows that $\gamma$ is an immersion at every point with complement $\mathbb{R}$, so it is an immersion of class $C^\infty$. By the proposition on smoothness through an immersion, a map $h : M \to \mathbb{R}$ is $C^\infty$ if and only if it is continuous and the two functions $\cos \circ h$ and $\sin \circ h$ are $C^\infty$. The continuity is needed: for the map $h : \mathbb{R} \to \mathbb{R}$ that is $0$ on $(-\infty, 0)$ and $2\pi$ on $[0, \infty)$, the map $\gamma \circ h$ is the constant $(1, 0)$, but $h$ is not continuous.

**Example (The figure eight).** Let $\beta(t) = (\sin 2t, \sin t)$, the immersion of Section 1 with $\beta(0) = \beta(\pi) = (0, 0)$. Let $h : \mathbb{R} \to \mathbb{R}$ be $0$ on $(-\infty, 0]$ and $\pi$ on $(0, \infty)$. Then $\beta \circ h$ is the constant map $(0, 0)$, so it is $C^\infty$, but $h$ is not continuous at $0$. So the proposition fails without the hypothesis of continuity.

**Example (A torus in four dimensions).** By the proposition on products of immersions, $\gamma \times \gamma : \mathbb{R}^2 \to \mathbb{R}^2 \times \mathbb{R}^2$ is an immersion with complement $\mathbb{R} \times \mathbb{R}$. Its image is the product of two circles. By the corollary on differentials, $d(\gamma \times \gamma)_{(s, t)}$ is injective at each point. Directly, it sends $(a, b)$ to $(a\gamma'(s), b\gamma'(t))$, and $\gamma'(s) \ne 0$.

**Example (Two copies of a line).** Let $M = M' = \mathbb{R}$. The inclusions $\iota_1, \iota_2 : \mathbb{R} \to \mathbb{R} \sqcup \mathbb{R}$ are immersions with complement $\{0\}$, by the proposition on disjoint unions. In the lifted charts each one reads $u \mapsto u$, so its differential at each point is the identity of $\mathbb{R}$.

**Example (A change of complement).** The inclusion $u \mapsto (u, 0)$ of $\mathbb{R}$ into $\mathbb{R}^2$ is an immersion with complement $\mathbb{R}$ and $A = \mathrm{id}$. The map $e(w) = 2w$ is a continuous linear isomorphism of $\mathbb{R}$, and the proof of the change of complement gives the new isomorphism $A'(u, w) = (u, w/2)$. Both have the same values on $\mathbb{R} \times \{0\}$.

### The library around it

The file `Mathlib.Geometry.Manifold.Immersion` proves these supporting results.

- `Manifold.IsImmersionAt.congr_of_eventuallyEq`: a map that is eventually equal near $x$ to an immersion at $x$ is an immersion at $x$.
- `Manifold.IsImmersionAtOfComplement.congr_F`: an immersion at $x$ with complement `F` is one with complement `F'` for each `F ≃L[𝕜] F'`, and conversely.
- `Manifold.IsImmersionOfComplement.congr_F`: the same equivalence for immersions with a fixed complement at all points.
- `IsOpen.isImmersionAtOfComplement`: the set of points where `f` is an immersion with complement `F` is open.
- `Manifold.IsImmersion.prodMap`: the product of two immersions is an immersion.
- `Manifold.IsImmersionAt.contMDiffAt`: an immersion at `x` is `C^n` at `x`.
- `Manifold.IsImmersion.contMDiff`: an immersion is a `C^n` map.
- `Manifold.IsImmersion.isDiffImmersionAt`: for `n ≠ 0`, the differential of an immersion has a continuous left inverse at each point.
- `Manifold.IsImmersion.mfderiv_injective`: for `n ≠ 0`, the differential of an immersion is injective at each point.
- `ContMDiffAt.iff_comp_isImmersionAt`: a map is `C^n` at `x` if and only if it is continuous at `x` and its composite with an immersion at `f x` is `C^n` at `x`.
- `ContMDiff.iff_comp_isImmersion`: a map is `C^n` if and only if it is continuous and its composite with an immersion is `C^n`.
- `Manifold.IsImmersionOfComplement.sumInl`: the left inclusion of a disjoint union is an immersion with complement `Unit`.
- `Manifold.IsImmersionOfComplement.sumInr`: the right inclusion of a disjoint union is an immersion with complement `Unit`.

The file has the same results with a fixed complement, for example `IsImmersionOfComplement.contMDiff` and `ContMDiff.iff_comp_isImmersionOfComplement`. `IsImmersionAtOfComplement.continuousAt` gives continuity without smoothness, and `IsImmersionAtOfComplement.writtenInCharts` is the normal form of a presentation. The file lists the composite of two immersions as a TODO; Section 1 proves only the case of a diffeomorphism after an immersion, `IsImmersion.comp_diffeomorph`.

::: mathlib
`Manifold.IsImmersionAtOfComplement.writtenInCharts` · `Mathlib.Geometry.Manifold.Immersion`

The statement is that `(h.codChart.extend J) ∘ f ∘ (h.domChart.extend I).symm` equals `h.equiv ∘ (·, 0)` on `(h.domChart.extend I).target`. It is the equation $\tilde\psi \circ f \circ \tilde\varphi^{-1} = A \circ \iota$ of the presentation.

<?decl Manifold.IsImmersionAtOfComplement.writtenInCharts?>
<?decl Manifold.IsImmersionAtOfComplement.continuousAt?>
<?decl Manifold.IsImmersionOfComplement.contMDiff?>
:::

### Exercises

1. (A) Let $f$ be an immersion at $x$ with complement $F$. Show from the definition that $f$ is continuous at $x$, without the proposition on smoothness. Hint: write $f$ on $\operatorname{dom}\varphi$ as $\tilde\psi^{-1} \circ A \circ \iota \circ \tilde\varphi$.
2. (A) Let $U \subseteq N$ be open, and let $h : M \to U$ be a map. Show that $h$ is $C^n$ if and only if it is continuous and its composite with the inclusion $U \to N$ is $C^n$. Hint: the inclusion is an immersion by Section 1.
3. (A) Let $f$ be an immersion with complement $\mathbb{R}^2$. Show that $f$ is an immersion with complement $\mathbb{C}$, seen as a real normed space.
4. (B) Let $f : \mathbb{R} \to \mathbb{R}^2$ be an immersion at $0$, and let $g = f$ on $(-1, 1)$ and $g = 0$ outside. Show that $g$ is an immersion at $0$, and give a point where $g$ is not an immersion of class $C^1$. Hint: use the proposition on locality, and the corollary on differentials at a point where $g$ is locally constant.
5. (B) Show that the map $\mathbb{R} \sqcup \mathbb{R} \to \mathbb{R}$ that is the identity on each copy is $C^\infty$ and is an immersion at every point. Hint: compose with the inclusions and use the lifted charts.
6. (B) Let $\gamma$ be the map of the examples, and let $h : \mathbb{R} \to \mathbb{R}$ be continuous with $\gamma \circ h$ of class $C^1$. Show that $h$ is $C^1$, and compute $h'$ in terms of $\gamma \circ h$.
7. (C) Let $\Phi : N \to N'$ be an injective immersion that is a homeomorphism onto its image. Show that a map $f : M \to N$ is $C^n$ if and only if $\Phi \circ f$ is $C^n$. Hint: show that continuity of $\Phi \circ f$ gives continuity of $f$.

### Notes and history

The proofs of this section use only the normal form and the general lemmas on local presentations, so they need no inverse function theorem. The smoothness test through an immersion is the property that makes immersed and embedded submanifolds usable: a map into the submanifold is smooth if and only if it is continuous and smooth as a map into the ambient manifold. For an embedding, as in Section 2, the continuity follows from the continuity of the composite, as Exercise 7 shows.

### Reference

<?reference?>
