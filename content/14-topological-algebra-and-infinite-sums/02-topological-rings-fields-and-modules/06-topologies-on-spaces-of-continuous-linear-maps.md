---
title: Topologies on spaces of continuous linear maps
kind: api
modules:
  - Mathlib.Topology.Algebra.Module.Spaces.UniformConvergenceCLM
  - Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
  - Mathlib.Topology.Algebra.Module.Spaces.CompactConvergenceCLM
  - Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM
  - Mathlib.Topology.Algebra.Module.UniformConvergence
explains:
  E2: [UniformConvergenceCLM, UniformConvergenceCLM.tendsto_iff_tendstoUniformlyOn, UniformConvergenceCLM.continuousSMul, UniformConvergenceCLM.completeSpace, ContinuousLinearMap.completeSpace, CompactConvergenceCLM, PointwiseConvergenceCLM, PointwiseConvergenceCLM.tendsto_iff_forall_tendsto, ContinuousLinearMap.postcomp, ContinuousLinearEquiv.arrowCongr, UniformConvergenceCLM.instTopologicalSpace, UniformConvergenceCLM.instIsTopologicalAddGroup, UniformOnFun.continuousSMul_induced_of_image_bounded, ContinuousLinearMap.topologicalSpace, ContinuousLinearMap.isTopologicalAddGroup, ContinuousLinearMap.continuousSMul, ContinuousLinearMap.toPointwiseConvergenceCLM, PointwiseConvergenceCLM.evalCLM, PointwiseConvergenceCLM.equivWeakDual, PointwiseConvergenceCLM.continuous_of_continuous_eval]
  E1: auto
lower:
  UniformConvergenceCLM: "the general construction behind the topologies on E →SL[σ] F: the main uses are ContinuousLinearMap.topologicalSpace, CompactConvergenceCLM and PointwiseConvergenceCLM"
  UniformConvergenceCLM.instTopologicalSpace: "the API of UniformConvergenceCLM: the topology induced from UniformOnFun"
  UniformConvergenceCLM.instIsTopologicalAddGroup: "the API of UniformConvergenceCLM: the group structure, inherited from UniformOnFun"
  UniformOnFun.continuousSMul_induced_of_image_bounded: "a technical step of the proof of UniformConvergenceCLM.continuousSMul: the general form for an induced topology"
  ContinuousLinearMap.topologicalSpace: "the case of UniformConvergenceCLM.instTopologicalSpace for the bounded sets"
  ContinuousLinearMap.isTopologicalAddGroup: "the case of UniformConvergenceCLM.instIsTopologicalAddGroup for the bounded sets"
  ContinuousLinearMap.continuousSMul: "the case of UniformConvergenceCLM.continuousSMul for the bounded sets"
  PointwiseConvergenceCLM: "the case of UniformConvergenceCLM for the finite sets"
  ContinuousLinearMap.toPointwiseConvergenceCLM: "the API of PointwiseConvergenceCLM: the identity map from the topology of bounded convergence"
  PointwiseConvergenceCLM.evalCLM: "the API of PointwiseConvergenceCLM: evaluation at a point as a continuous linear map"
  PointwiseConvergenceCLM.equivWeakDual: "the API of PointwiseConvergenceCLM: the link with WeakDual for the scalar field"
  PointwiseConvergenceCLM.tendsto_iff_forall_tendsto: "the case of UniformConvergenceCLM.tendsto_iff_tendstoUniformlyOn for the finite sets"
  PointwiseConvergenceCLM.continuous_of_continuous_eval: "a consequence of PointwiseConvergenceCLM.tendsto_iff_forall_tendsto for the neighbourhood filters"
families: []
requires: [V07, V13.C01, V13.C04, V14.C01]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Topologies on spaces of continuous linear maps

### Overview

The set of continuous linear maps from $E$ to $F$ is a vector space, and analysis needs a topology on it. There are several natural choices. A sequence of maps $f_n$ can converge to $f$ at each point, uniformly on compact sets, or uniformly on bounded sets. For normed spaces the last choice gives the operator norm topology. For general topological vector spaces there is no norm, but the three notions still make sense.

Mathlib uses one construction for all of them. For a family $\mathfrak{S}$ of subsets of $E$, the type `UniformConvergenceCLM σ F 𝔖` is a copy of `E →SL[σ] F` with the topology of uniform convergence on the sets of $\mathfrak{S}$. The bounded sets give the default topology on `E →SL[σ] F`, the compact sets give `CompactConvergenceCLM`, and the finite sets give `PointwiseConvergenceCLM`. This section describes the general construction and the three special cases.

### The library around it

#### The general construction

Let $E$ and $F$ be topological vector spaces, with $F$ a topological additive group, and let $\mathfrak{S}$ be a set of subsets of $E$. The type `UniformConvergenceCLM σ F 𝔖` has the notation `E →SLᵤ[σ, 𝔖] F`, and `E →Lᵤ[𝕜, 𝔖] F` for the case $\sigma = \mathrm{id}$. Its elements are continuous semilinear maps, and `ContinuousLinearMap.toUniformConvergenceCLM 𝔖` is the linear equivalence from `E →SL[σ] F`. The topology `UniformConvergenceCLM.instTopologicalSpace` is induced from the space `UniformOnFun` of all functions with the topology of uniform convergence on $\mathfrak{S}$. When $F$ is a uniform group, there is a uniform structure too, `UniformConvergenceCLM.instUniformSpace`, and the two structures agree (`UniformConvergenceCLM.uniformity_toTopologicalSpace_eq`).

**Definition (Uniform convergence on a family).** Let $\mathfrak{S}$ be a set of subsets of $E$. (a) The space $\mathcal{L}_{\mathfrak{S}}(E, F)$ is the set of continuous semilinear maps $E \to F$, as a new type. (b) Its topology is the topology induced by the inclusion into the space of all functions $E \to F$ with the topology of uniform convergence on the sets of $\mathfrak{S}$. One construction then gives the topologies of bounded, compact and pointwise convergence, and each result proved for it holds for the three.

- `UniformConvergenceCLM`: the type `E →SLᵤ[σ, 𝔖] F`, a copy of `E →SL[σ] F` for the family `𝔖 : Set (Set E)`.
- `UniformConvergenceCLM.instTopologicalSpace`: the topology on `UniformConvergenceCLM σ F 𝔖`, induced from `UniformOnFun`, for `IsTopologicalAddGroup F`.

Convergence is uniform convergence on each set of $\mathfrak{S}$:

$$f_i \to f \iff \forall S \in \mathfrak{S},\ f_i \to f \text{ uniformly on } S.$$

This is `UniformConvergenceCLM.tendsto_iff_tendstoUniformlyOn`. If $\mathfrak{S}$ is nonempty and directed by inclusion, the neighbourhoods of $0$ have the basis

$$\{\, f \mid f(S) \subseteq V \,\}, \qquad S \in \mathfrak{S},\ V \in \mathcal{N}_F(0),$$

by `UniformConvergenceCLM.hasBasis_nhds_zero`. The form `UniformConvergenceCLM.hasBasis_nhds_zero_of_basis` uses a basis of $\mathcal{N}_F(0)$ in place of all neighbourhoods.

| Lean name | Statement |
|---|---|
| `UniformConvergenceCLM.instIsTopologicalAddGroup` | the space is a topological additive group |
| `UniformConvergenceCLM.instIsUniformAddGroup` | with a uniform group $F$, it is a uniform additive group |
| `UniformConvergenceCLM.continuousSMul` | scalar multiplication is continuous if each $S \in \mathfrak{S}$ is bounded |
| `UniformConvergenceCLM.t2Space` | Hausdorff if $F$ is and $\bigcup \mathfrak{S} = E$ |
| `UniformConvergenceCLM.completeSpace` | complete if $F$ is, $\bigcup \mathfrak{S} = E$ and $E$ is coherent with $\mathfrak{S}$ |
| `UniformConvergenceCLM.topologicalSpace_mono` | a larger family $\mathfrak{S}$ gives a finer topology |
| `UniformConvergenceCLM.isVonNBounded_iff` | a set of maps is bounded if and only if its values on each $S \in \mathfrak{S}$ form a bounded set |
| `UniformConvergenceCLM.continuousEvalConst` | evaluation at a point is continuous if the point lies in some $S$ |

**Proposition.** Let $F$ be a topological additive group. Then $\mathcal{L}_{\mathfrak{S}}(E, F)$ is a topological additive group.

*Proof idea.* The topology is induced by an additive homomorphism into the group of functions $E \to F$ with uniform convergence on $\mathfrak{S}$. That group is a topological additive group: if $f_i - f \to 0$ and $g_i - g \to 0$ uniformly on $S$, then $(f_i - g_i) - (f - g) \to 0$ uniformly on $S$, by the continuity of subtraction of $F$ at $(0, 0)$. For the induced topology, a map into $\mathcal{L}_{\mathfrak{S}}(E, F)$ is continuous if its composite with the homomorphism is continuous. The composite of subtraction with the homomorphism is subtraction of functions, so it is continuous.

- `UniformConvergenceCLM.instIsTopologicalAddGroup`: the instance `IsTopologicalAddGroup (UniformConvergenceCLM σ F 𝔖)` for `IsTopologicalAddGroup F`.

The condition in `UniformConvergenceCLM.continuousSMul` explains the choice of bounded sets. For $c \to 0$ in the field and a fixed map $f$, the map $c f$ tends to $0$ uniformly on $S$ only if $f(S)$ is bounded, and a continuous linear map sends bounded sets to bounded sets. The general statement behind it is in `Mathlib.Topology.Algebra.Module.UniformConvergence`: the lemma `UniformOnFun.continuousSMul_induced_of_image_bounded` gives continuity of scalar multiplication on a space of functions with the topology of uniform convergence on $\mathfrak{S}$, when the images of the sets of $\mathfrak{S}$ are bounded. The forms `UniformFun.continuousSMul_induced_of_range_bounded` and `UniformOnFun.continuousSMul_submodule_of_image_bounded` are for uniform convergence on the whole space and for a submodule.

**Proposition.** Let $H$ be a vector space over a normed field $\mathbb{K}$ with a topology, $E$ a topological vector space, and $\varphi$ a linear map from $H$ to the functions $\alpha \to E$. Suppose that the topology of $H$ is induced by $\varphi$ from the topology of uniform convergence on $\mathfrak{S}$, and that $\varphi(u)(S)$ is bounded for each $u \in H$ and each $S \in \mathfrak{S}$. Then the scalar multiplication $\mathbb{K} \times H \to H$ is continuous.

*Proof idea.* Apply the criterion at zero of Section 2 to the functions. For a fixed $u$ and $c \to 0$, the set $\varphi(u)(S)$ is bounded, so each neighbourhood $V$ of $0$ in $E$ absorbs it: $c\,\varphi(u)(S) \subseteq V$ for $|c|$ small. This is the only place where the boundedness is used. The two other conditions of the criterion follow from the continuity of the scalar multiplication of $E$, with a balanced neighbourhood of $0$.

- `UniformOnFun.continuousSMul_induced_of_image_bounded`: the Mathlib form of this proposition, with `Topology.IsInducing` for the induced topology and `Bornology.IsVonNBounded` for the bounded images.

The completeness condition `Topology.IsCoherentWith 𝔖` says that a set is open in $E$ when its trace on each $S \in \mathfrak{S}$ is open. A metrizable space is coherent with its compact sets and with its bounded sets.

Composition is continuous in each variable. `ContinuousLinearMap.precompUniformConvergenceCLM` composes on the right with a map $E' \to E$ that sends the sets of one family into sets of the other. `ContinuousLinearMap.postcompUniformConvergenceCLM` composes on the left with a map $F \to G$. The equivalence `ContinuousLinearEquiv.uniformConvergenceCLMCongr` changes the spaces by continuous linear equivalences.

#### The default topology: bounded convergence

The type `E →SL[σ] F` itself carries the topology of uniform convergence on von Neumann bounded sets, the instance `ContinuousLinearMap.topologicalSpace`. This is the topology of bounded convergence. For normed spaces it is the operator norm topology; Volume 16 treats that case. The default topology inherits the results of the general construction.

**Definition (Bounded convergence).** The topology of $\mathcal{L}(E, F)$ is the topology of $\mathcal{L}_{\mathfrak{S}}(E, F)$ for the family $\mathfrak{S}$ of the bounded subsets of $E$. It is the default because, for normed spaces, it is the topology of the operator norm.

**Proposition.** Let $F$ be a topological additive group. (a) $\mathcal{L}(E, F)$ is a topological additive group. (b) If $F$ is a topological vector space, the scalar multiplication on $\mathcal{L}(E, F)$ is continuous.

*Proof.* (a) is the proposition on $\mathcal{L}_{\mathfrak{S}}(E, F)$ for the bounded sets. (b) A continuous linear map sends bounded sets to bounded sets, so the condition of `UniformConvergenceCLM.continuousSMul` holds for each bounded $S$. $\square$

- `ContinuousLinearMap.topologicalSpace`: the instance `TopologicalSpace (E →SL[σ] F)`, for `IsTopologicalAddGroup F`.
- `ContinuousLinearMap.isTopologicalAddGroup`: the instance `IsTopologicalAddGroup (E →SL[σ] F)`, part (a).
- `ContinuousLinearMap.continuousSMul`: the instance `ContinuousSMul 𝕜₂ (E →SL[σ] F)`, part (b), for a surjective isometric `σ`.

| Lean name | Statement |
|---|---|
| `ContinuousLinearMap.isTopologicalAddGroup` | a topological additive group |
| `ContinuousLinearMap.continuousSMul` | scalar multiplication is continuous |
| `ContinuousLinearMap.instT2Space` | Hausdorff if $F$ is |
| `ContinuousLinearMap.completeSpace` | complete if $F$ is and $E$ is coherent with its bounded sets |
| `ContinuousLinearMap.hasBasis_nhds_zero` | the basis $\{f \mid f(S) \subseteq V\}$ with $S$ bounded |
| `ContinuousLinearMap.isVonNBounded_iff` | a set of maps is bounded if and only if it is uniformly bounded on bounded sets |
| `ContinuousLinearMap.instContinuousEvalConst` | evaluation at a fixed point is continuous |

The maps between spaces of maps are these. `ContinuousLinearMap.precomp g` is $f \mapsto f \circ g$, and `ContinuousLinearMap.postcomp g` is $f \mapsto g \circ f$; both are continuous linear. `ContinuousLinearEquiv.arrowCongr e₁ e₂` is the equivalence $(E \to H) \simeq (F \to G)$ given by equivalences $E \simeq F$ and $H \simeq G$. For one space, `ContinuousLinearEquiv.conjContinuousAlgEquiv e` is the algebra equivalence $T \mapsto e \circ T \circ e^{-1}$ on endomorphisms. Other maps of this kind are `ContinuousLinearMap.prodL`, `ContinuousLinearMap.coprodEquivL`, `ContinuousLinearMap.smulRightL` and `ContinuousLinearMap.restrictScalarsL`. The embedding `ContinuousLinearMap.isUniformEmbedding_toUniformOnFun` relates the default topology to the space of functions.

The module also gives the map `ContinuousLinearMap.toLinearMap₁₂`, which turns a continuous bilinear map `E →L[𝕜] F →L[𝕜] G` into a bilinear map, with the injectivity lemma `ContinuousLinearMap.toLinearMap₁₂_injective`. The lemmas `ContinuousLinearMap.map_add₂` and `ContinuousLinearMap.map_smul₂` state linearity in the first variable.

#### Compact convergence

The type `CompactConvergenceCLM σ E F`, with the notation `E →SL_c[σ] F` and `E →L_c[𝕜] F`, takes $\mathfrak{S}$ to be the compact sets of $E$. The library gives the basis of neighbourhoods `CompactConvergenceCLM.hasBasis_nhds_zero`, the instances `CompactConvergenceCLM.instT2Space` and `CompactConvergenceCLM.continuousSMul`, the composition maps `ContinuousLinearMap.precompCompactConvergenceCLM` and `ContinuousLinearMap.postcompCompactConvergenceCLM`, and the equivalence `CompactConvergenceCLM.piEquivL` for maps into a product. A compact set is bounded, so this topology is coarser than the default one.

#### Pointwise convergence

The type `PointwiseConvergenceCLM σ E F`, with the notation `E →SLₚₜ[σ] F` and `E →Lₚₜ[𝕜] F`, takes $\mathfrak{S}$ to be the finite sets, so convergence is convergence at each point. This is `PointwiseConvergenceCLM.tendsto_iff_forall_tendsto`, and the topology is the strong operator topology. A map into the space is continuous if and only if each evaluation is continuous (`PointwiseConvergenceCLM.continuous_of_continuous_eval`). Evaluation at $x$ is the continuous linear map `PointwiseConvergenceCLM.evalCLM x`, and `PointwiseConvergenceCLM.isEmbedding_coeFn` embeds the space in the product $F^E$.

For $F$ the scalar field, the pointwise topology on the dual is the weak star topology. The equivalence `PointwiseConvergenceCLM.equivWeakDual` identifies `E →Lₚₜ[𝕜] 𝕜` with `WeakDual 𝕜 E`. The next section treats the weak dual in detail.

**Definition (Pointwise convergence).** (a) The space $\mathcal{L}_{pt}(E, F)$ is $\mathcal{L}_{\mathfrak{S}}(E, F)$ for the family $\mathfrak{S}$ of the finite subsets of $E$. (b) The identity is a continuous linear map $\mathcal{L}(E, F) \to \mathcal{L}_{pt}(E, F)$, since each finite set is bounded. (c) For $x \in E$, evaluation $f \mapsto f(x)$ is a continuous linear map $\mathcal{L}_{pt}(E, F) \to F$. (d) For $F = \mathbb{K}$, the identity of the set $E'$ is a continuous linear equivalence from $\mathcal{L}_{pt}(E, \mathbb{K})$ to the weak dual. Pointwise convergence is the coarsest of the three topologies, and the one in which a limit is easy to check.

**Proposition.** (a) A net $f_i$ tends to $f$ in $\mathcal{L}_{pt}(E, F)$ if and only if $f_i(x) \to f(x)$ for each $x \in E$. (b) A map $g : X \to \mathcal{L}_{pt}(E, F)$ is continuous if each map $t \mapsto g(t)(x)$ is continuous.

*Proof.* (a) By `UniformConvergenceCLM.tendsto_iff_tendstoUniformlyOn`, $f_i \to f$ if and only if $f_i \to f$ uniformly on each finite set. Uniform convergence on $\{x_1, \dots, x_n\}$ is convergence at each $x_k$, because a finite intersection of neighbourhoods is a neighbourhood. (b) Let $t \in X$. By (a), $g(s) \to g(t)$ as $s \to t$ if and only if $g(s)(x) \to g(t)(x)$ for each $x$, and this holds by hypothesis. $\square$

The proposition also proves (d): both topologies on $E'$ are induced by the map $f \mapsto (f(x))_{x \in E}$ into $\mathbb{K}^E$.

- `PointwiseConvergenceCLM`: the type `E →SLₚₜ[σ] F` of part (a) of the definition.
- `ContinuousLinearMap.toPointwiseConvergenceCLM`: the continuous linear map `(E →SL[σ] F) →L[𝕜₂] E →SLₚₜ[σ] F` of part (b).
- `PointwiseConvergenceCLM.evalCLM`: the continuous linear map `(E →SLₚₜ[σ] F) →L[𝕜₂] F` of part (c).
- `PointwiseConvergenceCLM.equivWeakDual`: the equivalence `(E →Lₚₜ[𝕜] 𝕜) ≃L[𝕜] WeakDual 𝕜 E` of part (d).
- `PointwiseConvergenceCLM.tendsto_iff_forall_tendsto`: part (a) of the proposition, for a filter `p`.
- `PointwiseConvergenceCLM.continuous_of_continuous_eval`: part (b) of the proposition.

The three topologies are ordered: pointwise convergence is coarser than compact convergence, which is coarser than bounded convergence. All three follow from `UniformConvergenceCLM.topologicalSpace_mono`, because each finite set is compact and each compact set is bounded.

#### Common errors

1. A lemma about `E →SL[σ] F` does not apply to `E →SLₚₜ[σ] F`, although the elements are the same maps. Move between the types with `ContinuousLinearMap.toPointwiseConvergenceCLM` or `ContinuousLinearMap.toUniformConvergenceCLM`.
2. `UniformConvergenceCLM.hasBasis_nhds_zero` needs $\mathfrak{S}$ nonempty and directed. The family of all bounded sets is directed, but a family given by hand often is not; add finite unions first.
3. The default topology on `E →SL[σ] F` needs `IsTopologicalAddGroup F` as an instance. Without it, Lean finds no `TopologicalSpace` instance on the type of maps.

### Exercises

1. (A) Use `PointwiseConvergenceCLM.tendsto_iff_forall_tendsto` to prove that the maps $f_n(x) = x / n$ on $\mathbb{R}$ tend to $0$ pointwise.
2. (A) Show that $\{f \mid f(S) \subseteq V\}$ is a neighbourhood of $0$ for a bounded set $S$ and a neighbourhood $V$ of $0$ in $F$.
3. (B) On the space of sequences with finitely many nonzero terms and the supremum norm, give a sequence of continuous linear functionals that tends to $0$ pointwise but not uniformly on bounded sets.
4. (B) Explain why `UniformConvergenceCLM.continuousSMul` fails when $\mathfrak{S}$ contains an unbounded set, with $E = F = \mathbb{R}$ and $\mathfrak{S} = \{\mathbb{R}\}$.
5. (C) Prove that a set of continuous linear maps that is bounded for pointwise convergence and equicontinuous is bounded for compact convergence.

### Reference

<?reference?>
