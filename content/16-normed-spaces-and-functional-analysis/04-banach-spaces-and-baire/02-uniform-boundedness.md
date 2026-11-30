---
title: The uniform boundedness principle
kind: theory
modules:
  - Mathlib.Analysis.Normed.Operator.BanachSteinhaus
  - Mathlib.Analysis.LocallyConvex.Barrelled
  - Mathlib.Analysis.Normed.Operator.Completeness
  - Mathlib.Analysis.Normed.Module.Bases
explains:
  E3: [banach_steinhaus, banach_steinhaus_iSup_nnNorm, continuousLinearMapOfTendsto]
  E2: [BarrelledSpace, BaireSpace.instBarrelledSpace, WithSeminorms.banach_steinhaus, PolynormableSpace.banach_steinhaus, NormedSpace.equicontinuous_tfae, ContinuousLinearMap.ofTendstoOfBoundedRange, ContinuousLinearMap.tendsto_of_tendsto_pointwise_of_cauchySeq, GeneralSchauderBasis.proj_comp, GeneralSchauderBasis.range_proj_eq_span, GeneralSchauderBasis.tendsto_proj, UnconditionalSchauderBasis.exists_norm_proj_le, UnconditionalSchauderBasis.enormProjBound, UnconditionalSchauderBasis.nnNormProjBound, SchauderBasis.RankOneDecomposition.basis]
  E1: auto
lower:
  BarrelledSpace: "a class of Prop type that serves the general proof; the section uses it only through the E3 theorem banach_steinhaus and through continuousLinearMapOfTendsto"
  BaireSpace.instBarrelledSpace: "an instance whose proof is the Baire step of the E3 theorem banach_steinhaus; part 1 of the theorem on barrelled spaces states it"
  WithSeminorms.banach_steinhaus: "the form of the E3 theorem banach_steinhaus for a barrelled domain and a target with a family of seminorms, with the same proof"
  PolynormableSpace.banach_steinhaus: "a direct corollary of WithSeminorms.banach_steinhaus with von Neumann bounded orbits; part 3 of the theorem on barrelled spaces"
  GeneralSchauderBasis.proj_comp: "a one-line computation from the biorthogonality GeneralSchauderBasis.ortho, part 1 of the proposition on projections"
  GeneralSchauderBasis.range_proj_eq_span: "a direct consequence of the formula of GeneralSchauderBasis.proj, part 2 of the proposition on projections"
  GeneralSchauderBasis.tendsto_proj: "a restatement of the field GeneralSchauderBasis.expansion in terms of the projections"
  UnconditionalSchauderBasis.exists_norm_proj_le: "an application of the E3 theorem banach_steinhaus, the unconditional form of SchauderBasis.exists_norm_proj_le"
  UnconditionalSchauderBasis.enormProjBound: "a definition by a supremum in ℝ≥0∞ of the norms of GeneralSchauderBasis.proj, finite by UnconditionalSchauderBasis.exists_norm_proj_le"
  UnconditionalSchauderBasis.nnNormProjBound: "the same supremum as UnconditionalSchauderBasis.enormProjBound in ℝ≥0"
  SchauderBasis.RankOneDecomposition.basis: "a construction that inverts SchauderBasis.proj, with the short proof of the proposition on a basis from projections"
families: []
requires: [V13, V16.C01, V16.C02]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The uniform boundedness principle

### Overview

Let $(T_i)_{i \in I}$ be a family of bounded operators from a normed space $E$ to a normed space $F$. If the norms $\|T_i\|$ are bounded by $C$, then for each $x$ the vectors $T_ix$ are bounded by $C\|x\|$. The uniform boundedness principle, also called the theorem of Banach-Steinhaus, gives the converse when $E$ is complete: a family that is bounded at each point is bounded in norm. The proof uses the Baire category theorem of Volume 13, which says that a complete metric space is not a countable union of closed sets with empty interior. The principle has two typical uses. It proves that a pointwise limit of bounded operators on a Banach space is bounded. And it proves existence results by contradiction: if a family is not bounded in norm, some single vector makes it unbounded, as for the divergence of Fourier series.

### Definitions

**Definition (Pointwise and uniform bounds).** A family $(T_i)_{i \in I}$ in $L(E, F)$ is *pointwise bounded* if for each $x \in E$ there is $C_x$ with $\|T_ix\| \le C_x$ for all $i$. It is *uniformly bounded* if there is $C$ with $\|T_i\| \le C$ for all $i$.

A uniformly bounded family is pointwise bounded, with $C_x = C\|x\|$. A uniformly bounded family is also *equicontinuous*: for each $\varepsilon > 0$ there is $\delta > 0$ with $\|T_ix - T_iy\| < \varepsilon$ for all $i$ when $\|x - y\| < \delta$.

::: mathlib
`BaireSpace` · `Mathlib.Topology.Defs.Basic`

A topological space is a `BaireSpace` if each countable intersection of dense open sets is dense. Volume 13, Chapter 3, Section 2 proves that a complete metric space is a Baire space. The form used in this section is `nonempty_interior_of_iUnion_of_closed` in `Mathlib.Topology.Baire.Lemmas`: in a nonempty Baire space, if a countable union of closed sets is the whole space, then one of the sets has nonempty interior.

<?decl BaireSpace?>
:::

**Definition (Barrelled space).** Let $E$ be a topological vector space over a nontrivially normed field. A seminorm $p$ on $E$ is *lower semicontinuous* if each set $\{x : p(x) \le t\}$ is closed. The space $E$ is *barrelled* if each lower semicontinuous seminorm on $E$ is continuous.

The usual definition over $\mathbb{R}$ or $\mathbb{C}$ asks that each closed, absorbing, convex and balanced set is a neighbourhood of $0$. Such a set is the closed unit ball of a lower semicontinuous seminorm, and the two definitions agree over $\mathbb{R}$ and $\mathbb{C}$. The definition with seminorms works over each nontrivially normed field.

::: mathlib
`BarrelledSpace` · `Mathlib.Analysis.LocallyConvex.Barrelled`

`BarrelledSpace 𝕜 E` is a class of type `Prop` with the field `continuous_of_lowerSemicontinuous : ∀ p : Seminorm 𝕜 E, LowerSemicontinuous p → Continuous p`. The lemma `Seminorm.continuous_of_lowerSemicontinuous` applies it. The seminorms of Mathlib are the subject of Chapter 8.

<?decl BarrelledSpace?>
:::

**Definition (Schauder basis).** Let $E$ be a normed space over $\mathbb{R}$ or $\mathbb{C}$. A *Schauder basis* of $E$ is a sequence $(e_n)_{n \ge 0}$ in $E$ with a sequence $(e_n^*)$ in $E^*$ such that $e_m^*(e_n)$ is $1$ for $m = n$ and $0$ otherwise, and $x = \sum_{n=0}^\infty e_n^*(x)\,e_n$ for each $x$, with the partial sums in the order of $\mathbb{N}$. A family $(e_i, e_i^*)_{i \in \beta}$ is an *unconditional basis* if the same holds with the sums over the finite sets $A \subseteq \beta$, directed by inclusion. For a finite set $A$ the *projection* is $P_Ax = \sum_{i \in A}e_i^*(x)\,e_i$, and for a Schauder basis $P_n = P_{\{0, \dots, n-1\}}$. The *basis constant* is $\sup_n\|P_n\|$, or $\sup_A\|P_A\|$ for an unconditional basis.

Section 5 of this chapter describes the structures `GeneralSchauderBasis`, `SchauderBasis` and `UnconditionalSchauderBasis` of `Mathlib.Analysis.Normed.Module.Bases`. The definitions here serve the second application of the principle below.

### Theorems and proofs

**Theorem (Uniform boundedness principle).** Let $E$ be a Banach space, $F$ a normed space, and $(T_i)_{i \in I}$ a pointwise bounded family in $L(E, F)$. Then the family is uniformly bounded.

*Proof.* For $n \in \mathbb{N}$ put
$$A_n = \{x \in E : \|T_ix\| \le n \text{ for all } i \in I\} = \bigcap_{i \in I}\{x : \|T_ix\| \le n\}.$$
Each set $\{x : \|T_ix\| \le n\}$ is closed, as the preimage of $[0, n]$ under the continuous map $x \mapsto \|T_ix\|$, so $A_n$ is closed. Since the family is pointwise bounded, each $x$ lies in $A_n$ for $n \ge C_x$, so $\bigcup_n A_n = E$. The space $E$ is complete, so by the Baire category theorem some $A_N$ has an interior point $x_0$: there is $r > 0$ with $\bar B(x_0, r) \subseteq A_N$.

Let $\|y\| \le r$. Then $x_0 + y$ and $x_0$ lie in $A_N$, so for each $i$,
$$\|T_iy\| = \|T_i(x_0 + y) - T_ix_0\| \le \|T_i(x_0 + y)\| + \|T_ix_0\| \le 2N.$$
For $x \ne 0$ in $E$, the vector $y = rx/\|x\|$ has $\|y\| = r$, so $\|T_ix\| = \frac{\|x\|}{r}\|T_iy\| \le \frac{2N}{r}\|x\|$. So $\|T_i\| \le 2N/r$ for all $i$. $\square$

The proof needs $E$ complete and nothing about $F$. The family can be uncountable: the countability enters only through the sets $A_n$.

::: mathlib
`banach_steinhaus` · `Mathlib.Analysis.Normed.Operator.BanachSteinhaus`

`banach_steinhaus [CompleteSpace E] {g : ι → E →SL[σ₁₂] F} (h : ∀ x, ∃ C, ∀ i, ‖g i x‖ ≤ C) : ∃ C', ∀ i, ‖g i‖ ≤ C'`. The domain `E` is seminormed and complete, and `F` is any seminormed space. The variant `banach_steinhaus_iSup_nnNorm` states the same with suprema in `ℝ≥0∞`: `(∀ x, ⨆ i, ↑‖g i x‖₊ < ∞) → ⨆ i, ↑‖g i‖₊ < ∞`. Its older name `banach_steinhaus_iSup_nnnorm` is deprecated in this edition.

<?decl banach_steinhaus?>
:::

::: mathlib
`banach_steinhaus_iSup_nnNorm` · `Mathlib.Analysis.Normed.Operator.BanachSteinhaus`

The form with suprema is convenient when the bound comes from a limit, since a supremum in `ℝ≥0∞` always exists and the statement needs no witness `C`.

<?decl banach_steinhaus_iSup_nnNorm?>
:::

**Remark (The proof in Mathlib).** Mathlib does not repeat the proof above for normed spaces. It proves the principle for the *barrelled* spaces of the definition above, in the next theorem. The instance `BaireSpace.instBarrelledSpace` makes each Baire topological vector space barrelled; the Baire argument of the proof sits in this instance. The general theorem `WithSeminorms.banach_steinhaus` gives equicontinuity of a pointwise bounded family, and `NormedSpace.equicontinuous_tfae` translates equicontinuity of a family of operators into a bound on their norms.

**Theorem (Barrelled spaces).** Let $E$ and $F$ be topological vector spaces over a nontrivially normed field, with continuous addition and continuous scalar multiplication.

1. If $E$ is a Baire space, then $E$ is barrelled.
2. Let $E$ be barrelled, and let the topology of $F$ come from a family of seminorms $(q_k)_{k \in K}$. Let $(T_i)_{i \in I}$ be a family of continuous linear maps $E \to F$ such that for each $k$ and $x$ the set $\{q_k(T_ix) : i \in I\}$ is bounded above. Then the family is uniformly equicontinuous.
3. Let $E$ be barrelled and $F$ locally convex. If each orbit $\{T_ix : i \in I\}$ is bounded in the sense of von Neumann, then the family is uniformly equicontinuous.

*Proof.* (1) Let $p$ be a lower semicontinuous seminorm. The sets $\{p \le n\}$ are closed and cover $E$, so by the Baire property one of them has an interior point $x_0$. As in the proof of the principle, $p(y) \le 2n$ for $y$ in a neighbourhood $U$ of $0$, so $p$ is bounded near $0$ and continuous. (2) For each $k$ the function $p_k(x) = \sup_i q_k(T_ix)$ is finite by hypothesis. It is a seminorm, and it is lower semicontinuous as a supremum of continuous functions. So $p_k$ is continuous, and $q_k(T_ix - T_iy) \le p_k(x - y)$ for all $i$ gives uniform equicontinuity. (3) A locally convex space has a topology given by its continuous seminorms, and a von Neumann bounded set is bounded for each of them, so (2) applies. $\square$

::: mathlib
`WithSeminorms.banach_steinhaus` · `Mathlib.Analysis.LocallyConvex.Barrelled`

The hypothesis `hq : WithSeminorms q` says that the family `q` gives the topology of `F`, and `H : ∀ k x, BddAbove (range fun i ↦ q k (𝓕 i x))` is the pointwise bound. The result is `UniformEquicontinuous ((↑) ∘ 𝓕)`. The domain carries `[BarrelledSpace 𝕜₁ E]`. Part 1 is the instance `BaireSpace.instBarrelledSpace`, and part 3 is `PolynormableSpace.banach_steinhaus`, with the hypothesis `H : ∀ x, IsVonNBounded 𝕜₂ (range fun i ↦ 𝓕 i x)` and the class `PolynormableSpace` on `F`.

<?decl WithSeminorms.banach_steinhaus?>
:::

**Corollary (Pointwise limits).** Let $E$ be a Banach space, $F$ a normed space, and $(T_n)$ a sequence in $L(E, F)$ such that $Tx = \lim_n T_nx$ exists for each $x$. Then $T$ is linear and bounded, and
$$\|T\| \le \liminf_{n \to \infty}\|T_n\| < \infty.$$

*Proof.* Linearity follows from the limit of $T_n(ax + by) = aT_nx + bT_ny$. A convergent sequence is bounded, so $(T_n)$ is pointwise bounded, and the principle gives $C$ with $\|T_n\| \le C$ for all $n$. So $L = \liminf\|T_n\|$ is finite. For each $x$, $\|T_nx\| \le \|T_n\|\,\|x\|$, and taking the $\liminf$ of both sides, with the convergence $\|T_nx\| \to \|Tx\|$, gives $\|Tx\| \le L\|x\|$. $\square$

::: mathlib
`continuousLinearMapOfTendsto` · `Mathlib.Analysis.LocallyConvex.Barrelled`

`continuousLinearMapOfTendsto g h : E →SL[σ₁₂] F` from `h : Tendsto (fun n x ↦ g n x) l (𝓝 f)`, the pointwise limit along a countably generated filter `l`, for a barrelled domain `E`. By the instance of the remark it applies to each Banach space. The function of the result is `f`. In `Mathlib.Analysis.Normed.Operator.Completeness` the construction `ContinuousLinearMap.ofTendstoOfBoundedRange` does the same for a family whose norms are bounded by hypothesis, without completeness, and `ContinuousLinearMap.tendsto_of_tendsto_pointwise_of_cauchySeq` gives convergence in norm for a Cauchy sequence.

<?decl continuousLinearMapOfTendsto?>
:::

The corollary does not say that $T_n \to T$ in norm. The coordinate functionals $T_n(x) = x_n$ on $\ell^2$ converge to $0$ at each point, while $\|T_n\| = 1$ for all $n$.

**Proposition (Projections of a basis).** Let $(e_i, e_i^*)$ be a Schauder basis or an unconditional basis of $E$, and let $A$ and $B$ be finite sets of indices.

1. $P_AP_B = P_{A \cap B}$.
2. The range of $P_A$ is the span of the vectors $e_i$ with $i \in A$.
3. $P_Ax \to x$ for each $x$, along the finite sets for an unconditional basis, and $P_nx \to x$ for a Schauder basis.

*Proof.* (1) The vector $P_Ae_j = \sum_{i \in A}e_i^*(e_j)\,e_i$ is $e_j$ for $j \in A$ and $0$ otherwise. By linearity $P_AP_Bx = \sum_{j \in B}e_j^*(x)\,P_Ae_j = P_{A \cap B}x$. (2) The formula puts the range in the span, and $P_Ae_i = e_i$ for $i \in A$ gives the other inclusion. (3) $P_Ax$ is the partial sum over $A$ of the expansion of $x$. $\square$

::: mathlib
`GeneralSchauderBasis.tendsto_proj` · `Mathlib.Analysis.Normed.Module.Bases`

`b.tendsto_proj x : Tendsto (fun A ↦ b.proj A x) L.filter (𝓝 x)`, where `L` is the summation filter of the basis: `SummationFilter.conditional ℕ` for a `SchauderBasis` and `SummationFilter.unconditional β` for an `UnconditionalSchauderBasis`. Part 1 is `GeneralSchauderBasis.proj_comp` and part 2 is `GeneralSchauderBasis.range_proj_eq_span`.

<?decl GeneralSchauderBasis.tendsto_proj?>
:::

**Theorem (The basis constant is finite).** Let $E$ be a Banach space. The basis constant of a Schauder basis or of an unconditional basis of $E$ is finite.

*Proof.* By the uniform boundedness principle it is sufficient that the set $\{P_Ax\}$ is bounded for each $x$. For a Schauder basis, $(P_nx)$ converges by part 3 of the proposition, and a convergent sequence is bounded. For an unconditional basis, fix $x$. The expansion of $x$ is unconditionally summable, so by the Cauchy criterion there is a finite set $A_0$ with $\|P_Bx\| \le 1$ for each finite $B$ disjoint from $A_0$. Let $M$ be the maximum of $\|P_Bx\|$ over the subsets $B$ of $A_0$. For each finite $A$, part 1 gives $P_Ax = P_{A \cap A_0}x + P_{A \setminus A_0}x$, so $\|P_Ax\| \le M + 1$. $\square$

::: mathlib
`UnconditionalSchauderBasis.exists_norm_proj_le` · `Mathlib.Analysis.Normed.Module.Bases`

`b.exists_norm_proj_le : ∃ C : ℝ, ∀ A : Finset β, ‖b.proj A‖ ≤ C` with `[CompleteSpace X]`, and `SchauderBasis.exists_norm_proj_le` is the form for $P_n$. The basis constant is `UnconditionalSchauderBasis.enormProjBound`, a supremum in `ℝ≥0∞` that always exists, and `UnconditionalSchauderBasis.nnNormProjBound`, a supremum in `ℝ≥0` that has its meaning only when `UnconditionalSchauderBasis.bddAbove_range_nnNorm_proj` applies.

<?decl UnconditionalSchauderBasis.exists_norm_proj_le?>
:::

**Proposition (A basis from projections).** Let $(P_n)$ be bounded operators on a normed space $E$ with $P_0 = 0$, $\dim P_n(E) = n$, $P_nP_m = P_{\min(n, m)}$ and $P_nx \to x$ for each $x$. Let $e_n \ne 0$ be in the range of $D_n = P_{n+1} - P_n$. Then there are $e_n^* \in E^*$ such that $(e_n, e_n^*)$ is a Schauder basis with the projections $P_n$.

*Proof.* The rule for products gives $D_kD_j = D_j$ for $k = j$ and $D_kD_j = 0$ for $k \ne j$. So $D_n$ is a projection, $P_nD_n = 0$ and $P_{n+1}D_n = D_n$. The range of $P_{n+1}$ is then the direct sum of the ranges of $P_n$ and $D_n$, so the range of $D_n$ has dimension $1$ and is the span of $e_n$. So $D_nx = e_n^*(x)\,e_n$ for a linear $e_n^*$, with $|e_n^*(x)| \le \|D_n\|\,\|x\|/\|e_n\|$. Then $e_k^*(e_j)\,e_k = D_kD_je_j$, which is $e_j$ for $k = j$ and $0$ otherwise, and $\sum_{k < n}e_k^*(x)\,e_k = P_nx - P_0x = P_nx \to x$. $\square$

::: mathlib
`SchauderBasis.RankOneDecomposition.basis` · `Mathlib.Analysis.Normed.Module.Bases`

A `SchauderBasis.RankOneDecomposition 𝕜 X` has the fields `P`, `e`, `proj_zero`, `finrank_range`, `proj_comp`, `proj_tendsto`, `e_mem_range` and `e_ne_zero`, the hypotheses of the proposition. The lemmas `SchauderBasis.RankOneDecomposition.basis_proj` and `SchauderBasis.RankOneDecomposition.basis_coe` give the projections and the vectors of `D.basis`.

<?decl SchauderBasis.RankOneDecomposition.basis?>
:::

### Examples

**Example (Summing against $c_0$).** Let $(a_n)$ be a sequence of scalars such that $\sum_n a_nx_n$ converges for each $x \in c_0$. Then $(a_n) \in \ell^1$. For the proof put $f_N(x) = \sum_{n \le N}a_nx_n$, a bounded functional on the Banach space $c_0$. Its norm is $\|f_N\| = \sum_{n \le N}|a_n|$: the upper bound is the triangle inequality, and the vector $x$ with $x_n = \overline{\operatorname{sign}(a_n)}$ for $n \le N$ and $x_n = 0$ for $n > N$ has $\|x\|_\infty \le 1$ and $f_N(x) = \sum_{n \le N}|a_n|$. The sequence $f_N(x)$ converges for each $x$, so it is bounded, and the principle gives $\sup_N\sum_{n \le N}|a_n| < \infty$.

**Counterexample (Without completeness).** On $c_{00}$ with $\|\cdot\|_\infty$ let $T_n(x) = n\,x_n$. For each $x \in c_{00}$ only finitely many $x_n$ are nonzero, so $\sup_n|T_nx| < \infty$, and the family is pointwise bounded. But $\|T_n\| = n$, by the vector $e_n$. So the principle fails for the incomplete space $c_{00}$. In the same way the functionals $s_N(x) = \sum_{n \le N}x_n$ converge at each point of $c_{00}$ to the functional $s(x) = \sum_n x_n$, which is not bounded (Chapter 2, Section 1). So the corollary on pointwise limits fails too.

**Example (Fourier series of continuous functions).** Let $C(\mathbb{T})$ be the continuous $2\pi$-periodic functions with $\|\cdot\|_\infty$, a Banach space, and $S_N(f) = \sum_{|k| \le N}\hat f(k)$ the value at $0$ of the partial sum of the Fourier series of $f$. Then $S_N(f) = \frac1{2\pi}\int_{-\pi}^{\pi}f(t)D_N(t)\,dt$ with the Dirichlet kernel $D_N$, and $\|S_N\| = \frac1{2\pi}\int|D_N|$, which tends to $\infty$ like a constant times $\log N$. By the principle, the family $(S_N)$ is not pointwise bounded: some continuous function has a Fourier series that diverges at $0$. The argument gives no formula for the function. The facts about $D_N$ are classical analysis, and the index of this edition has no declaration for the divergence of Fourier series.

**Example (A family on $\ell^1$).** On $\ell^1$ let $T_n(x) = (x_1, 2x_2, \dots, nx_n, 0, 0, \dots)/n$. Then $\|T_nx\|_1 \le \|x\|_1$, so the family is uniformly bounded with $C = 1$, and $T_nx \to 0$ for each $x$ by dominated convergence: the $k$-th coordinate of $T_nx$ is $\frac kn x_k$ for $k \le n$, and $\sum_{k \le n}\frac kn|x_k|$ tends to $0$ by splitting the sum at a fixed $K$. Here the principle is not needed, since the bound is direct. Its value is in the cases where no direct bound is known.

### The library around it

The file `Mathlib.Analysis.Normed.Operator.BanachSteinhaus` has only the two forms of the theorem. The general theory is in `Mathlib.Analysis.LocallyConvex.Barrelled`: `BarrelledSpace`, the principle for families of seminorms, and the continuity of pointwise limits. The Baire category theorem is in `Mathlib.Topology.Baire.Lemmas` and `Mathlib.Topology.Baire.CompleteMetrizable` (Volume 13). The open mapping theorem of the next section uses the Baire theorem in the same way.

- `GeneralSchauderBasis.proj_comp`: the rule $P_AP_B = P_{A \cap B}$ of the proposition on projections.
- `GeneralSchauderBasis.range_proj_eq_span`: the range of $P_A$ is the span of the $e_i$ with $i \in A$.
- `UnconditionalSchauderBasis.enormProjBound`: the basis constant $\sup_A\|P_A\|$ in `ℝ≥0∞`.
- `UnconditionalSchauderBasis.nnNormProjBound`: the basis constant in `ℝ≥0`, finite for a Banach space.

Common errors of a learner:

- Applying the principle to a space that is not complete, for example $c_{00}$ or the polynomials.
- Concluding norm convergence from pointwise convergence.
- Forgetting that the principle bounds the norms, not the vectors $T_ix$ uniformly in $x$.

### Exercises

1. (A) Show that the coordinate functionals $x \mapsto x_n$ on $\ell^p$, $1 \le p < \infty$, converge pointwise to $0$ and not in norm.
2. (A) Let $(T_n)$ be a sequence in $L(E, F)$ with $E$ Banach and $\sup_n\|T_nx\| < \infty$ for each $x$. Show that $\sup_n\|T_nx_n\| < \infty$ for each convergent sequence $x_n \to x$.
3. (A) Show that the set $A_n$ in the proof is closed and convex, and that $A_n = -A_n$.
4. (B) Let $(a_n)$ be a sequence with $\sum_na_nx_n$ convergent for each $x \in \ell^1$. Show that $(a_n) \in \ell^\infty$.
5. (B) Let $(a_n)$ be a sequence with $\sum_na_nx_n$ convergent for each $x \in \ell^2$. Show that $(a_n) \in \ell^2$.
6. (B) Let $B : E \times F \to G$ be bilinear with $E$, $F$ Banach, and continuous in each variable when the other one is fixed. Show that $\|B(x, y)\| \le C\|x\|\,\|y\|$ for a constant $C$, so $B$ is continuous.
7. (C) Show that the set of $x \in E$ with $\sup_i\|T_ix\| = \infty$ is either empty or a dense $G_\delta$ subset of $E$, when $E$ is a Banach space.
8. (A) Compute the projections $P_A$ of the unit vectors of $\ell^2$, and show that they form an unconditional basis with basis constant $1$.
9. (C) Show that a subset $S$ of a Banach space $E$ is bounded if $f(S)$ is bounded for each $f \in E^*$. Hint: the isometry $E \to E^{**}$ of Chapter 5 and the principle on the Banach space $E^*$.

### Notes and history

The principle is due to Banach and Steinhaus, in a paper in Fundamenta Mathematicae of 1927. A continuous function with a divergent Fourier series was first constructed by du Bois-Reymond in 1873. The file `Mathlib.Analysis.Normed.Operator.BanachSteinhaus` has the author Jireh Loreaux, and the file `Mathlib.Analysis.LocallyConvex.Barrelled` has the author Anatole Dedecker.

### Reference

<?reference?>
