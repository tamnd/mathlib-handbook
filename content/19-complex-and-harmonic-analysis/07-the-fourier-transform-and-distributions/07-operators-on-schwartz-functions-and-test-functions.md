---
title: Operators on Schwartz functions and test functions
kind: theory
modules:
  - Mathlib.Analysis.Distribution.SchwartzSpace.Basic
  - Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
  - Mathlib.Analysis.Distribution.FourierMultiplier
  - Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
  - Mathlib.Analysis.Distribution.Distribution
explains:
  E3: []
  E2: [SchwartzMap.one_add_le_sup_seminorm_apply, SchwartzMap.instIsUniformAddGroup, SchwartzMap.instLocallyConvexSpace, SchwartzMap.compCLM, SchwartzMap.integralCLM, SchwartzMap.instLineDeriv, SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv, SchwartzMap.instLaplacian, SchwartzMap.laplacian_eq_sum, SchwartzMap.integral_bilinear_lineDerivOp_right_eq_neg_left, SchwartzMap.integral_bilinear_laplacian_right_eq_left, SchwartzMap.fourierMultiplierCLM, SchwartzMap.lineDeriv_eq_fourierMultiplierCLM, SchwartzMap.laplacian_eq_fourierMultiplierCLM, TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM, ContDiffMapSupportedIn.topologicalSpace, ContDiffMapSupportedIn.uniformSpace, ContDiffMapSupportedIn.isTopologicalAddGroup, ContDiffMapSupportedIn.continuousSMul, ContDiffMapSupportedIn.iteratedFDerivLM, Distribution.mapCLM]
  E1: auto
lower:
  SchwartzMap.one_add_le_sup_seminorm_apply: "a technical bound, the binomial theorem applied to the seminorms of SchwartzMap.seminorm"
  SchwartzMap.instIsUniformAddGroup: "a structure instance that follows from the definition of the topology by a family of seminorms"
  SchwartzMap.instLocallyConvexSpace: "a structure instance that follows from schwartz_withSeminorms"
  SchwartzMap.compCLM: "a construction from the chain rule and the bounds of SchwartzMap.seminorm, used for changes of variable"
  SchwartzMap.integralCLM: "a construction from SchwartzMap.one_add_le_sup_seminorm_apply and one integral bound"
  SchwartzMap.instLineDeriv: "the directional derivative, the composition of SchwartzMap.fderivCLM with the evaluation at m"
  SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv: "a compatibility lemma between iterated directional derivatives and iteratedFDeriv, by induction"
  SchwartzMap.instLaplacian: "the Laplacian on Schwartz space, a sum of second directional derivatives"
  SchwartzMap.laplacian_eq_sum: "the independence of the Laplacian from the orthonormal basis, a fact of linear algebra"
  SchwartzMap.integral_bilinear_lineDerivOp_right_eq_neg_left: "integration by parts for Schwartz functions, the step of the theorem on derivatives of tempered distributions"
  SchwartzMap.integral_bilinear_laplacian_right_eq_left: "SchwartzMap.integral_bilinear_lineDerivOp_right_eq_neg_left applied twice in each direction of a basis"
  SchwartzMap.fourierMultiplierCLM: "a composition of three continuous linear maps of this chapter, the Schwartz form of TemperedDistribution.fourierMultiplierCLM"
  SchwartzMap.lineDeriv_eq_fourierMultiplierCLM: "SchwartzMap.fourier_lineDerivOp_eq written with SchwartzMap.fourierMultiplierCLM"
  SchwartzMap.laplacian_eq_fourierMultiplierCLM: "a sum of the cases of SchwartzMap.lineDeriv_eq_fourierMultiplierCLM over an orthonormal basis"
  TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM: "TemperedDistribution.fourier_lineDerivOp_eq written with TemperedDistribution.fourierMultiplierCLM"
  ContDiffMapSupportedIn.topologicalSpace: "the topology of the auxiliary space ContDiffMapSupportedIn, the first step to TestFunction.topologicalSpace"
  ContDiffMapSupportedIn.uniformSpace: "the uniform structure that goes with ContDiffMapSupportedIn.topologicalSpace"
  ContDiffMapSupportedIn.isTopologicalAddGroup: "a structure instance that follows from the definition of ContDiffMapSupportedIn.topologicalSpace by linear maps"
  ContDiffMapSupportedIn.continuousSMul: "a structure instance that follows from the definition of ContDiffMapSupportedIn.topologicalSpace by linear maps"
  ContDiffMapSupportedIn.iteratedFDerivLM: "a linear wrapper of iteratedFDeriv on ContDiffMapSupportedIn, with the value 0 outside the useful range"
  Distribution.mapCLM: "the composition of a distribution with a continuous linear map of the values"
families: []
requires: [V16.C06, V17.C07, V18.C05, V18.C07, V19.C06]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Operators on Schwartz functions and test functions

### Overview

Sections 2 and 4 use a number of operators on Schwartz functions and on test functions without a full list. This section collects them, with a short proof for each. There are four groups. The first group is the structure of $\mathcal{S}(E, F)$ as a locally convex space, with a convenient bound for its seminorms, the composition with a change of variable and the integral. The second group is the directional derivative $\partial_m$ and the Laplacian $\Delta$ on $\mathcal{S}(E, F)$, with integration by parts. The third group is the Fourier multipliers on $\mathcal{S}(E, F)$, and the formulas that write $\partial_m$ and $\Delta$ as multipliers, on Schwartz functions and on tempered distributions. The fourth group is the space $\mathcal{D}_K$ of Section 4 with its topology, and the map that a linear map of the values induces on distributions.

Here $E$ is a finite-dimensional real inner product space with an additive Haar measure, $F$ is a complex Banach space, and the seminorms $p_{k,n}(f) = \sup_x\|x\|^k\|D^n f(x)\|$ are those of Section 2.

### Definitions

**Definition (Directional derivative and Laplacian).** For $f \in \mathcal{S}(E, F)$ and $m \in E$ let $\partial_m f(x) = Df(x)(m)$. For $m_1, \dots, m_n \in E$ let $\partial^{(m_1, \dots, m_n)} f = \partial_{m_1}\partial_{m_2}\cdots\partial_{m_n} f$. For the standard orthonormal basis $(e_i)$ of $E$ let
$$\Delta f = \sum_i \partial_{e_i}\partial_{e_i} f.$$

By the theorem on differentiation of Section 2, $\partial_m f$ is a Schwartz function and $f \mapsto \partial_m f$ is a continuous linear map. So $\Delta$ is a continuous linear map of $\mathcal{S}(E, F)$ too.

::: mathlib
`SchwartzMap.instLineDeriv` · `Mathlib.Analysis.Distribution.SchwartzSpace.Deriv`

The instance `LineDeriv E 𝓢(E, F) 𝓢(E, F)` gives the notation `∂_{m} f`, defined as `SchwartzMap.evalCLM ℝ E F m ∘L fderivCLM ℝ E F` applied to `f`. The rule is `SchwartzMap.lineDerivOp_apply_eq_fderiv`: `∂_{m} f x = fderiv ℝ f x m`. The iterated form `∂^{m} f` for `m : Fin n → E` is `LineDeriv.iteratedLineDerivOp`. The instance `SchwartzMap.instLaplacian` gives `Δ f`, defined by `LineDeriv.laplacianCLM ℝ E 𝓢(E, F)`, the sum over `stdOrthonormalBasis ℝ E`. The notation class is `Laplacian` of Section 4.

<?decl SchwartzMap.instLineDeriv?>
<?decl SchwartzMap.instLaplacian?>
:::

**Definition (Fourier multiplier on Schwartz space).** Let $g : E \to \mathbb{C}$ have temperate growth. The Fourier multiplier with symbol $g$ is
$$T_g f = \mathcal{F}^{-1}(g \cdot \mathcal{F}f), \qquad f \in \mathcal{S}(E, F).$$

It is the composition of $\mathcal{F}$ (Section 2), the multiplication by $g$ (Section 2, products with functions of temperate growth) and $\mathcal{F}^{-1}$ (Section 3). So $T_g$ is a continuous linear map of $\mathcal{S}(E, F)$. The same formula on tempered distributions is the multiplier of Section 4.

::: mathlib
`SchwartzMap.fourierMultiplierCLM` · `Mathlib.Analysis.Distribution.FourierMultiplier`

`fourierMultiplierCLM F g : 𝓢(E, F) →L[𝕜] 𝓢(E, F)` is `fourierInvCLM 𝕜 𝓢(E, F) ∘L smulLeftCLM F g ∘L fourierCLM 𝕜 𝓢(E, F)`, with `SchwartzMap.fourierMultiplierCLM_apply`. If `g` does not have temperate growth, `SchwartzMap.smulLeftCLM F g` is `0`, so the multiplier is `0`. The product rule $T_{g_1}T_{g_2} = T_{g_1 g_2}$ is `SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply`, and `SchwartzMap.fourierMultiplierCLM_const` says that a constant symbol $c$ gives $c \cdot \mathrm{id}$.

<?decl SchwartzMap.fourierMultiplierCLM?>
:::

**Definition (Functions with support in a fixed compact set).** Let $K \subseteq E$ be compact and $n \in \mathbb{N} \cup \{\infty\}$. The space $\mathcal{D}^n_K(E, F)$ consists of the $C^n$ functions $f : E \to F$ with $f = 0$ outside $K$. For $i \le n$ the map $f \mapsto D^i f$ sends it into the bounded continuous functions with values in the $i$-linear maps, with the sup norm. The topology of $\mathcal{D}^n_K(E, F)$ is the coarsest topology for which all these maps are continuous. Its uniform structure is the coarsest one for which they are uniformly continuous.

So a sequence $f_j \to f$ in $\mathcal{D}^n_K(E, F)$ if and only if $D^i f_j \to D^i f$ uniformly for each $i \le n$. The space $\mathcal{D}_K(\Omega, F)$ of Section 4 is the case $n = \infty$.

::: mathlib
`ContDiffMapSupportedIn.topologicalSpace` · `Mathlib.Analysis.Distribution.ContDiffMapSupportedIn`

The notation is `𝓓^{n}_{K}(E, F)`. The topology is the infimum over `i : ℕ` of the topologies induced by `structureMapLM ℝ n i`, where `ContDiffMapSupportedIn.structureMapLM 𝕜 n i f` is `iteratedFDeriv ℝ i f` as a bounded continuous function for `i ≤ n`, and `0` for `i > n`. The uniform structure `ContDiffMapSupportedIn.uniformSpace` is the infimum of the pulled back uniform structures, with its topology replaced by this one, so that the two topologies agree by definition. The continuous form of the structure maps is `ContDiffMapSupportedIn.structureMapCLM`.

<?decl ContDiffMapSupportedIn.topologicalSpace?>
<?decl ContDiffMapSupportedIn.uniformSpace?>
:::

**Definition (Iterated derivative with fixed support).** For $i, k, n$ the map $D^i : \mathcal{D}^n_K(E, F) \to \mathcal{D}^k_K(E, L^i(E; F))$, where $L^i(E; F)$ is the space of continuous $i$-linear maps, is $f \mapsto D^i f$ if $k + i \le n$, and the zero map otherwise.

The derivative of a function that vanishes outside $K$ vanishes outside $K$, so the map is well defined when $k + i \le n$. The zero map in the other case lets Mathlib state results without a hypothesis on $i$, $k$ and $n$. In Mathlib this is `ContDiffMapSupportedIn.iteratedFDerivLM 𝕜 n k i`, a linear map over the scalar field `𝕜`, with the rule `ContDiffMapSupportedIn.iteratedFDerivLM_apply`.

**Definition (Change of values of a distribution).** Let $A : F \to F'$ be a continuous real linear map. For a distribution $T$ on $\Omega$ with values in $F$, let $(A_*T)(\varphi) = A(T(\varphi))$ for each test function $\varphi$.

For a locally integrable $u$, $A_*T_u = T_{A \circ u}$, since $A$ commutes with the integral. In Mathlib this is `Distribution.mapCLM A`, with the rule `Distribution.mapCLM_apply`.

### Theorems and proofs

**Lemma (A bound with $1 + \|x\|$).** Let $k \le M$ and $n \le N$. For $f \in \mathcal{S}(E, F)$ and $x \in E$,
$$(1 + \|x\|)^k\|D^n f(x)\| \le 2^M \max_{k' \le M,\, n' \le N} p_{k',n'}(f).$$

*Proof.* By the binomial theorem $(1 + \|x\|)^k = \sum_{j \le k}\binom{k}{j}\|x\|^j$. Each term gives $\binom{k}{j}\|x\|^j\|D^n f(x)\| \le \binom{k}{j}p_{j,n}(f)$. The sum of the binomial coefficients is $2^k \le 2^M$. $\square$

In Mathlib this is `SchwartzMap.one_add_le_sup_seminorm_apply`, with the maximum written `(Finset.Iic (M, N)).sup (fun m => SchwartzMap.seminorm 𝕜 m.1 m.2) f`.

**Proposition (Schwartz space is locally convex).** The topology of $\mathcal{S}(E, F)$ makes it a locally convex topological vector space, and its uniform structure makes addition uniformly continuous.

*Proof.* The topology is defined by the family $(p_{k,n})$, so a basis of neighbourhoods of $0$ consists of the finite intersections of sets $\{p_{k,n} < \varepsilon\}$. Each such set is convex and balanced, since $p_{k,n}$ is a seminorm. The neighbourhoods of a point $f$ are the translates $f + U$, and the entourages are the sets $\{(f, g) : g - f \in U\}$, which makes subtraction uniformly continuous. $\square$

In Mathlib these are the instances `SchwartzMap.instIsUniformAddGroup` and `SchwartzMap.instLocallyConvexSpace`. Both come from `schwartz_withSeminorms` of Section 2, with the uniform structure `SchwartzMap.instUniformSpace` and the group structure `SchwartzMap.instIsTopologicalAddGroup`.

**Proposition (Change of variable).** Let $D$ be a real normed space, and let $g : D \to E$ have temperate growth, with $k$ and $C$ such that $\|x\| \le C(1 + \|g(x)\|)^k$ for all $x$. Then $f \mapsto f \circ g$ is a continuous linear map $\mathcal{S}(E, F) \to \mathcal{S}(D, F)$.

*Proof idea.* The chain rule for higher derivatives (Volume 17) bounds $\|D^n(f \circ g)(x)\|$ by a sum of terms $\|D^j f(g(x))\|$ times products of $\|D^i g(x)\| \le C'(1 + \|x\|)^l$. The hypothesis on $g$ turns powers of $\|x\|$ into powers of $1 + \|g(x)\|$, and the lemma bounds $(1 + \|g(x)\|)^{k'}\|D^j f(g(x))\|$ by finitely many seminorms of $f$. $\square$

::: mathlib
`SchwartzMap.compCLM` · `Mathlib.Analysis.Distribution.SchwartzSpace.Basic`

`compCLM 𝕜 hg hg_upper : 𝓢(E, F) →L[𝕜] 𝓢(D, F)` takes `hg : g.HasTemperateGrowth` and `hg_upper : ∃ (k : ℕ) (C : ℝ), ∀ x, ‖x‖ ≤ C * (1 + ‖g x‖) ^ k`. The rule is `SchwartzMap.compCLM_apply`: the image of `f` is `f ∘ g`. The variants `SchwartzMap.compCLMOfAntilipschitz` and `SchwartzMap.compCLMOfContinuousLinearEquiv` derive the second hypothesis from an antilipschitz bound or from a linear equivalence.

<?decl SchwartzMap.compCLM?>
:::

**Proposition (The integral).** Let $\mu$ be a measure on $D$ with $\int(1 + \|x\|)^{-r}\,d\mu < \infty$ for some $r \in \mathbb{N}$, for example the Lebesgue measure with $r = \dim D + 1$. Then $f \mapsto \int f\,d\mu$ is a continuous linear map $\mathcal{S}(D, V) \to V$ for a Banach space $V$.

*Proof.* By the lemma with $M = r$ and $N = 0$, $\|f(x)\| \le (1 + \|x\|)^{-r}\,2^r\max_{k \le r}p_{k,0}(f)$. Integrate: $\|\int f\,d\mu\| \le 2^r\big(\int(1 + \|x\|)^{-r}\,d\mu\big)\max_{k \le r}p_{k,0}(f)$. A linear map bounded by finitely many seminorms is continuous. $\square$

In Mathlib this is `SchwartzMap.integralCLM 𝕜 μ`, for `μ` with `MeasureTheory.Measure.HasTemperateGrowth μ`, and with the rule `SchwartzMap.integralCLM_apply`. It is built with `SchwartzMap.mkCLMtoNormedSpace` from the bound of the proof.

**Proposition (Iterated directional derivatives).** For $f \in \mathcal{S}(E, F)$ and $m_1, \dots, m_n \in E$,
$$\partial^{(m_1, \dots, m_n)} f(x) = D^n f(x)(m_1, \dots, m_n).$$

*Proof.* Induction on $n$. The case $n = 0$ is $f(x) = f(x)$. For $n + 1$, $\partial_{m_1}$ of the function $x \mapsto D^n f(x)(m_2, \dots, m_{n+1})$ is $D(D^n f)(x)(m_1)$ applied to $(m_2, \dots, m_{n+1})$, which is $D^{n+1}f(x)(m_1, \dots, m_{n+1})$. $\square$

In Mathlib this is `SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv`: `∂^{m} f x = iteratedFDeriv ℝ n f x m` for `m : Fin n → E`.

**Proposition (The Laplacian in any orthonormal basis).** For every orthonormal basis $(b_i)$ of $E$, $\Delta f = \sum_i \partial_{b_i}\partial_{b_i} f$.

*Proof.* By the last proposition, $\sum_i \partial_{b_i}\partial_{b_i} f(x) = \sum_i D^2 f(x)(b_i, b_i)$. This is the trace of the bilinear map $D^2 f(x)$ with respect to the inner product, and the trace of a bilinear map does not depend on the orthonormal basis. $\square$

In Mathlib this is `SchwartzMap.laplacian_eq_sum b f`, for `b : OrthonormalBasis ι ℝ E`.

**Proposition (Integration by parts).** Let $f \in \mathcal{S}(E, F_1)$, $g \in \mathcal{S}(E, F_2)$, and let $L : F_1 \times F_2 \to F_3$ be a continuous bilinear map. For $v \in E$ and an additive Haar measure $\mu$,
$$\int L(f, \partial_v g)\,d\mu = -\int L(\partial_v f, g)\,d\mu, \qquad \int L(f, \Delta g)\,d\mu = \int L(\Delta f, g)\,d\mu.$$

*Proof.* The function $u = L(f, g)$ is a Schwartz function, and $\partial_v u = L(\partial_v f, g) + L(f, \partial_v g)$ by the product rule. Step 3 of the proof of the theorem on derivatives of tempered distributions in Section 4 gives $\int\partial_v u\,d\mu = 0$, which is the first formula. For the second, apply the first formula twice for each $e_i$ and add over $i$. $\square$

In Mathlib these are `SchwartzMap.integral_bilinear_lineDerivOp_right_eq_neg_left f g L v` and `SchwartzMap.integral_bilinear_laplacian_right_eq_left f g L`. The case of a product of scalar functions is `SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left`.

**Proposition (Derivatives as Fourier multipliers).** For $m \in E$ and $f \in \mathcal{S}(E, F)$,
$$\partial_m f = 2\pi i\,T_{\langle\cdot, m\rangle}f, \qquad \Delta f = -(2\pi)^2\,T_{\|\cdot\|^2}f.$$
The same formulas hold for a tempered distribution $f$, with the multiplier of Section 4.

*Proof.* Section 2 gives $\mathcal{F}(\partial_m f)(\xi) = 2\pi i\langle\xi, m\rangle\mathcal{F}f(\xi)$. Apply $\mathcal{F}^{-1}$: this is the first formula. For the Laplacian, apply the first formula twice for each $e_i$. The product rule for multipliers gives $(2\pi i)^2 T_{\langle\cdot, e_i\rangle^2}f$, and $\sum_i\langle\xi, e_i\rangle^2 = \|\xi\|^2$. For a tempered distribution the proof is the same, with the formula of Section 4 for the transform of $\partial_m T$. $\square$

::: mathlib
`SchwartzMap.lineDeriv_eq_fourierMultiplierCLM` · `Mathlib.Analysis.Distribution.FourierMultiplier`

The statement is `∂_{m} f = (2 * π * Complex.I) • fourierMultiplierCLM F (inner ℝ · m) f`. The Laplacian is `SchwartzMap.laplacian_eq_fourierMultiplierCLM`: `Δ f = -(2 * π) ^ 2 • fourierMultiplierCLM F (‖·‖ ^ 2) f`. On tempered distributions the first formula is `TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM`, and the second is the form of Section 4. The proofs rewrite with `SchwartzMap.fourier_lineDerivOp_eq` and `TemperedDistribution.fourier_lineDerivOp_eq`.

<?decl SchwartzMap.lineDeriv_eq_fourierMultiplierCLM?>
<?decl SchwartzMap.laplacian_eq_fourierMultiplierCLM?>
<?decl TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM?>
:::

**Proposition (The topology of $\mathcal{D}^n_K$).** The space $\mathcal{D}^n_K(E, F)$ is a topological vector space: addition and scalar multiplication are continuous.

*Proof.* Each map $f \mapsto D^i f$ is linear into a normed space. A topology induced by a linear map from a topological vector space keeps addition and scalar multiplication continuous, and so does an infimum of such topologies. $\square$

In Mathlib these are the instances `ContDiffMapSupportedIn.isTopologicalAddGroup` and `ContDiffMapSupportedIn.continuousSMul`, for any scalar field `𝕜` that acts on `F`. The file also has `ContDiffMapSupportedIn.isUniformAddGroup` and `ContDiffMapSupportedIn.locallyConvexSpace`.

**Proposition (Change of values is continuous).** In the definition of $A_*$, the map $T \mapsto A_*T$ is a continuous linear map between the spaces of distributions with values in $F$ and in $F'$.

*Proof.* Linearity is clear. The topology on distributions is the topology of uniform convergence on compact sets of test functions. On such a set $S$, $A_*T - A_*T' = A \circ (T - T')$, and $A$ is continuous and linear, so $T' \to T$ uniformly on $S$ implies $A_*T' \to A_*T$ uniformly on $S$. $\square$

::: mathlib
`Distribution.mapCLM` · `Mathlib.Analysis.Distribution.Distribution`

`mapCLM A : 𝓓'^{n}(Ω, F) →L[ℝ] 𝓓'^{n}(Ω, F')` for `A : F →L[ℝ] F'`, defined by `A.postcompCompactConvergenceCLM`. The rule `Distribution.mapCLM_apply` is `mapCLM A T f = A (T f)`.

<?decl Distribution.mapCLM?>
:::

### Examples

**Example (The Laplacian of a Gaussian).** Let $\gamma(x) = e^{-\pi\|x\|^2}$ on $E$ of dimension $d$. Then $\partial_{e_i}\gamma(x) = -2\pi x_i\gamma(x)$ and $\partial_{e_i}\partial_{e_i}\gamma(x) = (4\pi^2x_i^2 - 2\pi)\gamma(x)$, so $\Delta\gamma(x) = (4\pi^2\|x\|^2 - 2\pi d)\gamma(x)$. On the other side, $\mathcal{F}\gamma = \gamma$, and $-(2\pi)^2 T_{\|\cdot\|^2}\gamma = -4\pi^2\mathcal{F}^{-1}(\|\xi\|^2\gamma)$. The transform of $\|\xi\|^2\gamma$ is $-\Delta\gamma/(4\pi^2)$ by the formula of Section 2 for the derivative of a transform, so both sides agree.

**Example (A change of variable).** Let $g(x) = 2x$ on $E$. It is linear, so it has temperate growth, and $\|x\| = \frac12\|g(x)\| \le (1 + \|g(x)\|)$. The proposition gives the continuous linear map $f \mapsto f(2\,\cdot)$ of $\mathcal{S}(E, F)$. The map $g(x) = x^3$ on $\mathbb{R}$ is a polynomial, and $|x| \le 1 + |g(x)|$, so $f \mapsto f(x^3)$ is also continuous on $\mathcal{S}(\mathbb{R}, F)$. The map $g = 0$ fails the second hypothesis, and indeed $f \circ g$ is the constant $f(0)$, which is not a Schwartz function unless $f(0) = 0$.

**Example (The real part of a distribution).** Let $A = \operatorname{Re} : \mathbb{C} \to \mathbb{R}$, a continuous real linear map. For a complex distribution $T$, $A_*T$ is the real distribution $\varphi \mapsto \operatorname{Re}T(\varphi)$. For $T = T_u$ with $u$ locally integrable, $A_*T_u = T_{\operatorname{Re}u}$.

### The library around it

- `SchwartzMap.one_add_le_sup_seminorm_apply`: the bound $(1 + \|x\|)^k\|D^n f(x)\| \le 2^M$ times the maximum of the seminorms of index at most $(M, N)$.
- `SchwartzMap.instIsUniformAddGroup`: the uniform structure of `𝓢(E, F)` makes it a uniform additive group.
- `SchwartzMap.instLocallyConvexSpace`: `𝓢(E, F)` is a locally convex real space.
- `SchwartzMap.compCLM`: composition on the right with a function of temperate growth that grows at least polynomially is a continuous linear map.
- `SchwartzMap.integralCLM`: the integral against a measure of temperate growth is a continuous linear map `𝓢(D, V) →L[𝕜] V`.
- `SchwartzMap.instLineDeriv`: the directional derivative `∂_{m}` on `𝓢(E, F)`.
- `SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv`: iterated directional derivatives are values of `iteratedFDeriv`.
- `SchwartzMap.instLaplacian`: the Laplacian `Δ` on `𝓢(E, F)`.
- `SchwartzMap.laplacian_eq_sum`: `Δ f = ∑ i, ∂_{b i} (∂_{b i} f)` for every orthonormal basis `b`.
- `SchwartzMap.integral_bilinear_lineDerivOp_right_eq_neg_left`: integration by parts for `∂_{v}` and a bilinear map.
- `SchwartzMap.integral_bilinear_laplacian_right_eq_left`: the Laplacian is symmetric for a bilinear pairing.
- `SchwartzMap.fourierMultiplierCLM`: the Fourier multiplier $\mathcal{F}^{-1}(g \cdot \mathcal{F}f)$ on Schwartz space.
- `SchwartzMap.lineDeriv_eq_fourierMultiplierCLM`: `∂_{m}` is $2\pi i$ times the multiplier with symbol $\langle\cdot, m\rangle$.
- `SchwartzMap.laplacian_eq_fourierMultiplierCLM`: `Δ` is $-(2\pi)^2$ times the multiplier with symbol $\|\cdot\|^2$.
- `TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM`: the same formula for `∂_{m}` on tempered distributions.
- `ContDiffMapSupportedIn.topologicalSpace`: the topology of uniform convergence of all derivatives up to order `n`.
- `ContDiffMapSupportedIn.uniformSpace`: the uniform structure of the same convergence.
- `ContDiffMapSupportedIn.isTopologicalAddGroup`: addition and negation are continuous.
- `ContDiffMapSupportedIn.continuousSMul`: scalar multiplication is continuous.
- `ContDiffMapSupportedIn.iteratedFDerivLM`: the linear map $f \mapsto D^i f$ into `𝓓^{k}_{K}(E, E [×i]→L[ℝ] F)`, zero if `k + i > n`.
- `Distribution.mapCLM`: a continuous linear map of the values induces a continuous linear map of distributions.

Common errors of a learner:

- Using `SchwartzMap.fourierMultiplierCLM` with a symbol that does not have temperate growth. The definition then gives the zero map, and no lemma of the file applies.
- Expecting `ContDiffMapSupportedIn.iteratedFDerivLM 𝕜 n k i` to be the derivative when `k + i > n`. It is `0` there.

### Exercises

1. (A) Show that $(1 + \|x\|)^2\|f(x)\| \le 4\max(p_{0,0}(f), p_{1,0}(f), p_{2,0}(f))$ for $f \in \mathcal{S}(E, F)$.
2. (A) Compute $\Delta f$ for $f(x, y) = e^{-\pi(x^2 + y^2)}xy$ on $\mathbb{R}^2$ in the standard basis and in the basis $\big((1, 1)/\sqrt2, (1, -1)/\sqrt2\big)$, and compare.
3. (A) Show that the multiplier with the constant symbol $c$ is $c$ times the identity.
4. (B) Show that $f \mapsto f(Ax + b)$ is a continuous linear map of $\mathcal{S}(E, F)$ for an invertible linear map $A$ of $E$ and $b \in E$.
5. (B) Prove the product rule $T_{g_1}T_{g_2} = T_{g_1 g_2}$ for symbols of temperate growth.
6. (B) Use integration by parts to show $\int f\,\Delta f\,dx = -\sum_i\int(\partial_{e_i}f)^2\,dx \le 0$ for real $f \in \mathcal{S}(\mathbb{R}^d, \mathbb{R})$.
7. (B) Show that $1 - \Delta/(4\pi^2)$ is the multiplier with symbol $1 + \|\xi\|^2$, and that it is a bijection of $\mathcal{S}(E, F)$.
8. (C) Let $\mu$ be a finite measure on $D$. Show that $f \mapsto \int f\,d\mu$ is continuous on $\mathcal{S}(D, V)$, with the bound $\mu(D)\,p_{0,0}(f)$.

### Notes and history

The Schwartz space carries the name of Laurent Schwartz, whose theory of distributions contains the tempered distributions. The description of differential operators with constant coefficients as Fourier multipliers is the starting point of the theory of pseudodifferential operators.

### Reference

<?reference?>
