---
title: Distributions
kind: theory
modules:
  - Mathlib.Analysis.Distribution.TestFunction
  - Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
  - Mathlib.Analysis.Distribution.Distribution
  - Mathlib.Analysis.Distribution.TemperedDistribution
  - Mathlib.Analysis.Distribution.Support
  - Mathlib.Analysis.Distribution.DerivNotation
  - Mathlib.Analysis.Distribution.FourierMultiplier
  - Mathlib.Analysis.Distribution.Sobolev
  - Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
explains:
  E3: [TestFunction, Distribution, Distribution.ofFun, TemperedDistribution, Distribution.dsupport, ae_eq_zero_of_integral_contDiff_smul_eq_zero, MeasureTheory.Lp.toTemperedDistributionCLM, TemperedDistribution.smulLeftCLM, TemperedDistribution.instLineDeriv]
  E2: [ContDiffMapSupportedIn, TestFunction.topologicalSpace, TestFunction.continuous_iff_continuous_comp, Distribution.delta, Distribution.delta_apply, Distribution.ofFun_apply, Distribution.ofFun_injective, Distribution.ofFun_dirac_eq_delta, Distribution.lineDerivOp_apply_apply, Distribution.IsVanishingOn, Distribution.notMem_dsupport_iff, Distribution.dsupport_delta, Distribution.TemperedDistribution.dsupport_delta, Distribution.dsupport_lineDerivOp_subset, TemperedDistribution.delta, TemperedDistribution.fourier_apply, TemperedDistribution.fourier_delta_zero, TemperedDistribution.fourier_lineDerivOp_eq, TemperedDistribution.lineDerivOp_apply_apply, SchwartzMap.toTemperedDistributionCLM, TemperedDistribution.fourier_toTemperedDistributionCLM_eq, Function.HasTemperateGrowth.toTemperedDistribution, MeasureTheory.Lp.toTemperedDistribution, MeasureTheory.Measure.toTemperedDistribution, LineDeriv, Laplacian, TemperedDistribution.fourierMultiplierCLM, TemperedDistribution.laplacian_eq_fourierMultiplierCLM, TemperedDistribution.besselPotential, TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier, TemperedDistribution.MemSobolev.lineDerivOp]
  E1: auto
lower:
  TestFunction.topologicalSpace: "the topology in the definition of TestFunction"
  TestFunction.continuous_iff_continuous_comp: "the universal property of TestFunction.topologicalSpace"
  Distribution.IsVanishingOn: "the auxiliary predicate in the definition of Distribution.dsupport"
  Distribution.dsupport_delta: "the computation of Distribution.dsupport for the example Distribution.delta"
  Distribution.TemperedDistribution.dsupport_delta: "the form of Distribution.dsupport_delta for TemperedDistribution.delta"
  SchwartzMap.toTemperedDistributionCLM: "the Schwartz case of MeasureTheory.Lp.toTemperedDistributionCLM"
  Function.HasTemperateGrowth.toTemperedDistribution: "a variant of MeasureTheory.Lp.toTemperedDistributionCLM for functions of temperate growth"
  MeasureTheory.Lp.toTemperedDistribution: "the function under the linear map MeasureTheory.Lp.toTemperedDistributionCLM"
  MeasureTheory.Measure.toTemperedDistribution: "a variant of MeasureTheory.Lp.toTemperedDistributionCLM for measures"
  TemperedDistribution.besselPotential: "the operator in TemperedDistribution.MemSobolev, a case of TemperedDistribution.fourierMultiplierCLM"
  TemperedDistribution.MemSobolev.lineDerivOp: "a case of TemperedDistribution.MemSobolev.fourierMultiplierCLM_of_bounded"
  Laplacian: "the notation class for the Laplacian, with instances on Schwartz functions and on tempered distributions"
  TemperedDistribution.fourierMultiplierCLM: "a composition of three continuous linear maps of this chapter, the general form of TemperedDistribution.besselPotential"
  TemperedDistribution.laplacian_eq_fourierMultiplierCLM: "TemperedDistribution.fourier_lineDerivOp_eq applied twice in each direction of an orthonormal basis"
families: []
requires: [V16.C06, V17.C07, V18.C05, V18.C07, V19.C06]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Distributions

### Overview

Many functions of analysis have no derivative and no Fourier transform in the classical sense. A distribution is a continuous linear form on a space of test functions. A locally integrable function $f$ gives the distribution $\varphi \mapsto \int\varphi f$, and the integration by parts formula turns into a definition: the derivative of a distribution $T$ is $\varphi \mapsto -T(\varphi')$. Every distribution then has derivatives of all orders.

The same idea with the Schwartz space of Section 2 in place of the test functions gives the tempered distributions. The multiplication formula of Section 1 turns into a definition: $(\mathcal{F}T)(g) = T(\mathcal{F}g)$. So every tempered distribution has a Fourier transform, and the constant $1$ and the Dirac mass $\delta_0$ are transforms of each other. Every $L^p$ function is a tempered distribution, and a tempered distribution can be multiplied by a smooth function of temperate growth and differentiated.

### Definitions

**Definition (Test functions).** Let $\Omega$ be an open subset of a finite-dimensional real normed space $E$. A test function on $\Omega$ is a smooth function $\varphi : E \to F$ with compact support $\operatorname{tsupport}\varphi \subseteq \Omega$. For a compact $K \subseteq \Omega$, the test functions with support in $K$ form the space $\mathcal{D}_K(\Omega, F)$ with the seminorms $\sup_x\|D^k\varphi(x)\|$, $k \in \mathbb{N}$. The space $\mathcal{D}(\Omega, F)$ of all test functions carries the finest locally convex topology for which every inclusion $\mathcal{D}_K \to \mathcal{D}$ is continuous.

::: mathlib
`TestFunction` · `Mathlib.Analysis.Distribution.TestFunction`

`TestFunction Ω F n`, with notation `𝓓^{n}(Ω, F)`, for `Ω : Opens E` and `n : ℕ∞`; `𝓓(Ω, F)` is the case `n = ⊤`. The space with fixed support is `ContDiffMapSupportedIn E F n K`, and `TestFunction.ofSupportedIn` is the inclusion. The topology is `TestFunction.topologicalSpace`. Its main property is `TestFunction.continuous_iff_continuous_comp`: a linear map into a locally convex space is continuous if and only if its composition with each inclusion is continuous.

<?decl TestFunction?>
<?decl ContDiffMapSupportedIn?>
<?decl TestFunction.topologicalSpace?>
<?decl TestFunction.continuous_iff_continuous_comp?>
:::

**Definition (Distribution).** An $F$-valued distribution on $\Omega$ is a continuous $\mathbb{R}$-linear map $T : \mathcal{D}(\Omega, \mathbb{R}) \to F$. Examples: for $f$ locally integrable on $\Omega$, $T_f(\varphi) = \int\varphi(x)f(x)\,dx$; for $a \in \Omega$, the Dirac mass $\delta_a(\varphi) = \varphi(a)$.

**Definition (Derivative).** The derivative of a distribution $T$ along $m \in E$ is $(\partial_m T)(\varphi) = T(-\partial_m\varphi)$.

**Definition (Support).** $T$ vanishes on an open set $U$ if $T(\varphi) = 0$ for every $\varphi$ with $\operatorname{tsupport}\varphi \subseteq U$. The support of $T$ is the complement of the union of all open sets on which $T$ vanishes. It is closed.

::: mathlib
`Distribution` · `Mathlib.Analysis.Distribution.Distribution`

`Distribution Ω F n`, with notation `𝓓'^{n}(Ω, F)` and `𝓓'(Ω, F)` for `n = ⊤`, is `𝓓^{n}(Ω, ℝ) →L_c[ℝ] F`. `Distribution.ofFun Ω f μ n` is $T_f$, with `Distribution.ofFun_apply`. It is the zero map if `f` is not locally integrable on `Ω`. `Distribution.delta x` is $\delta_x$, with `delta_apply` and `ofFun_dirac_eq_delta`. The derivative is the notation `∂_{m}` of the class `LineDeriv`, and `Distribution.lineDerivOp_apply_apply` is `(∂_{m} f) g = f (-∂_{m} g)`. The support is `Distribution.dsupport`, defined with `Distribution.IsVanishingOn` for any `FunLike` map.

<?decl Distribution?>
<?decl Distribution.ofFun?>
<?decl Distribution.ofFun_apply?>
<?decl Distribution.delta?>
<?decl Distribution.delta_apply?>
<?decl Distribution.ofFun_dirac_eq_delta?>
<?decl LineDeriv?>
<?decl Distribution.lineDerivOp_apply_apply?>
<?decl Distribution.dsupport?>
<?decl Distribution.IsVanishingOn?>
<?decl Distribution.notMem_dsupport_iff?>
<?decl Distribution.dsupport_lineDerivOp_subset?>
:::

**Definition (Tempered distribution).** Let $E$ be a finite-dimensional real inner product space. A tempered distribution is a continuous $\mathbb{C}$-linear map $T : \mathcal{S}(E, \mathbb{C}) \to F$. Its Fourier transform is $(\mathcal{F}T)(g) = T(\mathcal{F}g)$, its inverse transform is $(\mathcal{F}^{-1}T)(g) = T(\mathcal{F}^{-1}g)$, and its derivative is $(\partial_m T)(g) = T(-\partial_m g)$.

**Definition (Functions and measures as tempered distributions).** A Schwartz function, a function of temperate growth or an element of $L^p$ gives the tempered distribution $T_f(g) = \int g f$, and a measure $\mu$ of temperate growth gives $T_\mu(g) = \int g\,d\mu$.

::: mathlib
`TemperedDistribution` · `Mathlib.Analysis.Distribution.TemperedDistribution`

`TemperedDistribution E F`, notation `𝓢'(E, F)`, is `𝓢(E, ℂ) →L[ℂ] F` with the topology of pointwise convergence. The rules are `TemperedDistribution.fourier_apply` and `TemperedDistribution.lineDerivOp_apply_apply`. A Schwartz function `f` gives `SchwartzMap.toTemperedDistributionCLM E F μ f`, a function of temperate growth gives `Function.HasTemperateGrowth.toTemperedDistribution`, an element of $L^p$ gives `MeasureTheory.Lp.toTemperedDistribution`, and a measure gives `MeasureTheory.Measure.toTemperedDistribution`. In each case the form is $g \mapsto \int g\,f$. The Dirac mass is `TemperedDistribution.delta`.

<?decl TemperedDistribution?>
<?decl TemperedDistribution.fourier_apply?>
<?decl TemperedDistribution.lineDerivOp_apply_apply?>
<?decl SchwartzMap.toTemperedDistributionCLM?>
<?decl Function.HasTemperateGrowth.toTemperedDistribution?>
<?decl MeasureTheory.Lp.toTemperedDistribution?>
<?decl MeasureTheory.Measure.toTemperedDistribution?>
<?decl TemperedDistribution.delta?>
:::

### Theorems and proofs

**Proposition (Continuity on test functions).** A linear map $T$ from $\mathcal{D}(\Omega, F)$ to a locally convex space is continuous if and only if its restriction to $\mathcal{D}_K(\Omega, F)$ is continuous for every compact $K \subseteq \Omega$.

*Proof.* A restriction of a continuous map is continuous. Conversely, let $U$ be a convex balanced neighbourhood of $0$. Then $T^{-1}(U)$ is convex and balanced, and its intersection with each $\mathcal{D}_K$ is a neighbourhood of $0$ there. By the definition of the topology, $T^{-1}(U)$ is a neighbourhood of $0$ in $\mathcal{D}(\Omega, F)$. So $T$ is continuous at $0$, and a linear map continuous at $0$ is continuous. $\square$

**Theorem (Fundamental lemma).** Let $f : E \to F$ be locally integrable, and suppose $\int g(x)f(x)\,dx = 0$ for every smooth $g : E \to \mathbb{R}$ with compact support. Then $f = 0$ almost everywhere. So the map $f \mapsto T_f$ is injective on locally integrable functions modulo null sets.

*Proof.* Fix $R > 0$ and a smooth $\chi$ with compact support and $\chi = 1$ on the ball $B(0, R + 1)$. Then $h = \chi f$ is integrable. Let $\rho \ge 0$ be smooth with support in $B(0, 1)$ and $\int\rho = 1$, and $\rho_\varepsilon(z) = \varepsilon^{-d}\rho(z/\varepsilon)$. For $\|x\| < R$ and $\varepsilon < 1$, the function $y \mapsto \rho_\varepsilon(x - y)$ is smooth with compact support in $B(0, R + 1)$, where $\chi = 1$. So
$$(\rho_\varepsilon * h)(x) = \int\rho_\varepsilon(x - y)f(y)\,dy = 0.$$
Convolution with $\rho_\varepsilon$ tends to the identity in $L^1$: this holds for continuous $h$ with compact support by uniform continuity, and for all $h \in L^1$ by density (Volume 18) and the bound $\|\rho_\varepsilon * h\|_1 \le \|h\|_1$. So $h = 0$ almost everywhere on $B(0, R)$, that is $f = 0$ there. Take $R = 1, 2, \ldots$. $\square$

::: mathlib
`ae_eq_zero_of_integral_contDiff_smul_eq_zero` · `Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff`

The hypothesis is `LocallyIntegrable f μ` and the vanishing of `∫ x, g x • f x ∂μ` for every `g : E → ℝ` with `ContDiff ℝ ⊤ g` and `HasCompactSupport g`. The local form on an open set is `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`. The consequence for distributions is `Distribution.ofFun_injective`.

<?decl ae_eq_zero_of_integral_contDiff_smul_eq_zero?>
<?decl IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero?>
<?decl Distribution.ofFun_injective?>
:::

**Proposition (Classical and weak derivatives).** Let $f : \mathbb{R} \to \mathbb{C}$ be $C^1$. Then $(T_f)' = T_{f'}$.

*Proof.* Let $\varphi$ be a test function with support in $[-a, a]$. Integration by parts on $[-a, a]$ gives
$$(T_f)'(\varphi) = -\int_{-a}^{a}\varphi'(x)f(x)\,dx = -\big[\varphi f\big]_{-a}^{a} + \int_{-a}^{a}\varphi(x)f'(x)\,dx = T_{f'}(\varphi),$$
since $\varphi(\pm a) = 0$. $\square$

**Proposition (Support of a Dirac mass).** For $a \in \Omega$, the support of $\delta_a$ is $\{a\}$. The same holds for the tempered Dirac mass $g \mapsto g(a)$ on $E$.

*Proof.* The set $U = \Omega \setminus \{a\}$ is open, and every $\varphi$ with support in $U$ has $\varphi(a) = 0$, so $\delta_a$ vanishes on $U$. The support therefore lies in $\{a\}$. If $V$ is an open set that contains $a$, take a smooth bump $\varphi$ with $\varphi(a) = 1$ and support in $V$. Then $\delta_a(\varphi) \ne 0$, so $\delta_a$ does not vanish on $V$, and $a$ is in the support. A bump function is a Schwartz function, so the same proof works for the tempered Dirac mass. $\square$

::: mathlib
`Distribution.dsupport_delta` · `Mathlib.Analysis.Distribution.Support`

`∀ x ∈ Ω, dsupport (delta x) = {x}`, and `Distribution.TemperedDistribution.dsupport_delta` is the tempered form. Also `Distribution.dsupport_lineDerivOp_subset`: a derivative does not enlarge the support.

<?decl Distribution.dsupport_delta?>
<?decl Distribution.TemperedDistribution.dsupport_delta?>
:::

**Theorem (Fourier transform of tempered distributions).** (a) For a Schwartz function $f$, $\mathcal{F}T_f = T_{\mathcal{F}f}$. (b) $\mathcal{F}\delta_0 = T_1$, the distribution $g \mapsto \int g$. (c) $\mathcal{F}(\partial_m T) = 2\pi i\langle x, m\rangle\,\mathcal{F}T$.

*Proof.* (a) For a Schwartz $g$, the multiplication formula of Section 1 gives $(\mathcal{F}T_f)(g) = \int\mathcal{F}g\,f = \int g\,\mathcal{F}f = T_{\mathcal{F}f}(g)$. (b) $(\mathcal{F}\delta_0)(g) = \mathcal{F}g(0) = \int g(x)\,dx$. (c) Section 2 proves $\mathcal{F}(x_m g) = \frac{-1}{2\pi i}\partial_m\mathcal{F}g$ with $x_m = \langle x, m\rangle$. So
$$\mathcal{F}(\partial_m T)(g) = T(-\partial_m\mathcal{F}g) = T\big(\mathcal{F}(2\pi i\,x_m g)\big) = 2\pi i\,(\mathcal{F}T)(x_m g). \qquad\square$$

::: mathlib
`TemperedDistribution.fourier_delta_zero` · `Mathlib.Analysis.Distribution.TemperedDistribution`

`𝓕 (delta 0) = volume.toTemperedDistribution`. Part (a) is `TemperedDistribution.fourier_toTemperedDistributionCLM_eq`, and part (c) is `TemperedDistribution.fourier_lineDerivOp_eq`. On $L^2$, `MeasureTheory.Lp.fourier_toTemperedDistribution_eq` states that the transform of Section 3 agrees with this one.

<?decl TemperedDistribution.fourier_delta_zero?>
<?decl TemperedDistribution.fourier_toTemperedDistributionCLM_eq?>
<?decl TemperedDistribution.fourier_lineDerivOp_eq?>
<?decl MeasureTheory.Lp.fourier_toTemperedDistribution_eq?>
:::

**Theorem ($L^p$ functions as tempered distributions).** Let $\mu$ be a Borel measure on $E$ of temperate growth, that is, $c_N = \int(1 + \|x\|)^{-N}\,d\mu < \infty$ for some $N$. Let $1 \le p \le \infty$ and $f \in L^p(\mu, F)$. Then $T_f(g) = \int g(x)f(x)\,d\mu(x)$ is a tempered distribution, and the map $f \mapsto T_f$ from $L^p(\mu, F)$ to the tempered distributions is linear and continuous. If $\mu$ is the Lebesgue measure, the map is injective.

*Proof.* Let $q$ be the conjugate exponent, $\frac1p + \frac1q = 1$.

Step 1: Schwartz functions are in $L^q(\mu)$. The argument of the lemma of Section 2 gives $(1 + \|x\|)^N|g(x)| \le 2^N\big(p_{0,0}(g) + p_{N,0}(g)\big)$. For $q = \infty$, $\|g\|_\infty \le p_{0,0}(g)$. For $q < \infty$, $(1 + \|x\|)^{-Nq} \le (1 + \|x\|)^{-N}$, so
$$\|g\|_q \le c_N^{1/q}\,2^N\big(p_{0,0}(g) + p_{N,0}(g)\big).$$
Step 2: $T_f$ is a tempered distribution. It is linear in $g$, and Hölder's inequality (Volume 18, Chapter 7) gives $\|T_f(g)\| \le \|g\|_q\|f\|_p$. With Step 1, $T_f$ is bounded by a constant times $p_{0,0} + p_{N,0}$, so it is continuous on $\mathcal{S}(E, \mathbb{C})$.

Step 3: continuity. The map $f \mapsto T_f$ is linear. The topology of tempered distributions is the topology of pointwise convergence, so it is sufficient that $f \mapsto T_f(g)$ is continuous for each $g$. This follows from the bound $\|T_f(g)\| \le \|g\|_q\|f\|_p$ of Step 2.

Step 4: injectivity. Let $T_f = 0$. A function in $L^p$ is locally integrable, by Hölder's inequality on each compact set. Every smooth real $\varphi$ with compact support is a Schwartz function, so $\int\varphi f = T_f(\varphi) = 0$. The fundamental lemma gives $f = 0$ almost everywhere. $\square$

::: mathlib
`MeasureTheory.Lp.toTemperedDistributionCLM` · `Mathlib.Analysis.Distribution.TemperedDistribution`

`Lp.toTemperedDistributionCLM F μ p : Lp F p μ →L[ℂ] 𝓢'(E, F)` needs `[μ.HasTemperateGrowth]` and `[Fact (1 ≤ p)]`, and `toTemperedDistribution_apply` gives the value `∫ x, g x • f x ∂μ`. The definition pairs `f` with `g.toLp (1 - p⁻¹)⁻¹ μ` by `ContinuousLinearMap.lpPairing`, the pairing of Hölder with the conjugate exponent. Mathlib proves the injectivity, `ker_toTemperedDistributionCLM_eq_bot`, for every locally finite `μ` on a finite-dimensional space, with the form of the fundamental lemma for a general measure.

<?decl MeasureTheory.Lp.toTemperedDistributionCLM?>
<?decl MeasureTheory.Lp.toTemperedDistribution_apply?>
<?decl MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot?>
<?decl ContinuousLinearMap.lpPairing?>
:::

**Definition (Multiplication by a function of temperate growth).** Let $h : E \to \mathbb{C}$ have temperate growth and let $T$ be a tempered distribution. The product $hT$ is the tempered distribution $(hT)(g) = T(hg)$.

The definition extends the product of functions: for $f \in L^p$, $(hT_f)(g) = \int h g f = T_{hf}(g)$ whenever $hf \in L^p$. It is well defined, because $g \mapsto hg$ is a continuous linear map of the Schwartz space (Section 2, Exercise 3), and $T$ composed with it is continuous. First properties: $T \mapsto hT$ is a continuous linear map of the tempered distributions, since for each $g$ the map $T \mapsto T(hg)$ is an evaluation; for a constant $c$, $cT$ is the scalar multiple; and $h_2(h_1T) = (h_1h_2)T$, since $(h_2(h_1T))(g) = T(h_1h_2g)$.

::: mathlib
`TemperedDistribution.smulLeftCLM` · `Mathlib.Analysis.Distribution.TemperedDistribution`

`smulLeftCLM F h : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F)` composes with `SchwartzMap.smulLeftCLM ℂ h`, and `smulLeftCLM_apply_apply` states `smulLeftCLM F h f g = f (SchwartzMap.smulLeftCLM ℂ h g)`. If `h` does not have temperate growth, `SchwartzMap.smulLeftCLM` is `0`, so the product is `0`. The rules are `smulLeftCLM_const` and `smulLeftCLM_smulLeftCLM_apply`, and `Lp.toTemperedDistribution_smul_eq` is the link with the product of functions.

<?decl TemperedDistribution.smulLeftCLM?>
<?decl TemperedDistribution.smulLeftCLM_apply_apply?>
<?decl TemperedDistribution.smulLeftCLM_const?>
<?decl TemperedDistribution.smulLeftCLM_smulLeftCLM_apply?>
<?decl MeasureTheory.Lp.toTemperedDistribution_smul_eq?>
:::

**Theorem (Derivatives of tempered distributions).** Let $m \in E$, and for a tempered distribution $T$ put $(\partial_m T)(g) = T(-\partial_m g)$. Then $\partial_m T$ is a tempered distribution, and $T \mapsto \partial_m T$ is a continuous linear map. It is additive in $m$. For a Schwartz function $f$ and the Lebesgue measure, $\partial_m T_f = T_{\partial_m f}$.

*Proof.* Step 1: $g \mapsto \partial_m g$ is continuous on $\mathcal{S}(E, \mathbb{C})$. Here $\partial_m g(x) = Dg(x)(m)$, so $\|D^n\partial_m g(x)\| \le \|m\|\,\|D^{n+1}g(x)\|$ and $p_{k,n}(\partial_m g) \le \|m\|\,p_{k,n+1}(g)$, by the theorem on differentiation of Section 2. So $\partial_m T = T \circ (-\partial_m)$ is continuous.

Step 2: the map $T \mapsto \partial_m T$ is linear, and for each $g$ the map $T \mapsto T(-\partial_m g)$ is an evaluation, so it is continuous for the topology of pointwise convergence. Additivity in $m$: $\partial_{m + m'}g = \partial_m g + \partial_{m'}g$, since $Dg(x)$ is linear.

Step 3: integration by parts. Put $u = gf$, a Schwartz function. For every $t$, $\int u(x + tm)\,dx = \int u(x)\,dx$ by translation invariance. By the mean value theorem, $\big\|\frac{u(x + tm) - u(x)}{t}\big\| \le \sup_{|s| \le 1}\|\partial_m u(x + sm)\|$ for $0 < |t| \le 1$. From $1 + \|x\| \le (1 + \|x + sm\|)(1 + \|m\|)$ and the bound of the lemma of Section 2 for $\partial_m u$, this is at most a constant times $(1 + \|x\|)^{-(d+1)}$, which is integrable. Dominated convergence gives $\int\partial_m u = \frac{d}{dt}\int u(x + tm)\,dx = 0$. With $\partial_m u = (\partial_m g)f + g\,\partial_m f$,
$$(\partial_m T_f)(g) = -\int(\partial_m g)f = \int g\,\partial_m f = T_{\partial_m f}(g). \qquad\square$$

::: mathlib
`TemperedDistribution.instLineDeriv` · `Mathlib.Analysis.Distribution.TemperedDistribution`

The instance `LineDeriv E 𝓢'(E, F) 𝓢'(E, F)` gives the notation `∂_{m} f`, defined by composition with `-lineDerivOpCLM ℂ 𝓢(E, ℂ) m`. The rule is `lineDerivOp_apply_apply`: `∂_{m} f g = f (-∂_{m} g)`. The instances `LineDerivAdd`, `LineDerivSMul` and `ContinuousLineDeriv` record linearity and continuity, and `lineDerivOp_toTemperedDistributionCLM_eq` is the last claim, for any additive Haar measure.

<?decl TemperedDistribution.instLineDeriv?>
<?decl TemperedDistribution.instLineDerivAdd?>
<?decl TemperedDistribution.instContinuousLineDeriv?>
<?decl TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq?>
:::

**Definition (Fourier multiplier and Sobolev space).** For $\sigma$ of temperate growth, the Fourier multiplier with symbol $\sigma$ is $T \mapsto \mathcal{F}^{-1}(\sigma\,\mathcal{F}T)$. The Bessel potential $J^s$ is the multiplier with $\sigma(\xi) = (1 + \|\xi\|^2)^{s/2}$. A tempered distribution $T$ lies in the Sobolev space $H^{s,p}$ if $J^sT$ is an element of $L^p$.

By part (c), $\partial_m$ is the multiplier with symbol $2\pi i\langle\xi, m\rangle$, and the Laplacian is the multiplier with symbol $-4\pi^2\|\xi\|^2$. Here the Laplacian is $\Delta T = \sum_i \partial_{e_i}\partial_{e_i}T$ for an orthonormal basis $(e_i)$ of $E$, and Mathlib writes it with the notation class `Laplacian`. Section 7 of this chapter proves the two formulas as Fourier multipliers.

**Proposition (Derivatives in $H^s$).** If $T \in H^{s,2}$ then $\partial_m T \in H^{s-1,2}$.

*Proof.* By Plancherel, $T \in H^{s,2}$ means that $(1 + \|\xi\|^2)^{s/2}\mathcal{F}T$ is an element of $L^2$. The transform of $\partial_m T$ is $2\pi i\langle\xi, m\rangle\mathcal{F}T$, and
$$\big|(1 + \|\xi\|^2)^{(s-1)/2}\,2\pi i\langle\xi, m\rangle\big| \le 2\pi\|m\|(1 + \|\xi\|^2)^{s/2},$$
since $|\langle\xi, m\rangle| \le \|m\|(1 + \|\xi\|^2)^{1/2}$. So $(1 + \|\xi\|^2)^{(s-1)/2}\mathcal{F}(\partial_m T)$ is in $L^2$ too. $\square$

::: mathlib
`TemperedDistribution.MemSobolev` · `Mathlib.Analysis.Distribution.Sobolev`

Section 6 of this chapter treats `MemSobolev` in full. `MemSobolev s p f` states that some `f' : Lp F p` has `𝓕⁻ ((1 + ‖x‖ ^ 2) ^ (s / 2) • 𝓕 f) = f'`, with the operator `besselPotential E F s`. For `p = 2` the form with the transform is `memSobolev_iff_exists_smulLeftCLM_fourier`, and the proposition is `MemSobolev.lineDerivOp`. The multiplier is `TemperedDistribution.fourierMultiplierCLM F g`, and `laplacian_eq_fourierMultiplierCLM` is `Δ f = -(2π)² • fourierMultiplierCLM F (‖x‖²) f`.

<?decl TemperedDistribution.MemSobolev?>
<?decl TemperedDistribution.besselPotential?>
<?decl TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier?>
<?decl TemperedDistribution.MemSobolev.lineDerivOp?>
<?decl TemperedDistribution.fourierMultiplierCLM?>
<?decl TemperedDistribution.laplacian_eq_fourierMultiplierCLM?>
<?decl Laplacian?>
:::

### Examples

**Example (The Heaviside function).** Let $H = \mathbf{1}_{[0, \infty)}$ on $\mathbb{R}$. It is locally integrable, and for a test function $\varphi$,
$$(T_H)'(\varphi) = -\int_0^\infty\varphi'(x)\,dx = \varphi(0) - \lim_{x \to \infty}\varphi(x) = \varphi(0).$$
So $(T_H)' = \delta_0$. The classical derivative is $0$ almost everywhere, and $T_0 = 0 \ne \delta_0$: the weak derivative sees the jump.

**Example (The sign function).** Let $s(x) = 1$ for $x \ge 0$ and $s(x) = -1$ for $x < 0$, an element of $L^\infty(\mathbb{R})$. By the theorem on $L^p$ functions, $T_s$ is a tempered distribution. For a Schwartz $g$,
$$(T_s)'(g) = -\int_0^\infty g' + \int_{-\infty}^0 g' = g(0) + g(0) = 2g(0),$$
since $g(x) \to 0$ as $|x| \to \infty$. So $(T_s)' = 2\delta_0$.

**Example (Products with the variable).** Let $h(x) = x$ on $\mathbb{R}$, which has temperate growth, and $T_1$ the constant $1 \in L^\infty$. Then $(hT_1)(g) = \int x g(x)\,dx$, so $hT_1$ is the distribution of the function $x$. Its derivative is $T_1$: $(hT_1)'(g) = -\int x g'(x)\,dx = \int g$, by integration by parts. For the Dirac mass, $(h\delta_0)(g) = 0\cdot g(0) = 0$, so $x\delta_0 = 0$ also in the tempered sense, while $\delta_0 \ne 0$.

**Example (The transform of a constant).** By part (b), $\mathcal{F}\delta_0 = 1$. Apply the same argument to $\mathcal{F}^{-1}$: $\mathcal{F}^{-1}\delta_0 = 1$, so $\mathcal{F}1 = \delta_0$ by the inversion theorem on $\mathcal{S}$. More generally $\mathcal{F}(e^{2\pi i\langle x, a\rangle}) = \delta_a$.

### The library around it

The two kinds of distributions use different scalars: a distribution acts on real test functions, a tempered distribution acts on complex Schwartz functions. The derivative and the support are defined for both. The index of this edition has no declaration for the Schwartz kernel theorem, for the structure theorem of distributions with compact support, for the convolution of distributions, or for the Sobolev embedding theorem.

Common errors of a learner:

- Forgetting the minus sign in the derivative of a distribution.
- Using `Distribution.ofFun` with a function that is not locally integrable. The result is `0`, not an error.
- Taking the Bessel potential to be $(1 - \Delta)^{s/2}$. With the convention of Mathlib it is $(1 - (2\pi)^{-2}\Delta)^{s/2}$.

### Exercises

1. (A) Show that $\delta_a' (\varphi) = -\varphi'(a)$, and that the support of $\delta_a'$ is $\{a\}$.
2. (A) Show that $x\,\delta_0 = 0$ as a distribution, where $(x T)(\varphi) = T(x\varphi)$.
3. (A) Compute the derivative of $T_f$ for $f(x) = \max(x, 0)$.
4. (B) Compute $\mathcal{F}(\partial_m\delta_0)$ and $\mathcal{F}(x_m)$ as tempered distributions.
5. (B) Show that $T_f \in H^{0,2}$ if and only if $f \in L^2$. Hint: Plancherel and the injectivity of $L^2 \to \mathcal{S}'$.
6. (C) Show that $\mathbf{1}_{[-1/2, 1/2]}$ lies in $H^{s,2}(\mathbb{R})$ for every $s < 1/2$ and not for $s = 1/2$. Hint: use the transform $\frac{\sin\pi\xi}{\pi\xi}$ of Section 1.
7. (A) Let $h$ have temperate growth. Show that $h\delta_a = h(a)\delta_a$.
8. (A) Show the Leibniz rule $\partial_m(hT) = (\partial_m h)T + h\,\partial_m T$ for $h$ of temperate growth.
9. (B) Let $f_j(x) = \sin(jx)$ in $L^\infty(\mathbb{R})$. Show that $T_{f_j} \to 0$ as tempered distributions, while $\|f_j\|_\infty = 1$. So the injective continuous map $L^\infty \to \mathcal{S}'$ does not have a continuous inverse on its range. Hint: the Riemann-Lebesgue lemma.

### Notes and history

Sobolev introduced generalised functions and generalised derivatives in the 1930s in his work on partial differential equations. Laurent Schwartz built the general theory of distributions in the late 1940s and published *Théorie des distributions* in 1950 and 1951. He received the Fields Medal in 1950 for this work.

### Reference

<?reference?>
