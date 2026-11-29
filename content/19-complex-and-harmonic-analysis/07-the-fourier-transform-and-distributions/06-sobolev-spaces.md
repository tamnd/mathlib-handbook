---
title: Sobolev spaces
kind: theory
modules:
  - Mathlib.Analysis.Distribution.Sobolev
explains:
  E3: [TemperedDistribution.MemSobolev]
  E2: [SchwartzMap.memSobolev, TemperedDistribution.MemSobolev.fourierMultiplierCLM_of_bounded, TemperedDistribution.MemSobolev.laplacian]
  E1: auto
lower:
  SchwartzMap.memSobolev: "the first example of TemperedDistribution.MemSobolev, from the stability of the Schwartz space under SchwartzMap.fourierMultiplierCLM"
  TemperedDistribution.MemSobolev.fourierMultiplierCLM_of_bounded: "the tool behind TemperedDistribution.MemSobolev.mono and TemperedDistribution.MemSobolev.laplacian, a direct use of TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier"
  TemperedDistribution.MemSobolev.laplacian: "a case of TemperedDistribution.MemSobolev.fourierMultiplierCLM_of_bounded for the symbol of the Laplacian, as TemperedDistribution.MemSobolev.lineDerivOp is for a first derivative"
families: []
requires: [V16.C06, V17.C07, V18.C05, V18.C07, V19.C06]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Sobolev spaces

### Overview

A function is smooth when its Fourier transform decays fast. Section 2 makes this precise for the Schwartz space: a derivative turns into a product with $2\pi i\langle\xi, m\rangle$ on the side of the transform. A Sobolev space turns the idea into a scale of spaces. A tempered distribution $T$ has order $s$ in $L^2$ when $(1 + \|\xi\|^2)^{s/2}\mathcal{F}T$ is an element of $L^2$. The real number $s$ counts derivatives. It can be negative, and it need not be an integer.

Section 4 introduced the Fourier multipliers and the Bessel potential, and proved that a derivative lowers the order by $1$. This section gives the full definition, for all $1 \le p \le \infty$, and its first properties. The main tool is one theorem: a Fourier multiplier with a bounded symbol preserves the order. The other results follow from it. Each Schwartz function is in every Sobolev space, the spaces decrease as $s$ increases, and the Laplacian lowers the order by $2$. The last result is the main step of the Sobolev embedding: for $s > d/2$, the transform of an element of $H^{s,2}$ is integrable, so the element is a continuous function.

As in the other sections, $E$ is a real inner product space of finite dimension $d$ with its Lebesgue measure, and $F$ is a complex Banach space. For the results with $p = 2$, $F$ is a complex Hilbert space. Write $w_s(\xi) = (1 + \|\xi\|^2)^{s/2}$ for $s \in \mathbb{R}$.

### Definitions

**Definition (Bessel potential).** For $s \in \mathbb{R}$, the Bessel potential $J^s$ is the Fourier multiplier of Section 4 with the symbol $w_s$: $J^sT = \mathcal{F}^{-1}(w_s\,\mathcal{F}T)$ for a tempered distribution $T$.

The symbol $w_s$ is smooth and of temperate growth, so $J^s$ is a continuous linear map of the tempered distributions. Since $\mathcal{F}\mathcal{F}^{-1} = \mathrm{id}$ on tempered distributions, the composite of the multipliers with symbols $\sigma_1$ and $\sigma_2$ is the multiplier with symbol $\sigma_1\sigma_2$. Since $w_0 = 1$ and $w_s w_{s'} = w_{s + s'}$, this rule gives $J^0 = \mathrm{id}$ and $J^{s'}J^s = J^{s + s'}$. So $J^s$ is invertible, with inverse $J^{-s}$. On the side of the transform, $\mathcal{F}(J^sT) = w_s\,\mathcal{F}T$. For an integer $k \ge 0$, the Laplacian has the symbol $-4\pi^2\|\xi\|^2$, so $J^{2k} = (1 - (2\pi)^{-2}\Delta)^k$.

::: mathlib
`TemperedDistribution.besselPotential` · `Mathlib.Analysis.Distribution.Sobolev`

`besselPotential E F s` is `fourierMultiplierCLM F (fun x ↦ ((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ))`. The rules are `besselPotential_zero` and `besselPotential_besselPotential_apply`, and `fourier_besselPotential_eq_smulLeftCLM_fourier_apply` is the rule for the transform. Section 4 lists the definition.

<?decl TemperedDistribution.besselPotential_zero?>
<?decl TemperedDistribution.besselPotential_besselPotential_apply?>
<?decl TemperedDistribution.fourier_besselPotential_eq_smulLeftCLM_fourier_apply?>
:::

**Definition (Sobolev space).** Let $s \in \mathbb{R}$ and $1 \le p \le \infty$. A tempered distribution $T$ lies in the Sobolev space $H^{s,p}(E, F)$ if $J^sT = T_u$ for some $u \in L^p(E, F)$, where $T_u$ is the tempered distribution $g \mapsto \int g\,u$ of Section 4.

The definition measures smoothness by the action of $J^s$, which is a derivative of order $s$ in the sense of the transform. It works for every real $s$ and for distributions that are not functions. The first properties follow from the definition and the rules for $J^s$.

(a) $H^{s,p}$ is a complex vector subspace of the tempered distributions, since $J^s$ and $u \mapsto T_u$ are linear.

(b) $H^{0,p}$ is the image of $L^p$, since $J^0 = \mathrm{id}$. So $H^{0,p} = L^p$, by the injectivity of $u \mapsto T_u$ of Section 4.

(c) For all $r, s$: $J^rT \in H^{s,p}$ if and only if $T \in H^{r + s,p}$, since $J^sJ^r = J^{r + s}$. In particular $J^r$ maps $H^{r + s,p}$ onto $H^{s,p}$.

::: mathlib
`TemperedDistribution.MemSobolev` · `Mathlib.Analysis.Distribution.Sobolev`

`MemSobolev s p f` is `∃ f' : Lp F p volume, besselPotential E F s f = f'`, with the coercion `Lp.toTemperedDistribution` and the class `[Fact (1 ≤ p)]`. The properties are `MemSobolev.add`, `MemSobolev.smul`, `memSobolev_zero_iff` and `memSobolev_besselPotential_iff`. The bundled space with its norm is `BesselPotentialSpace`.

<?decl TemperedDistribution.MemSobolev?>
<?decl TemperedDistribution.MemSobolev.add?>
<?decl TemperedDistribution.MemSobolev.smul?>
<?decl TemperedDistribution.memSobolev_zero_iff?>
<?decl TemperedDistribution.memSobolev_besselPotential_iff?>
<?decl BesselPotentialSpace?>
:::

### Theorems and proofs

The case $p = 2$ has a form on the side of the transform. It turns each question on $H^{s,2}$ into a question on $L^2$.

**Theorem (Sobolev spaces of order 2).** A tempered distribution $T$ lies in $H^{s,2}$ if and only if $w_s\,\mathcal{F}T = T_v$ for some $v \in L^2$.

*Proof.* Suppose $J^sT = T_u$ with $u \in L^2$. Apply $\mathcal{F}$. The left side becomes $w_s\,\mathcal{F}T$. By the corollary after Plancherel's theorem in Section 3, the right side becomes $T_{\mathcal{F}u}$, and $\mathcal{F}u \in L^2$. So $v = \mathcal{F}u$ works. Conversely, suppose $w_s\,\mathcal{F}T = T_v$ with $v \in L^2$. Then $J^sT = \mathcal{F}^{-1}(w_s\,\mathcal{F}T) = \mathcal{F}^{-1}T_v$. The same corollary for $\mathcal{F}^{-1}$ gives $\mathcal{F}^{-1}T_v = T_{\mathcal{F}^{-1}v}$, with $\mathcal{F}^{-1}v \in L^2$. $\square$

::: mathlib
`TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier` · `Mathlib.Analysis.Distribution.Sobolev`

The product $w_s\,\mathcal{F}T$ is `smulLeftCLM F (fun x ↦ ((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ)) (𝓕 f)`. The proof uses `Lp.fourier_toTemperedDistribution_eq` and `Lp.fourierInv_toTemperedDistribution_eq`. The case $s = 0$ is `memSobolev_zero_iff_exists_fourier`.

<?decl TemperedDistribution.memSobolev_zero_iff_exists_fourier?>
<?decl MeasureTheory.Lp.fourierInv_toTemperedDistribution_eq?>
:::

**Proposition (Schwartz functions).** Let $f \in \mathcal{S}(E, F)$. Then $T_f \in H^{s,p}$ for every $s \in \mathbb{R}$ and every $1 \le p \le \infty$.

*Proof.* The symbol $w_s$ has temperate growth. By Section 2, $g = \mathcal{F}^{-1}(w_s\,\mathcal{F}f)$ is a Schwartz function. By part (a) of the theorem on the transform of tempered distributions in Section 4, $\mathcal{F}T_f = T_{\mathcal{F}f}$, and the same holds for $\mathcal{F}^{-1}$. The product of Section 4 gives $w_s\,T_{\mathcal{F}f} = T_{w_s\mathcal{F}f}$. So $J^sT_f = T_g$. Step 1 of the theorem on $L^p$ functions in Section 4 shows that $g \in L^p$. $\square$

::: mathlib
`SchwartzMap.memSobolev` · `Mathlib.Analysis.Distribution.Sobolev`

`MemSobolev s p (f : 𝓢'(E, F))` for `f : 𝓢(E, F)`. The proof takes `(SchwartzMap.fourierMultiplierCLM F _ f).toLp p` as the element of $L^p$, with `fourierMultiplierCLM_toTemperedDistributionCLM_eq` and `Lp.toTemperedDistribution_toLp_eq`.

<?decl SchwartzMap.memSobolev?>
<?decl SchwartzMap.fourierMultiplierCLM?>
<?decl TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq?>
<?decl MeasureTheory.Lp.toTemperedDistribution_toLp_eq?>
:::

**Theorem (Bounded multipliers).** Let $T \in H^{s,2}$, and let $g : E \to \mathbb{C}$ have temperate growth with $|g(\xi)| \le C$ for all $\xi$. Then the multiplier $\mathcal{F}^{-1}(g\,\mathcal{F}T)$ lies in $H^{s,2}$.

*Proof.* By the theorem on order 2, $w_s\,\mathcal{F}T = T_v$ with $v \in L^2$. Put $S = \mathcal{F}^{-1}(g\,\mathcal{F}T)$, so $\mathcal{F}S = g\,\mathcal{F}T$. The rule $h_2(h_1T) = (h_1h_2)T$ of Section 4 gives $w_s\,\mathcal{F}S = g\,(w_s\,\mathcal{F}T) = g\,T_v$. For a Schwartz $\varphi$, $(g\,T_v)(\varphi) = \int g\varphi\,v = T_{gv}(\varphi)$. Here $gv$ is measurable and $|gv| \le C|v|$, so $gv \in L^2$. The theorem on order 2 gives $S \in H^{s,2}$. $\square$

::: mathlib
`TemperedDistribution.MemSobolev.fourierMultiplierCLM_of_bounded` · `Mathlib.Analysis.Distribution.Sobolev`

The hypotheses are `MemSobolev s 2 f`, `g.HasTemperateGrowth` and `∃ C, ∀ x, ‖g x‖ ≤ C`, and the result is `MemSobolev s 2 (fourierMultiplierCLM F g f)`. The proof makes $g$ an element of $L^\infty$ and uses `Lp.toTemperedDistribution_smul_eq` for the product $g\,T_v = T_{gv}$.

<?decl TemperedDistribution.MemSobolev.fourierMultiplierCLM_of_bounded?>
<?decl MeasureTheory.Lp.toTemperedDistribution_smul_eq?>
:::

**Corollary (The spaces decrease).** If $s' \le s$, then $H^{s,2} \subseteq H^{s',2}$.

*Proof.* Let $T \in H^{s,2}$. The symbol $w_{s' - s}$ has temperate growth, and $0 < w_{s' - s} \le 1$ since $s' - s \le 0$. By the theorem, $J^{s' - s}T \in H^{s,2}$. By property (c) of the definition, $T \in H^{s',2}$. $\square$

**Proposition (The Laplacian).** If $T \in H^{s,2}$, then $\Delta T \in H^{s - 2,2}$.

*Proof.* By property (c), it is sufficient to show $J^{-2}\Delta T \in H^{s,2}$. The Laplacian is the multiplier with symbol $-4\pi^2\|\xi\|^2$ (Section 4). By the rule for the product of two multipliers, $J^{-2}\Delta T = -4\pi^2\,\mathcal{F}^{-1}(\sigma\,\mathcal{F}T)$ with
$$\sigma(\xi) = \frac{\|\xi\|^2}{1 + \|\xi\|^2}.$$
The symbol $\sigma$ has temperate growth and $0 \le \sigma \le 1$. The theorem on bounded multipliers and property (a) give the result. $\square$

::: mathlib
`TemperedDistribution.MemSobolev.laplacian` · `Mathlib.Analysis.Distribution.Sobolev`

`MemSobolev s 2 f → MemSobolev (s - 2) 2 (Δ f)`. The computation of $J^{-2}\Delta$ is `besselPotential_neg_two_laplacian_eq`, and `MemSobolev.mono` is the corollary. The same method gives `MemSobolev.lineDerivOp` of Section 4 with `besselPotential_neg_one_lineDerivOp_eq`.

<?decl TemperedDistribution.MemSobolev.laplacian?>
<?decl TemperedDistribution.besselPotential_neg_two_laplacian_eq?>
<?decl TemperedDistribution.MemSobolev.mono?>
<?decl TemperedDistribution.besselPotential_neg_one_lineDerivOp_eq?>
:::

**Proposition (Integrable transform).** Let $s > d/2$ and $T \in H^{s,2}$. Then $\mathcal{F}T = T_u$ for some $u \in L^1$.

*Proof.* By the theorem on order 2, $w_s\,\mathcal{F}T = T_v$ with $v \in L^2$. Then $\mathcal{F}T = w_{-s}\,(w_s\,\mathcal{F}T) = w_{-s}\,T_v = T_u$ with $u = w_{-s}v$, as in the proof of the theorem on bounded multipliers. The function $w_{-s}^2 = (1 + \|\xi\|^2)^{-s}$ is integrable on $E$ since $2s > d$, by integration in polar coordinates. So $w_{-s} \in L^2$, and the Cauchy-Schwarz inequality gives $\int|u| \le \|w_{-s}\|_2\|v\|_2 < \infty$. $\square$

For such $T$, the multiplication formula of Section 1 gives $T = \mathcal{F}^{-1}T_u = T_{\mathcal{F}^{-1}u}$, and $\mathcal{F}^{-1}u$ is bounded and continuous by Section 1. So each element of $H^{s,2}$ with $s > d/2$ is a bounded continuous function. This is the Sobolev embedding theorem for $p = 2$.

::: mathlib
`TemperedDistribution.MemSobolev.fourier_memL1` · `Mathlib.Analysis.Distribution.Sobolev`

The hypothesis $s > d/2$ is `Module.finrank ℝ E < 2 * s`, and the integral is `integrable_rpow_neg_one_add_norm_sq`. The index of this edition has no declaration for the last step to a continuous function.

<?decl TemperedDistribution.MemSobolev.fourier_memL1?>
<?decl integrable_rpow_neg_one_add_norm_sq?>
:::

### Examples

**Example (The Dirac mass).** On $E = \mathbb{R}$, $\delta_0 \in H^{s,2}$ if and only if $s < -1/2$. By Section 4, $\mathcal{F}\delta_0 = T_1$, so $w_s\,\mathcal{F}\delta_0 = T_{w_s}$. If $w_s \in L^2$, the theorem on order 2 gives $\delta_0 \in H^{s,2}$. Conversely, if $T_{w_s} = T_v$ with $v \in L^2$, then $v = w_s$ almost everywhere, by the fundamental lemma of Section 4, so $w_s \in L^2$. Now $w_s^2 = (1 + \xi^2)^s$. For $s \ge 0$ it is at least $1$, so it is not integrable. For $s < 0$ and $|\xi| \ge 1$,
$$2^s|\xi|^{2s} \le (1 + \xi^2)^s \le |\xi|^{2s},$$
and $\int_1^\infty\xi^{2s}\,d\xi < \infty$ if and only if $2s < -1$. So $\delta_0 \in H^{s,2}$ exactly for $s < -1/2$.

**Example (The two-sided exponential).** Let $f(x) = e^{-|x|}$ on $\mathbb{R}$. Section 1 found $\mathcal{F}f(\xi) = \frac{2}{1 + 4\pi^2\xi^2}$. Since $1 + \xi^2 \le 1 + 4\pi^2\xi^2 \le 4\pi^2(1 + \xi^2)$,
$$|w_s\,\mathcal{F}f|^2 = \frac{4(1 + \xi^2)^s}{(1 + 4\pi^2\xi^2)^2}$$
is between two constant multiples of $(1 + \xi^2)^{s - 2}$. By the computation of the first example, it is integrable if and only if $s - 2 < -1/2$. So $T_f \in H^{s,2}$ if and only if $s < 3/2$. In particular $f \in H^{1,2}$: its weak derivative $-\operatorname{sign}(x)e^{-|x|}$ is in $L^2$. The jump of this derivative at $0$ stops $f$ from reaching the order $3/2$.

**Example (A Gaussian and the Laplacian).** Let $\gamma(x) = e^{-\pi\|x\|^2}$ on $E$. It is a Schwartz function, so $T_\gamma \in H^{s,p}$ for all $s$ and $p$, by the proposition on Schwartz functions. The proposition on the Laplacian is then consistent: $\Delta\gamma(x) = (4\pi^2\|x\|^2 - 2\pi d)\gamma(x)$ is again a Schwartz function.

### The library around it

Mathlib defines $H^{s,p}$ for every $1 \le p \le \infty$, but all results beyond the vector space structure need $p = 2$, where the theorem on order 2 applies. The Bessel potential of Mathlib is $(1 - (2\pi)^{-2}\Delta)^{s/2}$, a consequence of the convention for $\mathcal{F}$. The spaces do not depend on this choice, since $1 + \|\xi\|^2$ and $1 + 4\pi^2\|\xi\|^2$ are bounded by constant multiples of each other.

- `TemperedDistribution.MemSobolev.mono`: the spaces decrease in $s$, for $p = 2$.
- `TemperedDistribution.MemSobolev.lineDerivOp`: a first derivative lowers the order by $1$.
- `TemperedDistribution.memSobolev_zero_iff`: the elements of order $0$ are the elements of $L^p$.

Common errors of a learner:

- Taking an element of $H^{s,p}$ to be a function. For $s < 0$ it is in general only a tempered distribution, as the Dirac mass shows.
- Using a result for $p = 2$ with another $p$. The theorem on bounded multipliers is false for general $p$ without more hypotheses on the symbol.

### Exercises

1. (A) Show that $\delta_a \in H^{s,2}(\mathbb{R})$ if and only if $s < -1/2$, for every $a \in \mathbb{R}$. Hint: compute $\mathcal{F}\delta_a$.
2. (A) Use the definition and the rules for $J^s$ to show that $T \in H^{s,p}$ implies $cT \in H^{s,p}$ and $J^{-s}T_u \in H^{s,p}$ for every $u \in L^p$.
3. (B) Show that the derivative $\delta_0'$ lies in $H^{s,2}(\mathbb{R})$ if and only if $s < -3/2$. Compare with the result of Section 4 that a derivative lowers the order by $1$.
4. (B) For $T \in H^{s,2}$, put $\|T\|_{s} = \|v\|_2$ with $v$ as in the theorem on order 2. Show that $J^s$ is an isometry from $H^{s,2}$ with this norm onto $L^2$, so $H^{s,2}$ is a Hilbert space.
5. (A) Let $a \in E$. Show that the multiplier with symbol $e^{-2\pi i\langle\xi, a\rangle}$ maps $H^{s,2}$ to $H^{s,2}$. Identify this multiplier.
6. (B) Let $t > 0$. Show that the multiplier with symbol $e^{-4\pi^2 t\|\xi\|^2}$ maps $H^{s,2}$ into $H^{r,2}$ for every $r \in \mathbb{R}$. Hint: apply the theorem on bounded multipliers to $w_{r - s}e^{-4\pi^2 t\|\xi\|^2}$.
7. (B) Show that $T \in H^{s,2}$ if and only if $T \in H^{s - 2,2}$ and $\Delta T \in H^{s - 2,2}$. Hint: $w_s = w_{s - 2}(1 + \|\xi\|^2)$.
8. (C) Let $s > 1/2$ and $T \in H^{s,2}(\mathbb{R})$. Show that $T = T_u$ for a bounded continuous function $u$ with $u(x) \to 0$ as $|x| \to \infty$. Hint: the proposition on the integrable transform, the inversion theorem and the Riemann-Lebesgue lemma.

### Notes and history

The spaces $H^{s,2}$ carry the name of Sobolev. The spaces $H^{s,p}$ are also called Bessel potential spaces: for $s > 0$ the kernel of $J^{-s}$ is given by a modified Bessel function of the second kind. For an integer $k \ge 0$ and $1 < p < \infty$, $H^{k,p}$ is the space of functions in $L^p$ with weak derivatives up to order $k$ in $L^p$. The proof needs the theory of singular integrals, and the index of this edition has no declaration for it. The textbooks of Taylor on partial differential equations and of McLean on elliptic systems treat these spaces with the Fourier transform, as this section does.

### Reference

<?reference?>
