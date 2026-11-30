---
title: The layer cake formula and the mean value theorem for integrals
kind: theory
modules:
  - Mathlib.MeasureTheory.Integral.Layercake
  - Mathlib.MeasureTheory.Integral.MeanValue
  - Mathlib.MeasureTheory.Integral.PeakFunction
explains:
  E3: [MeasureTheory.lintegral_eq_lintegral_meas_le, exists_eq_const_mul_setIntegral_of_nonneg]
  E2: [MeasureTheory.lintegral_eq_lintegral_meas_lt, MeasureTheory.Integrable.integral_eq_integral_meas_lt, MeasureTheory.lintegral_comp_eq_lintegral_meas_lt_mul, exists_eq_const_mul_setIntegral_of_ae_nonneg, tendsto_setIntegral_peak_smul_of_integrableOn_of_tendsto, tendsto_integral_comp_smul_smul_of_integrable]
  E1: auto
lower:
  MeasureTheory.lintegral_eq_lintegral_meas_lt: "the form of the layer cake formula MeasureTheory.lintegral_eq_lintegral_meas_le with strict inequality, a step of its proof"
  MeasureTheory.Integrable.integral_eq_integral_meas_lt: "the form of MeasureTheory.lintegral_eq_lintegral_meas_lt for the Bochner integral of an integrable function"
  MeasureTheory.lintegral_comp_eq_lintegral_meas_lt_mul: "the weighted form of MeasureTheory.lintegral_eq_lintegral_meas_lt, a variant of MeasureTheory.lintegral_comp_eq_lintegral_meas_le_mul with strict inequality"
  exists_eq_const_mul_setIntegral_of_ae_nonneg: "a variant of exists_eq_const_mul_setIntegral_of_nonneg with the weight nonnegative only almost everywhere"
  tendsto_setIntegral_peak_smul_of_integrableOn_of_tendsto: "the general peak function lemma behind tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn"
  tendsto_integral_comp_smul_smul_of_integrable: "an application of the peak function lemma tendsto_integral_peak_smul_of_integrable_of_tendsto to the rescaled functions of one function"
families: []
requires: [V13, V15, V18.C02, V18.C03, V18.C04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The layer cake formula and the mean value theorem for integrals

### Overview

This section proves two classical formulas about the integral of a real function. The layer cake formula computes the integral of a nonnegative function from the measures of its upper level sets:
$$\int_X f \, d\mu = \int_0^\infty \mu(\{f \ge t\}) \, dt.$$
The name describes the proof: the region under the graph of $f$ is a stack of thin layers $\{f \ge t\} \times [t, t + dt]$. The formula turns a question about a function into a question about sets, and it is the standard tool for estimates of $L^p$ norms by the distribution function $t \mapsto \mu(\{f > t\})$.

The mean value theorem for integrals says that a continuous function on a connected set takes its weighted mean value: $\int_s f g \, d\mu = f(c) \int_s g \, d\mu$ for some $c \in s$ when $g \ge 0$. It comes from the intermediate value theorem. The section ends with peak functions, families $\varphi_i \ge 0$ whose mass concentrates at one point. They give the limit $\int \varphi_i g \, d\mu \to g(x_0)$, which is the base of approximate identities and of the method of Laplace.

Section 8 of this chapter lists the modules with the rest of their API. The proofs here use only the integral of Chapter 4 and the Bochner integral of Section 2.

### Definitions

For a measure $\mu$ on $X$ and a function $f : X \to \mathbb{R}$, the *distribution function* of $f$ is $t \mapsto \mu(\{f > t\})$ for $t > 0$. It is a decreasing function with values in $[0, \infty]$. A decreasing function on $(0, \infty)$ is Borel measurable, because the set where it exceeds a value is an interval. So $\int_0^\infty \mu(\{f > t\}) \, dt$ is a lower integral in the sense of Chapter 4 for the Lebesgue measure on $(0, \infty)$. The same holds for $t \mapsto \mu(\{f \ge t\})$.

Throughout, $\lambda$ is the Lebesgue measure, and $\int_0^\infty h(t) \, dt$ means the integral of $h$ over $(0, \infty)$ with respect to $\lambda$.

### Theorems and proofs

**Theorem 1 (Layer cake formula).** Let $f : X \to \mathbb{R}$ be almost everywhere measurable, with $f \ge 0$ almost everywhere. Then
$$\int_X f \, d\mu = \int_0^\infty \mu(\{f \ge t\}) \, dt = \int_0^\infty \mu(\{f > t\}) \, dt,$$
as values in $[0, \infty]$.

The proof first treats simple functions and the strict level sets $\{f > t\}$, because these sets increase in the right way along an increasing sequence of functions. Then it compares the two distribution functions.

*Proof.* Step 1: change on a null set. Let $\tilde f \ge 0$ be measurable with $\tilde f = f$ outside a null set $N$. For each $t$, the sets $\{f > t\}$ and $\{\tilde f > t\}$ differ only inside $N$, so they have the same measure. The same holds for $\{f \ge t\}$, and $\int f \, d\mu = \int \tilde f \, d\mu$. So it suffices to prove the theorem for $\tilde f$, and from now on $f \ge 0$ is measurable.

Step 2: simple functions. Let $f = \sum_{i=1}^k a_i \mathbf{1}_{A_i}$ with disjoint measurable sets $A_i$ and values $a_i > 0$. For $t > 0$, $\{f > t\}$ is the union of the $A_i$ with $a_i > t$. So
$$\mu(\{f > t\}) = \sum_{i=1}^k \mu(A_i) \mathbf{1}_{(0, a_i)}(t).$$
The integral over $(0, \infty)$ of the right side is $\sum_i \mu(A_i) a_i = \int f \, d\mu$, by additivity of the lower integral in Chapter 4.

Step 3: the strict formula. Choose simple functions $0 \le \varphi_n \uparrow f$ (Chapter 4, Section 1). Fix $t > 0$. If $f(x) > t$, then $\varphi_n(x) > t$ for large $n$, and $\varphi_n \le f$. So the sets $\{\varphi_n > t\}$ increase with the union $\{f > t\}$, and continuity from below (Chapter 2) gives $\mu(\{\varphi_n > t\}) \uparrow \mu(\{f > t\})$. The monotone convergence theorem of Chapter 4, Section 2, applied twice, gives
$$\int f \, d\mu = \lim_n \int \varphi_n \, d\mu = \lim_n \int_0^\infty \mu(\{\varphi_n > t\}) \, dt = \int_0^\infty \mu(\{f > t\}) \, dt.$$

Step 4: the two distribution functions. Put $F(t) = \mu(\{f > t\})$ and $G(t) = \mu(\{f \ge t\})$. For $0 < s < t$, $\{f > t\} \subseteq \{f \ge t\} \subseteq \{f > s\}$, so $F(t) \le G(t) \le F(s)$. Let $a$ be the supremum of the $t$ with $F(t) = \infty$, or $a = 0$ if there is none. For $t < a$, $F(t) = \infty$, so $G(t) = \infty$. On $(a, \infty)$ the function $F$ is finite and decreasing, so it has at most countably many points of discontinuity (Volume 15). At a point $t > a$ of continuity, $G(t) \le \lim_{s \uparrow t} F(s) = F(t) \le G(t)$. So $F = G$ outside a countable set, which is $\lambda$-null, and the two integrals agree. $\square$

::: mathlib
`MeasureTheory.lintegral_eq_lintegral_meas_le` · `Mathlib.MeasureTheory.Integral.Layercake`

For `0 ≤ᵐ[μ] f` and `AEMeasurable f μ`: `∫⁻ ω, ENNReal.ofReal (f ω) ∂μ = ∫⁻ t in Set.Ioi 0, μ {a | t ≤ f a}`. Both sides are lower integrals with values in `ENNReal`, so the formula holds also when both sides are infinite. Step 4 is `MeasureTheory.countable_meas_le_ne_meas_lt`, which needs no hypothesis on the function.

<?decl MeasureTheory.lintegral_eq_lintegral_meas_le?>
:::

The strict form and its variants follow from the proof.

**Corollary 2 (Strict and Bochner forms).** Let $f$ be as in Theorem 1. (a) $\int_X f \, d\mu = \int_0^\infty \mu(\{f > t\}) \, dt$. (b) If $f$ is integrable, then $\mu(\{f > t\}) < \infty$ for all $t > 0$, and the Bochner integral of $f$ is the Bochner integral over $(0, \infty)$ of the real function $t \mapsto \mu(\{f > t\})$.

*Proof.* (a) is Step 3 of the proof, after Step 1. (b) The Markov inequality gives $t \, \mu(\{f > t\}) \le \int f \, d\mu < \infty$. By Section 2, the Bochner integral of a nonnegative integrable function is the lower integral of the function, read as a real number. Apply this on both sides of (a): both lower integrals are finite. $\square$

**Proposition 3 (Weighted form).** Let $f$ be as in Theorem 1, and let $g \ge 0$ almost everywhere on $(0, \infty)$, integrable on each interval $(0, t)$. Put $\Phi(x) = \int_0^x g(t) \, dt$ for $x \ge 0$. Then
$$\int_X \Phi(f(\omega)) \, d\mu(\omega) = \int_0^\infty \mu(\{f > t\}) \, g(t) \, dt.$$

*Proof idea.* Write $\Phi(f(\omega)) = \int_0^\infty \mathbf{1}_{\{t < f(\omega)\}} \, g(t) \, dt$ and exchange the two integrals by the theorem of Tonelli of Chapter 6, Section 2. The set $\{(\omega, t) : t < f(\omega)\}$ is measurable for the product σ-algebra. The case $g = 1$ is Corollary 2 (a). $\square$

::: mathlib
`MeasureTheory.lintegral_eq_lintegral_meas_lt` · `Mathlib.MeasureTheory.Integral.Layercake`

Corollary 2 (a) is `MeasureTheory.lintegral_eq_lintegral_meas_lt`, with the same hypotheses as Theorem 1. Part (b) is `MeasureTheory.Integrable.integral_eq_integral_meas_lt`: `∫ ω, f ω ∂μ = ∫ t in Set.Ioi 0, μ.real {a | t < f a}`, where `μ.real` is the measure read as a real number. Proposition 3 is `MeasureTheory.lintegral_comp_eq_lintegral_meas_lt_mul`, with $\Phi(f(\omega))$ written as the interval integral `∫ t in 0..f ω, g t`. The form with $\{f \ge t\}$ is `MeasureTheory.lintegral_comp_eq_lintegral_meas_le_mul`.

<?decl MeasureTheory.lintegral_eq_lintegral_meas_lt?>
<?decl MeasureTheory.Integrable.integral_eq_integral_meas_lt?>
<?decl MeasureTheory.lintegral_comp_eq_lintegral_meas_lt_mul?>
:::

The second classical formula is the mean value theorem. It needs a connected set: Volume 13 shows that a continuous image of a connected set is connected, and that the connected subsets of $\mathbb{R}$ are the intervals.

**Theorem 4 (Mean value theorem for integrals).** Let $X$ be a topological space with a measure $\mu$, and $s \subseteq X$ a measurable, connected and nonempty set. Let $f : X \to \mathbb{R}$ be continuous on $s$, and $g : X \to \mathbb{R}$ with $g \ge 0$ on $s$. Let $g$ and $f g$ be integrable on $s$. Then there is $c \in s$ with
$$\int_s f g \, d\mu = f(c) \int_s g \, d\mu.$$

*Proof.* Suppose first that $\int_s g \, d\mu = 0$. Since $g \ge 0$ on $s$, $g = 0$ almost everywhere on $s$ (Section 2). Then $f g = 0$ almost everywhere on $s$, so both sides are $0$ for every $c \in s$.

Now let $\int_s g \, d\mu > 0$ and put $q = \int_s f g \, d\mu / \int_s g \, d\mu$. The set $I = f(s)$ is connected, so it is an interval. Suppose that $q \notin I$. Then either $f > q$ on all of $s$ or $f < q$ on all of $s$. In the first case, $(f - q) g \ge 0$ on $s$, and
$$\int_s (f - q) g \, d\mu = \int_s f g \, d\mu - q \int_s g \, d\mu = 0.$$
So $(f - q) g = 0$ almost everywhere on $s$. Since $f - q > 0$ on $s$, this gives $g = 0$ almost everywhere on $s$, and $\int_s g \, d\mu = 0$, a contradiction. The second case is the same with $q - f$. Thus $q \in I$, so $q = f(c)$ for some $c \in s$. $\square$

The hypothesis $g \ge 0$ is needed: with $s = [-1, 1]$, $f(x) = x$ and $g(x) = x$, the left side is $\frac23$ and the right side is $f(c) \cdot 0 = 0$. Connectedness is needed too (Counterexample below).

::: mathlib
`exists_eq_const_mul_setIntegral_of_nonneg` · `Mathlib.MeasureTheory.Integral.MeanValue`

The hypotheses are `IsConnected s`, which includes that `s` is nonempty, `MeasurableSet s`, `ContinuousOn f s`, `IntegrableOn g s μ`, `IntegrableOn (fun x ↦ f x * g x) s μ` and `∀ x ∈ s, 0 ≤ g x`. The variant `exists_eq_const_mul_setIntegral_of_ae_nonneg` asks `0 ≤ g` only for almost every point of `s`. The proof above works without change, because it uses $g \ge 0$ only almost everywhere. With $g = 1$, the theorem gives `MeasureTheory.exists_eq_setAverage`.

<?decl exists_eq_const_mul_setIntegral_of_nonneg?>
<?decl exists_eq_const_mul_setIntegral_of_ae_nonneg?>
:::

The last results concern families of weights that concentrate their mass at one point.

**Proposition 5 (Peak functions).** Let $X$ be a topological space with a Borel measure $\mu$, $s$ a measurable set, $x_0$ a point, and $t \subseteq s$ a measurable neighbourhood of $x_0$ within $s$ with $\mu(t) < \infty$. Let $\varphi_i \ge 0$ on $s$ along a filter, with $\int_t \varphi_i \, d\mu \to 1$, and $\varphi_i \to 0$ uniformly on $s \setminus u$ for each open $u \ni x_0$. Let $g$ be integrable on $s$ with $g(x) \to a$ as $x \to x_0$ in $s$. Then $\int_s \varphi_i g \, d\mu \to a$.

*Proof idea.* Fix $\varepsilon > 0$ and an open $u \ni x_0$ with $\|g - a\| \le \varepsilon$ on $u \cap s$. On $u \cap t$ the integral $\int \varphi_i (g - a) \, d\mu$ is at most $\varepsilon \int_t \varphi_i \, d\mu$. On $s \setminus u$, the uniform bound $\varphi_i \le \delta$ gives $\|\int \varphi_i g\| \le \delta \int_s \|g\|$, and $\int_{t \setminus u} \varphi_i \, d\mu \le \delta \mu(t)$. Combine these with $\int_t \varphi_i \to 1$. $\square$

**Proposition 6 (Rescaled functions).** Let $F$ be a real vector space of dimension $d$ with an additive Haar measure $\mu$, and let $\varphi \ge 0$ with $\int \varphi \, d\mu = 1$ and $\|x\|^d \varphi(x) \to 0$ as $\|x\| \to \infty$. For $g$ integrable and continuous at $0$,
$$\int_F c^d \varphi(c x) \, g(x) \, d\mu(x) \to g(0) \quad (c \to \infty).$$

*Proof idea.* The change of variables $x \mapsto c x$ shows that $\varphi_c(x) = c^d \varphi(cx)$ has integral $1$. For $\|x\| \ge \delta$, $\varphi_c(x) = \|cx\|^d \varphi(cx) / \|x\|^d \le \delta^{-d} \sup_{\|y\| \ge c \delta} \|y\|^d \varphi(y)$, which tends to $0$. So the $\varphi_c$ are peak functions at $0$, and the form of Proposition 5 on the whole space applies. $\square$

::: mathlib
`tendsto_setIntegral_peak_smul_of_integrableOn_of_tendsto` · `Mathlib.MeasureTheory.Integral.PeakFunction`

Proposition 5, with `t ∈ 𝓝[s] x₀`, `μ t ≠ ⊤`, `∀ᶠ i in l, AEStronglyMeasurable (φ i) (μ.restrict s)` and `Tendsto g (𝓝[s] x₀) (𝓝 a)`. The form on the whole space is `tendsto_integral_peak_smul_of_integrable_of_tendsto`. Proposition 6 is `tendsto_integral_comp_smul_smul_of_integrable`, for `[FiniteDimensional ℝ F]` and `[μ.IsAddHaarMeasure]`, with the power `Module.finrank ℝ F` and the decay at infinity along `Bornology.cobounded F`. Section 8 describes the main application, `tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn`.

<?decl tendsto_setIntegral_peak_smul_of_integrableOn_of_tendsto?>
<?decl tendsto_integral_comp_smul_smul_of_integrable?>
:::

### Examples

**Example (A linear function).** Let $\mu = \lambda$ on $[0, 1]$ and $f(x) = x$. For $0 < t \le 1$, $\{f \ge t\} = [t, 1]$ has measure $1 - t$, and for $t > 1$ it is empty. Theorem 1 gives $\int_0^1 x \, dx = \int_0^1 (1 - t) \, dt = \frac12$.

**Example (The Cauchy density).** Let $\mu = \lambda$ on $\mathbb{R}$ and $f(x) = 1/(1 + x^2)$. For $0 < t \le 1$, $f(x) \ge t$ means $x^2 \le 1/t - 1$, so $\lambda(\{f \ge t\}) = 2 \sqrt{(1 - t)/t}$. For $t > 1$ the set is empty. The substitution $t = \cos^2 \theta$ gives $\int_0^1 2 \sqrt{(1 - t)/t} \, dt = \int_0^{\pi/2} 4 \sin^2 \theta \, d\theta = \pi$. Theorem 1 gives $\int_{\mathbb{R}} \frac{dx}{1 + x^2} = \pi$, the value of the arctangent computation.

**Example (L^p norms).** With $g(t) = p t^{p-1}$ and $p > 0$, $\Phi(x) = x^p$, and Proposition 3 gives $\int |f|^p \, d\mu = \int_0^\infty p t^{p-1} \mu(\{|f| > t\}) \, dt$. For $\mu(\{|f| > t\}) \le C t^{-q}$ with $q > p$ and $\mu(X) < \infty$, the right side is finite, so $f$ has a finite integral of $|f|^p$.

**Example (A weighted mean).** Let $s = [0, 1]$, $f(x) = x$ and $g(x) = x$ with $\lambda$. Then $\int_0^1 x^2 \, dx = \frac13$ and $\int_0^1 x \, dx = \frac12$, so Theorem 4 gives $c = \frac23$, which lies in $[0, 1]$.

**Counterexample (A disconnected set).** Let $s = [0, 1] \cup [2, 3]$, $g = 1$, and $f = 0$ on $[0, 1]$, $f = 1$ on $[2, 3]$. Then $f$ is continuous on $s$, $\int_s f \, d\lambda = 1$ and $\int_s g \, d\lambda = 2$. The mean value $\frac12$ is not a value of $f$ on $s$.

**Example (The heat kernel).** Let $\varphi(x) = (2\pi)^{-1/2} e^{-x^2/2}$ on $\mathbb{R}$, so $d = 1$ and $|x| \varphi(x) \to 0$. Proposition 6 gives $\int c \varphi(cx) g(x) \, dx \to g(0)$ for integrable $g$ continuous at $0$. With $c = t^{-1/2}$, this is the convergence of the heat kernel to the Dirac measure as $t \to 0$.

### The library around it

Section 8 of this chapter lists the files with their other results: averages, the mean value theorem for the average, and the powers $c^n$ of a function with a unique maximum as peak functions. The general weighted layer cake formula with $\{f \ge t\}$, `MeasureTheory.lintegral_comp_eq_lintegral_meas_le_mul`, is also there. Chapter 7 uses the layer cake formula with $g(t) = p t^{p-1}$ for the spaces $L^p$.

Common errors of a learner:

- Forgetting the hypothesis $f \ge 0$ almost everywhere. For $f = -1$ on a probability space, $\int f = -1$, but every level set $\{f \ge t\}$ with $t > 0$ is empty.
- Applying the mean value theorem to a sign-changing weight. The weight must be nonnegative.
- Expecting Proposition 5 for a $g$ that is only integrable. It needs the limit $a$ of $g$ at $x_0$.

### Exercises

1. (A) Use Theorem 1 to compute $\int_0^\infty e^{-x} \, dx$ from $\lambda(\{e^{-x} \ge t\})$, $0 < t \le 1$.
2. (A) Let $f = \mathbf{1}_A$. Show that Theorem 1 gives $\int f \, d\mu = \mu(A)$.
3. (B) Let $\mu$ be a probability measure and $f \ge 0$. Show that $\int f \, d\mu = \sum_{n \ge 0} \mu(\{f > n\})$ fails in general, and that $\sum_{n \ge 1} \mu(\{f \ge n\}) \le \int f \, d\mu \le \sum_{n \ge 0} \mu(\{f > n\})$. Hint: Theorem 1 and monotonicity on each $[n, n+1]$.
4. (B) Show that the Markov inequality $t \mu(\{f \ge t\}) \le \int f \, d\mu$ follows from Theorem 1.
5. (B) Let $f$ be continuous on $[a, b]$. Show that $\int_a^b f(x) e^{x} \, dx = f(c) (e^b - e^a)$ for some $c \in [a, b]$.
6. (B) Let $f, g$ be as in Theorem 4 and $\int_s g \, d\mu > 0$. Show that $\inf_s f \le \int_s f g \, d\mu / \int_s g \, d\mu \le \sup_s f$ without the connectedness of $s$.
7. (C) Let $c$ be continuous on $[0, 1]$ with a unique maximum at $x_0 \in (0, 1)$ and $c(x_0) > 0$. Show that $\varphi_n = c^n / \int_0^1 c^n$ satisfies the hypotheses of Proposition 5 with $s = [0, 1]$.

### Notes and history

The layer cake formula is also called the Cavalieri principle for integrals, from the picture of the region under the graph as a stack of slices. The mean value theorem for integrals is also called the first mean value theorem of integral calculus. In Mathlib, the layer cake file has Kalle Kytölä as author, the mean value file has Louis (Yiyang) Liu, and the peak function file has Sébastien Gouëzel.

### Reference

<?reference?>
