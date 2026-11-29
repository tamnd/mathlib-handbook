---
title: Moments and generating functions
kind: theory
modules:
  - Mathlib.Probability.Moments.Basic
  - Mathlib.Probability.Moments.IntegrableExpMul
  - Mathlib.Probability.Moments.MGFAnalytic
  - Mathlib.Probability.Moments.ComplexMGF
  - Mathlib.Probability.Moments.SubGaussian
  - Mathlib.Probability.Moments.Tilted
explains:
  E3: [ProbabilityTheory.moment, ProbabilityTheory.mgf, ProbabilityTheory.measure_ge_le_exp_mul_mgf, ProbabilityTheory.iIndepFun.mgf_sum, ProbabilityTheory.HasSubgaussianMGF, ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun, MeasureTheory.Measure.ext_of_complexMGF_eq, ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero]
  E2: [ProbabilityTheory.centralMoment, ProbabilityTheory.centralMoment_two_eq_variance, ProbabilityTheory.cgf, ProbabilityTheory.IndepFun.mgf_add, ProbabilityTheory.measure_ge_le_exp_cgf, ProbabilityTheory.mgf_pos, ProbabilityTheory.integrableExpSet, ProbabilityTheory.analyticOn_mgf, ProbabilityTheory.iteratedDeriv_mgf, ProbabilityTheory.iteratedDeriv_mgf_zero, ProbabilityTheory.deriv_mgf_zero, ProbabilityTheory.complexMGF, ProbabilityTheory.HasSubgaussianMGF.measure_ge_le, ProbabilityTheory.integral_tilted_mul_self, ProbabilityTheory.variance_tilted_mul]
  E1: auto
lower:
  ProbabilityTheory.analyticOn_mgf: "the real form of analyticOn_complexMGF and the analyticity step of the theorem on moments, proved by the same power series"
  ProbabilityTheory.iteratedDeriv_mgf: "the derivatives of mgf at an interior point, of which iteratedDeriv_mgf_zero is the case of the point 0"
  ProbabilityTheory.complexMGF: "the extension of mgf to a vertical strip of the complex plane, a tool for the proof of ext_of_complexMGF_eq"
  ProbabilityTheory.integral_tilted_mul_self: "the mean of the tilted law, the first step of the proof of hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero"
  ProbabilityTheory.variance_tilted_mul: "the variance of the tilted law, the key step of the proof of hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero"
families: []
requires: [V03, V13, V15, V18, V20.C01, V20.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Moments and generating functions

### Overview

The moments $E[X^n]$ of a variable give more information about its law than the mean and the variance. The moment generating function $M_X(t) = E[e^{tX}]$ collects all the moments into one function: where it is finite near $0$, it is analytic and its derivatives at $0$ are the moments. It also converts sums of independent variables into products. With Markov's inequality applied to $e^{tX}$, it gives the Chernoff bound, an exponential bound on the tail of a sum, much stronger than the bound of Chebyshev. This section defines the moments and the generating function, proves the Chernoff bound and Hoeffding's inequality, and applies them to coin tosses.

### Definitions

**Definition (Moments).** Let $X$ be a real variable and $n \in \mathbb{N}$. The *moment of order $n$* is $E[X^n]$, and the *central moment of order $n$* is $E[(X - E[X])^n]$, when they exist. The central moment of order $2$ is the variance.

::: mathlib
`ProbabilityTheory.moment` · `Mathlib.Probability.Moments.Basic`

`moment X p μ = μ[X ^ p]` for `p : ℕ`, and `centralMoment X p μ = μ[(X - fun _ ↦ μ[X]) ^ p]`. Both are Bochner integrals with the junk value `0`. `centralMoment_two_eq_variance` connects them to Section 2.

<?decl ProbabilityTheory.moment?>
:::

**Definition (Moment generating function).** The *moment generating function* of $X$ is $M_X(t) = E[e^{tX}]$ for $t \in \mathbb{R}$. It is a number in $(0, \infty]$, and the set $D_X = \{t : E[e^{tX}] < \infty\}$ is an interval that contains $0$, by the convexity of $t \mapsto e^{tx}$. The *cumulant generating function* is $K_X(t) = \log M_X(t)$.

::: mathlib
`ProbabilityTheory.mgf` · `Mathlib.Probability.Moments.Basic`

`mgf X μ t = μ[fun ω ↦ rexp (t * X ω)]`, a real number. Where `exp (t * X)` is not integrable it has the junk value `0`, so `mgf_pos` needs the integrability. `cgf X μ t = log (mgf X μ t)`. The interval $D_X$ is `integrableExpSet X μ` in `Mathlib.Probability.Moments.IntegrableExpMul`, which also proves that each moment is finite when $0$ is in the interior of this set.

<?decl ProbabilityTheory.mgf?>
:::

**Definition (Complex generating function).** For $z \in \mathbb{C}$, the *complex generating function* of $X$ is $E[e^{zX}]$. Since $|e^{zX}| = e^{(\operatorname{Re} z) X}$, it is defined when $\operatorname{Re} z \in D_X$. On the imaginary axis $z = is$, it is the characteristic function $E[e^{isX}]$ of Chapter 4.

In Mathlib this is `complexMGF X μ z = μ[fun ω ↦ cexp (z * X ω)]`, with the junk value `0` where `exp (z.re * X)` is not integrable. `complexMGF_mul_I` identifies it on the imaginary axis with `charFun (μ.map X)`.

### Theorems and proofs

**Theorem (Moments from the generating function).** Let $0$ be in the interior of $D_X$. Then all the moments of $X$ are finite, $M_X$ is analytic on the interior of $D_X$, and
$$M_X^{(n)}(0) = E[X^n], \qquad M_X(t) = \sum_{n \ge 0} \frac{E[X^n]}{n!} t^n \text{ near } 0.$$

*Proof.* Take $\delta > 0$ with $\pm\delta \in D_X$. Then $e^{\delta |x|} \le e^{\delta x} + e^{-\delta x}$, so $E[e^{\delta|X|}] < \infty$, and $|x|^n \le n!\,\delta^{-n} e^{\delta|x|}$ gives $E|X|^n < \infty$. For $|t| < \delta$, the series $e^{tX} = \sum_n t^n X^n / n!$ has the dominating function $\sum_n |t|^n |X|^n / n! = e^{|t||X|} \le e^{\delta|X|}$, which is integrable. The dominated convergence theorem of Volume 18 exchanges the sum and the expectation, so $M_X$ is the sum of a power series near $0$, with coefficients $E[X^n]/n!$. The same argument at each interior point gives the analyticity. $\square$

::: mathlib
`ProbabilityTheory.iteratedDeriv_mgf_zero` · `Mathlib.Probability.Moments.MGFAnalytic`

For `0 ∈ interior (integrableExpSet X μ)`: `iteratedDeriv n (mgf X μ) 0 = μ[X ^ n]`. The case `n = 1` is `deriv_mgf_zero`. At an interior point `t`, `iteratedDeriv_mgf` gives `μ[X ^ n * exp (t * X)]`, and `analyticOn_mgf` gives the analyticity on the interior.

<?decl ProbabilityTheory.iteratedDeriv_mgf_zero?>
:::

**Corollary.** Let $t$ be in the interior of $D_X$. Then $M_X$ is analytic at $t$ and $M_X^{(n)}(t) = E[X^n e^{tX}]$ for each $n$.

*Proof.* Take $\delta > 0$ with $t \pm \delta \in D_X$. For $|s| < \delta$, the series $e^{(t + s)X} = \sum_n s^n X^n e^{tX}/n!$ has the dominating function $e^{tX}e^{\delta|X|} \le e^{(t + \delta)X} + e^{(t - \delta)X}$, which is integrable. Dominated convergence gives $M_X(t + s) = \sum_n s^n E[X^n e^{tX}]/n!$, a power series in $s$. Its coefficients are $M_X^{(n)}(t)/n!$. $\square$

These are `analyticOn_mgf` and `iteratedDeriv_mgf`.

**Theorem (Generating function of a sum).** Let $X_1, \ldots, X_n$ be independent. Then $M_{X_1 + \cdots + X_n}(t) = M_{X_1}(t) \cdots M_{X_n}(t)$ for all $t$, in $[0, \infty]$.

*Proof.* $e^{t(X_1 + \cdots + X_n)} = e^{tX_1} \cdots e^{tX_n}$. The variables $e^{tX_i}$ are nonnegative and independent, because they are functions of independent variables. The product theorem for nonnegative variables of Section 1 gives the result. $\square$

So the cumulant generating function of a sum of independent variables is the sum of the cumulant generating functions.

::: mathlib
`ProbabilityTheory.iIndepFun.mgf_sum` · `Mathlib.Probability.Moments.Basic`

For `iIndepFun X μ` with measurable `X i` and a finset `s`: `mgf (∑ i ∈ s, X i) μ t = ∏ i ∈ s, mgf (X i) μ t`. Because of the junk value, the statement is true even where some factor is infinite. The two variable form is `IndepFun.mgf_add`, and the sum of cumulants is `iIndepFun.cgf_sum`.

<?decl ProbabilityTheory.iIndepFun.mgf_sum?>
:::

**Theorem (The complex generating function determines the law).** Let $X$ and $Y$ be real variables, possibly on two probability spaces, with $E[e^{zX}] = E[e^{zY}]$ for all $z \in \mathbb{C}$. Then $X$ and $Y$ have the same law.

::: mathlib
`MeasureTheory.Measure.ext_of_complexMGF_eq` · `Mathlib.Probability.Moments.ComplexMGF`

For finite measures `μ`, `μ'` and a.e. measurable `X`, `Y`: `complexMGF X μ = complexMGF Y μ' → μ.map X = μ'.map Y`. The hypothesis is an equality of functions on all of `ℂ`, junk values included, but the proof uses only the imaginary axis.

<?decl MeasureTheory.Measure.ext_of_complexMGF_eq?>
:::

*Proof.* Let $\mu_X$ and $\mu_Y$ be the laws of $X$ and $Y$, two probability measures on $\mathbb{R}$. Fix $s \in \mathbb{R}$. The variable $e^{isX}$ has modulus $1$, so it is integrable. The change of variables formula for the image measure gives
$$E[e^{isX}] = \int_{\mathbb{R}} e^{isx}\, d\mu_X(x) = \varphi_{\mu_X}(s),$$
the characteristic function of $\mu_X$. The same holds for $Y$. The hypothesis at $z = is$ gives $\varphi_{\mu_X}(s) = \varphi_{\mu_Y}(s)$. This holds for each real $s$, so the two laws have the same characteristic function. Two finite measures on $\mathbb{R}$ with the same characteristic function are equal, by the uniqueness theorem of Volume 18, Chapter 13, Section 4. So $\mu_X = \mu_Y$. $\square$

The proof uses only the values on the imaginary axis, so the theorem is the uniqueness of characteristic functions in another form. Its use is the next step: on the strip $\{\operatorname{Re} z \in D_X\}$ the complex generating function is analytic, so its values on a real interval fix it. Section 4 proves with this step that real generating functions that are finite and equal near $0$ determine the law.

**Theorem (Chernoff bound).** For each real $a$ and each $t \ge 0$ with $M_X(t) < \infty$,
$$P(X \ge a) \le e^{-ta} M_X(t), \qquad \text{so} \qquad P(X \ge a) \le \exp\Big(-\sup_{t \ge 0}\big(ta - K_X(t)\big)\Big).$$

*Proof.* The function $x \mapsto e^{tx}$ is nondecreasing for $t \ge 0$, so $\{X \ge a\} \subseteq \{e^{tX} \ge e^{ta}\}$. Markov's inequality gives $P(e^{tX} \ge e^{ta}) \le E[e^{tX}]/e^{ta}$. The second form takes the infimum over $t$. $\square$

::: mathlib
`ProbabilityTheory.measure_ge_le_exp_mul_mgf` · `Mathlib.Probability.Moments.Basic`

For a finite measure, `0 ≤ t` and integrable `exp (t * X)`: `μ.real {ω | ε ≤ X ω} ≤ exp (-t * ε) * mgf X μ t`. The form with the cumulant is `measure_ge_le_exp_cgf`, and the lower tail is `measure_le_le_exp_mul_mgf`.

<?decl ProbabilityTheory.measure_ge_le_exp_mul_mgf?>
:::

**Definition (Sub-Gaussian variable).** A real variable $X$ is *sub-Gaussian with parameter $c \ge 0$* if $E[e^{tX}] \le e^{ct^2/2}$ for all real $t$. A Gaussian variable with mean $0$ and variance $c$ has equality.

::: mathlib
`ProbabilityTheory.HasSubgaussianMGF` · `Mathlib.Probability.Moments.SubGaussian`

`HasSubgaussianMGF X c μ` for `c : ℝ≥0` is a structure: `exp (t * X)` is integrable for all `t`, and `mgf X μ t ≤ exp (c * t ^ 2 / 2)`. The tail bound for one variable is `HasSubgaussianMGF.measure_ge_le`. The file also has a form for kernels and a conditional form for martingale differences, the Azuma-Hoeffding inequality. Section 4 presents them.

<?decl ProbabilityTheory.HasSubgaussianMGF?>
:::

**Lemma (The tilted law).** Let $t$ be in the interior of $D_X$, and let $Q_t$ be the measure with density $e^{tX}/M_X(t)$ with respect to $P$. Then $Q_t$ is a probability measure, $E_{Q_t}[X] = K_X'(t)$ and $\operatorname{Var}_{Q_t}(X) = K_X''(t)$.

*Proof.* $Q_t(\Omega) = E[e^{tX}]/M_X(t) = 1$. By the corollary on derivatives, $M_X'(t) = E[Xe^{tX}]$ and $M_X''(t) = E[X^2 e^{tX}]$, both finite. So $E_{Q_t}[X] = M_X'(t)/M_X(t) = K_X'(t)$ and $E_{Q_t}[X^2] = M_X''(t)/M_X(t)$. Differentiate $K_X' = M_X'/M_X$: $K_X'' = M_X''/M_X - (M_X'/M_X)^2 = E_{Q_t}[X^2] - (E_{Q_t}[X])^2$, which is $\operatorname{Var}_{Q_t}(X)$ by rule 1 of Section 2. $\square$

In Mathlib, $Q_t$ is `μ.tilted (fun ω ↦ t * X ω)`. The two formulas are `integral_tilted_mul_self` and `variance_tilted_mul`.

**Theorem (Hoeffding's lemma).** Let $a \le X \le b$ a.s. and $E[X] = 0$. Then $X$ is sub-Gaussian with parameter $(b - a)^2/4$:
$$E[e^{tX}] \le \exp\Big(\frac{(b - a)^2 t^2}{8}\Big) \qquad \text{for all } t \in \mathbb{R}.$$

::: mathlib
`ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero` · `Mathlib.Probability.Moments.SubGaussian`

For a probability measure, a.e. measurable `X` with `∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b` and `μ[X] = 0`: `HasSubgaussianMGF X ((‖b - a‖₊ / 2) ^ 2) μ`. The proof follows the text, with `variance_tilted_mul` and the Taylor step `exists_cgf_eq_iteratedDeriv_two_cgf_mul`.

<?decl ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero?>
:::

*Proof.* The variable $X$ is bounded, so $e^{tX} \le e^{|t|\max(|a|, |b|)}$ is integrable for each $t$. So $D_X = \mathbb{R}$, and this is the first condition of the definition. By the corollary on derivatives, $M_X$ is infinitely differentiable on $\mathbb{R}$, and $M_X > 0$, so $K = \log M_X$ is infinitely differentiable. Now $K(0) = \log 1 = 0$ and $K'(0) = E_{Q_0}[X] = E[X] = 0$ by the lemma, since $Q_0 = P$. Fix $t \in \mathbb{R}$. The measure $Q_t$ has a density with respect to $P$, so the event $\{a \le X \le b\}$ of $P$-probability $1$ also has $Q_t$-probability $1$. The theorem on bounded variables of Section 2, applied under $Q_t$, and the lemma give $K''(t) = \operatorname{Var}_{Q_t}(X) \le (b - a)^2/4$. Taylor's formula with the Lagrange remainder gives $u$ between $0$ and $t$ with
$$K(t) = K(0) + K'(0)t + \frac{K''(u)}{2}t^2 = \frac{K''(u)}{2}t^2 \le \frac{(b - a)^2}{8}t^2.$$
Apply the exponential: $E[e^{tX}] = e^{K(t)} \le e^{(b - a)^2 t^2/8}$. $\square$

**Theorem (Hoeffding's inequality).** If $X_1, \ldots, X_n$ are independent and $X_i$ is sub-Gaussian with parameter $c_i$, then for $\varepsilon \ge 0$
$$P(X_1 + \cdots + X_n \ge \varepsilon) \le \exp\Big(-\frac{\varepsilon^2}{2(c_1 + \cdots + c_n)}\Big).$$

*Proof.* By the product theorem, $E[e^{t \sum X_i}] = \prod_i E[e^{tX_i}] \le e^{t^2 \sum_i c_i/2}$. The Chernoff bound gives $P(\sum X_i \ge \varepsilon) \le \exp(-t\varepsilon + t^2 C/2)$ with $C = \sum c_i$. Take $t = \varepsilon/C$. $\square$

With Hoeffding's lemma, the theorem applies to independent variables $X_i$ with $a_i \le X_i \le b_i$ and mean $0$, with $c_i = (b_i - a_i)^2/4$.

::: mathlib
`ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun` · `Mathlib.Probability.Moments.SubGaussian`

For `iIndepFun X μ`, `HasSubgaussianMGF (X i) (c i) μ` for `i ∈ s` and `0 ≤ ε`: `μ.real {ω | ε ≤ ∑ i ∈ s, X i ω} ≤ exp (-ε ^ 2 / (2 * ∑ i ∈ s, c i))`. This is Hoeffding's inequality.

<?decl ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun?>
:::

### Examples

**Example (A Chernoff bound for coin tosses).** Toss a fair coin $n$ times and let $S_n$ be the number of heads. Put $X_i = \mathbf{1}_{\{\text{heads at } i\}} - 1/2$, with values in $[-1/2, 1/2]$ and mean $0$. By Hoeffding's lemma, $X_i$ is sub-Gaussian with parameter $1/4$. Hoeffding's inequality with $\varepsilon = an$ gives
$$P(S_n \ge (1/2 + a)n) \le \exp\Big(-\frac{a^2 n^2}{2 \cdot n/4}\Big) = e^{-2a^2 n}.$$
For $n = 1000$ and $a = 0.1$, the probability of at least $600$ heads is at most $e^{-20} \approx 2.1 \times 10^{-9}$. Chebyshev with $\operatorname{Var}(S_n) = 250$ gives only $P(|S_n - 500| \ge 100) \le 250/10^4 = 0.025$.

**Example (Rademacher variables).** Let $P(X = 1) = P(X = -1) = 1/2$. Then $M_X(t) = \cosh t$, and Hoeffding's lemma with $a = -1$, $b = 1$ gives $\cosh t \le e^{t^2/2}$. A direct check: $\cosh t = \sum_k t^{2k}/(2k)!$ and $e^{t^2/2} = \sum_k t^{2k}/(2^k k!)$, and $(2k)! \ge 2^k k!$. Here $\operatorname{Var}(X) = 1$ equals the parameter, so the parameter cannot be smaller: the bound $e^{ct^2/2} = 1 + ct^2/2 + O(t^4)$ against $M_X(t) = 1 + t^2/2 + O(t^4)$ forces $c \ge 1$.

**Example (Generating functions of the binomial law).** For $P(X = 1) = p$ and $P(X = 0) = 1 - p$, $M_X(t) = 1 - p + pe^t$. So the binomial variable $S_n$ of Section 2 has $M_{S_n}(t) = (1 - p + pe^t)^n$. Then $M_{S_n}'(0) = np$ and $M_{S_n}''(0) = n(n-1)p^2 + np$, so $E[S_n^2] - (E S_n)^2 = np(1 - p)$, as in Section 2. The same computation for complex $z$ is the binomial theorem: $E[e^{zS_n}] = \sum_k \binom{n}{k} p^k (1 - p)^{n - k} e^{zk} = (1 - p + pe^z)^n$ for all $z \in \mathbb{C}$. Then $E[e^{z(n - S_n)}] = e^{zn}(1 - p + pe^{-z})^n = (p + (1 - p)e^z)^n$. This is the complex generating function of the binomial law with parameters $n$ and $1 - p$, so by the theorem $n - S_n$ has this law.

**Counterexample (Moments do not determine the law).** Let $X$ be lognormal: $X = e^Z$ with $Z$ standard Gaussian. Then $E[X^n] = e^{n^2/2}$ for all $n$, but $E[e^{tX}] = \infty$ for each $t > 0$, so the theorem on the generating function does not apply. The variable $Y$ with density $f(x)(1 + \sin(2\pi \log x))$, where $f$ is the density of $X$, has the same moments as $X$ and a different law. This example is due to Heyde (1963).

### The library around it

`Mathlib.Probability.Moments.Basic` has the definitions and the elementary rules: `mgf_const_add`, `mgf_const_mul`, `mgf_neg`, the law form `mgf_map`, and the sums `iIndepFun.mgf_sum` and `mgf_sum_of_identDistrib` for i.i.d. variables. `Mathlib.Probability.Moments.IntegrableExpMul` proves the integrability of $|X|^p e^{tX}$ on the interior of `integrableExpSet`. `Mathlib.Probability.Moments.MGFAnalytic` has the derivatives and the analyticity, and `Mathlib.Probability.Moments.ComplexMGF` the complex extension and the uniqueness theorem. `Mathlib.Probability.Moments.SubGaussian` develops the sub-Gaussian bounds, for measures and for kernels, with conditional versions for martingales. Section 4 presents the complex function on its strip and the forms for kernels.

Common errors of a learner:

- `mgf X μ t` is a real number with the junk value `0`, not a value in `ℝ≥0∞`. A proof that uses `mgf X μ t > 0` needs the integrability of `exp (t * X)`.
- The analyticity of `mgf` holds on `interior (integrableExpSet X μ)`, which may be empty except for the point `0`; then no derivative at `0` exists.
- `HasSubgaussianMGF X c μ` has `c : ℝ≥0`, the variance parameter, not the standard deviation.

The names of this section at the second depth:

- `complexMGF`: the function $z \mapsto E[e^{zX}]$ on $\mathbb{C}$, with the junk value `0` outside the strip.
- `analyticOn_mgf`: `mgf X μ` is analytic on `interior (integrableExpSet X μ)`.
- `iteratedDeriv_mgf`: the derivative of order `n` of `mgf X μ` at an interior point `t` is `μ[X ^ n * exp (t * X)]`.
- `integral_tilted_mul_self`: the mean of `X` under the tilted measure is `deriv (cgf X μ) t`.
- `variance_tilted_mul`: the variance of `X` under the tilted measure is `iteratedDeriv 2 (cgf X μ) t`.

### Exercises

1. (A) Compute $M_X$ for $X$ uniform on $\{1, \ldots, 6\}$ and for $X$ uniform on $[0, 1]$.
2. (A) Show that $M_{aX + b}(t) = e^{bt} M_X(at)$.
3. (A) Let $X$ be Poisson with parameter $\lambda$ (Chapter 4). Show that $M_X(t) = \exp(\lambda(e^t - 1))$ and deduce $E[X] = \operatorname{Var}(X) = \lambda$.
4. (B) Show that $K_X''(0) = \operatorname{Var}(X)$ when $0$ is interior to $D_X$.
5. (B) Show that $D_X = \{0\}$ for the Cauchy law with density $1/(\pi(1 + x^2))$.
6. (B) Let $S_n$ be binomial with parameters $n, 1/2$. Use the Chernoff bound with the optimal $t$ to show $P(S_n \ge (1/2 + a) n) \le e^{-n I(a)}$, where $I(a) = (1/2 + a)\log(1 + 2a) + (1/2 - a)\log(1 - 2a)$, and compare $I(a)$ with $2a^2$.
7. (B) Let $X_1, \ldots, X_n$ be independent with $|X_i| \le 1$ and mean $0$. Show that $P(|X_1 + \cdots + X_n| \ge \varepsilon) \le 2e^{-\varepsilon^2/(2n)}$.
8. (C) Show that $D_X$ is an interval and that $\log M_X$ is convex on it, with Hölder's inequality.
9. (B) Let $X$ be a real variable with $E[e^{zX}] = E[e^{-zX}]$ for all $z \in \mathbb{C}$. Show that $X$ and $-X$ have the same law.
10. (B) Let $a \le X \le b$ a.s. with $E[X] = m$. Show that $E[e^{t(X - m)}] \le e^{(b - a)^2 t^2/8}$ for all real $t$.
11. (C) Let $X$ be sub-Gaussian with parameter $c$. Show that $E[X] = 0$ and $\operatorname{Var}(X) \le c$. Deduce that the factor $1/4$ in the parameter $(b - a)^2/4$ of Hoeffding's lemma cannot be replaced by a smaller one.

### Notes and history

Laplace used generating functions systematically in his *Théorie analytique des probabilités* of 1812. Chernoff published his bound in 1952 in a paper on tests of hypotheses, and Hoeffding his inequality for bounded variables in 1963. The example of a law that its moments do not determine is due to Stieltjes for related densities, and the form with the lognormal law is due to Heyde (1963).

### Reference

<?reference?>
