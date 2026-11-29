---
title: The theorem of Fernique
kind: theory
modules:
  - Mathlib.Probability.Distributions.Fernique
  - Mathlib.Probability.Distributions.Gaussian.Fernique
explains:
  E3: [ProbabilityTheory.IsGaussian.exists_integrable_exp_sq, ProbabilityTheory.exists_integrable_exp_sq_of_map_rotation_eq_self]
  E2: [ProbabilityTheory.lintegral_exp_mul_sq_norm_le_of_map_rotation_eq_self]
  E1: auto
lower:
  ProbabilityTheory.lintegral_exp_mul_sq_norm_le_of_map_rotation_eq_self: "Lemma 3, a technical step of the proof of exists_integrable_exp_sq_of_map_rotation_eq_self"
families: []
requires: [V03, V13, V15, V18, V20.C01, V20.C02, V20.C03]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The theorem of Fernique

### Overview

A real Gaussian variable $Z$ with variance $v$ has very thin tails: $E[\exp(C Z^2)]$ is finite for each $C < 1/(2v)$. The theorem of Fernique says that the same is true for a Gaussian measure on a separable Banach space $E$: there is a constant $C > 0$ with $\int \exp(C \|x\|^2) \, d\mu(x) < \infty$. The result is not obvious. The definition of Section 3 controls only the images $L_* \mu$ under continuous linear forms $L$, and in infinite dimension the norm $\|x\|$ is not a function of finitely many of these forms.

The proof has two parts. The first part needs only one property of $\mu$: if $X$ and $Y$ are independent with law $\mu$, then the pair $((X - Y)/\sqrt{2}, (X + Y)/\sqrt{2})$ has the same law as $(X, Y)$. From this rotation invariance, a short geometric argument gives a recursive bound on the tail $\mu(\|x\| > t)$, and the bound decreases like $\exp(-c\, t^2)$. The second part shows that a centered Gaussian measure has the rotation invariance, and it reduces a general Gaussian measure to a centered one. Section 4 describes the Mathlib modules of the theorem. This section gives the full proof.

### Definitions

In this section $E$ is a real normed space with the Borel $\sigma$-algebra, and $E$ is second countable, that is, separable. For an angle $\theta$, the *rotation* $R_\theta : E \times E \to E \times E$ is the continuous linear map
$$R_\theta(x, y) = (\cos \theta \, x + \sin \theta \, y, \; -\sin \theta \, x + \cos \theta \, y).$$
For $\theta = -\pi/4$ it is $R(x, y) = ((x - y)/\sqrt{2}, (x + y)/\sqrt{2})$. A finite measure $\mu$ on $E$ has a *rotation invariant square* if the image of $\mu \otimes \mu$ under $R$ is $\mu \otimes \mu$. The separability is needed here: for a separable $E$, the Borel $\sigma$-algebra of $E \times E$ is the product $\sigma$-algebra, so $R$ is measurable for the $\sigma$-algebra of $\mu \otimes \mu$, and the measure of a rectangle $A \times B$ is $\mu(A) \mu(B)$.

### Theorems and proofs

**Theorem (Fernique).** Let $E$ be a separable real Banach space and let $\mu$ be a Gaussian measure on $E$. Then there is a constant $C > 0$ such that
$$\int_E \exp(C \|x\|^2) \, d\mu(x) < \infty.$$

::: mathlib
`ProbabilityTheory.IsGaussian.exists_integrable_exp_sq` · `Mathlib.Probability.Distributions.Gaussian.Fernique`

The statement is `∃ C, 0 < C ∧ Integrable (fun x ↦ Real.exp (C * ‖x‖ ^ 2)) μ` for `μ : Measure E` with `[IsGaussian μ]`. The space has the classes `NormedAddCommGroup E`, `NormedSpace ℝ E`, `BorelSpace E`, `SecondCountableTopology E` and `CompleteSpace E`. A Gaussian measure in Mathlib is a probability measure, so the integrability of the exponential is the finiteness of the integral above. The theorem gives no value of $C$.

<?decl ProbabilityTheory.IsGaussian.exists_integrable_exp_sq?>
:::

The proof takes five lemmas. Lemmas 1 to 3 prove the theorem for a probability measure with a rotation invariant square. Lemmas 4 and 5 give this invariance for a Gaussian measure.

**Lemma 1 (Band estimate).** Let $\mu$ be a finite measure on $E$ with a rotation invariant square. For all real $a$ and $b$,
$$\mu(\|x\| \le a) \, \mu(\|x\| > b) \le \mu\Big(\|x\| > \frac{b - a}{\sqrt{2}}\Big)^2.$$

*Proof.* Let $S = \{(x, y) : \|x\| \le a, \|y\| > b\}$. Then $(\mu \otimes \mu)(S) = \mu(\|x\| \le a)\, \mu(\|x\| > b)$, and the invariance gives $(\mu \otimes \mu)(S) = (\mu \otimes \mu)(R^{-1}(S))$. A pair $(x, y)$ is in $R^{-1}(S)$ if and only if $\|x - y\| \le \sqrt{2}\, a$ and $\|x + y\| > \sqrt{2}\, b$. Take such a pair. Since $2x = (x + y) + (x - y)$, the triangle inequality gives $2\|x\| \ge \|x + y\| - \|x - y\| > \sqrt{2}(b - a)$. Since $2y = (x + y) - (x - y)$, the same argument gives $2\|y\| > \sqrt{2}(b - a)$. So $R^{-1}(S) \subseteq T \times T$ with $T = \{x : \|x\| > (b - a)/\sqrt{2}\}$, and $(\mu \otimes \mu)(T \times T) = \mu(T)^2$. $\square$

Lemma 1 says: if a large part of the mass is near $0$, then the mass far from $0$ is small compared with the square of the mass at a smaller distance. Iteration turns this into a fast decay.

**Lemma 2 (Tail bound).** Let $\mu$ be a probability measure on $E$ with a rotation invariant square. Let $a > 0$ with $m = \mu(\|x\| \le a)$ and $1/2 < m < 1$, and let $q = (1 - m)/m$. Define $t_0 = a$ and $t_{n+1} = \sqrt{2}\, t_n + a$. Then for each $n \ge 0$,
$$\mu(\|x\| > t_n) \le m\, q^{2^n}, \qquad t_n = a(1 + \sqrt{2})\big((\sqrt{2})^{n+1} - 1\big).$$

*Proof.* The formula for $t_n$ holds for $n = 0$, because $(1 + \sqrt{2})(\sqrt{2} - 1) = 1$. If it holds for $n$, then
$$\sqrt{2}\, t_n + a = a(1 + \sqrt{2})(\sqrt{2})^{n+2} - a(\sqrt{2} + 2) + a = a(1 + \sqrt{2})\big((\sqrt{2})^{n+2} - 1\big).$$
For the bound, apply Lemma 1 with $b = t_{n+1}$. Then $(b - a)/\sqrt{2} = t_n$, so $m\, \mu(\|x\| > t_{n+1}) \le \mu(\|x\| > t_n)^2$. Let $p_n = \mu(\|x\| > t_n)/m$. Division by $m^2$ gives $p_{n+1} \le p_n^2$. Also $p_0 = (1 - m)/m = q$. By induction, $p_n \le q^{2^n}$: if $0 \le p_n \le q^{2^n}$, then $p_{n+1} \le p_n^2 \le q^{2^{n+1}}$. Multiply by $m$. $\square$

The hypothesis $m > 1/2$ gives $q < 1$, so $q^{2^n}$ tends to $0$ very fast. Without it, the recursion gives nothing.

**Lemma 3 (Integral bound).** In the situation of Lemma 2, let $r = \log(m/(1 - m)) > 0$ and $C = r/(48 a^2)$. Then
$$\int_E \exp(C \|x\|^2) \, d\mu(x) \le e^{C a^2} + m \sum_{n=0}^{\infty} e^{-r 2^{n-1}} < \infty.$$

*Proof.* By the formula of Lemma 2, $t_n \le a(1 + \sqrt{2})(\sqrt{2})^{n+1}$, so $t_n^2 \le a^2 (3 + 2\sqrt{2})\, 2^{n+1} \le 12\, a^2\, 2^n$, because $2(3 + 2\sqrt{2}) < 12$. So $t_{n+1}^2 \le 24\, a^2\, 2^n$. The sequence $(t_n)$ increases to $\infty$, so $E$ is the disjoint union of the ball $B = \{\|x\| \le t_0\}$ and the annuli $A_n = \{t_n < \|x\| \le t_{n+1}\}$ for $n \ge 0$. The integral of a nonnegative function over a countable disjoint union is the sum of the integrals over the pieces. On $B$ the integrand is at most $e^{C a^2}$, and $\mu(B) \le 1$. On $A_n$ the integrand is at most $\exp(C t_{n+1}^2) \le \exp(24 C a^2 2^n) = \exp(r 2^{n-1})$. By Lemma 2, $\mu(A_n) \le \mu(\|x\| > t_n) \le m q^{2^n} = m e^{-r 2^n}$. So the integral over $A_n$ is at most $m e^{-r 2^{n-1}}$. This gives the bound. For the finiteness, $2^{n-1} \ge (n + 1)/2$ for each $n \ge 0$ (this holds for $n = 0$ and $n = 1$, and the left side doubles while the right side grows by $1/2$). So the series is at most the geometric series $\sum_n e^{-r(n+1)/2}$, which converges since $r > 0$. $\square$

**Theorem (Fernique for a rotation invariant square).** Let $\mu$ be a finite measure on $E$ with a rotation invariant square. Then there is $C > 0$ with $\int \exp(C \|x\|^2) \, d\mu < \infty$.

*Proof.* If $\mu = 0$, each $C$ works. Otherwise, $\mu / \mu(E)$ is a probability measure, its square is $(\mu \otimes \mu)/\mu(E)^2$ and so it is rotation invariant, and the integrability does not change. So assume that $\mu$ is a probability measure. The function $g(a) = \mu(\|x\| \le a)$ increases, and $g(a) \to 1$ as $a \to \infty$ by the continuity of the measure from below, since the closed balls of radius $k$ increase to $E$. Case 1: $g(a) = 1$ for some $a$. Then $\|x\| \le a$ for $\mu$-almost every $x$, so $\exp(\|x\|^2) \le e^{a^2}$ almost everywhere, and $C = 1$ works. Case 2: $g(a) < 1$ for each $a$. Choose $a > 0$ with $g(a) > 1/2$, and apply Lemma 3. The integrand is continuous, so it is measurable. $\square$

::: mathlib
`ProbabilityTheory.exists_integrable_exp_sq_of_map_rotation_eq_self` · `Mathlib.Probability.Distributions.Fernique`

The hypothesis is `(μ.prod μ).map (ContinuousLinearMap.rotation (-(π / 4))) = μ.prod μ` for a finite measure on a second countable normed space, and the conclusion has the form of the theorem of Fernique. Lemma 1 is `ProbabilityTheory.measure_le_mul_measure_gt_le_of_map_rotation_eq_self`, and Lemma 3 is `ProbabilityTheory.lintegral_exp_mul_sq_norm_le_of_map_rotation_eq_self`, with a constant that has the same form $\log(c/(1 - c))/a^2$ up to a numerical factor.

<?decl ProbabilityTheory.exists_integrable_exp_sq_of_map_rotation_eq_self?>
:::

**Lemma 4 (Rotation invariance of a centered Gaussian measure).** Let $E$ be a separable real Banach space and let $\mu$ be a Gaussian measure on $E$ with $\int L \, d\mu = 0$ for each continuous linear form $L$. Then $(R_\theta)_*(\mu \otimes \mu) = \mu \otimes \mu$ for each angle $\theta$.

*Proof.* For a continuous linear form $L$ on $E$, let $v_L = \operatorname{Var}_\mu(L)$. By definition, $L_* \mu = N(0, v_L)$, with $N(0, 0)$ the Dirac mass at $0$. By the theorem on the characteristic function in Section 3, $\int e^{i L(x)} \, d\mu(x) = e^{-v_L/2}$. A continuous linear form $\ell$ on $E \times E$ is $\ell(x, y) = L_1(x) + L_2(y)$ with $L_1 = \ell(\cdot, 0)$ and $L_2 = \ell(0, \cdot)$. By Fubini's theorem,
$$\int e^{i \ell} \, d(\mu \otimes \mu) = \int e^{i L_1} \, d\mu \int e^{i L_2} \, d\mu = \exp\big(-(v_{L_1} + v_{L_2})/2\big).$$
The characteristic function of the image measure at $\ell$ is the characteristic function of $\mu \otimes \mu$ at $\ell \circ R_\theta$. Write $c = \cos \theta$ and $s = \sin \theta$. Then $\ell \circ R_\theta(x, y) = M_1(x) + M_2(y)$ with $M_1 = c L_1 - s L_2$ and $M_2 = s L_1 + c L_2$. Each $L$ has a Gaussian law, so it is in $L^2(\mu)$, and with $k = \operatorname{Cov}_\mu(L_1, L_2)$,
$$v_{M_1} + v_{M_2} = (c^2 v_{L_1} + s^2 v_{L_2} - 2csk) + (s^2 v_{L_1} + c^2 v_{L_2} + 2csk) = v_{L_1} + v_{L_2}.$$
So the two measures have the same characteristic function on the dual of $E \times E$. A finite measure on a separable Banach space is determined by its characteristic function on the dual. This uniqueness theorem belongs to measure theory, and it is well known; Volume 18, Chapter 13, Section 4 gives its form for inner product spaces, and the proof for the dual of a Banach space is the same. $E \times E$ is a separable Banach space, so the two measures are equal. $\square$

The centering is used in the formula $e^{-v_L/2}$. For a mean $m_L \ne 0$, the characteristic function has the factor $e^{i m_L}$, and the rotation does not preserve the sum $m_{L_1} + m_{L_2}$.

**Lemma 5 (Symmetrization).** Let $\mu$ be a Gaussian measure on $E$, let $X$ and $Y$ be independent with law $\mu$, and let $\nu$ be the law of $X - Y$. Then $\nu$ is a Gaussian measure with $\int L \, d\nu = 0$ for each $L$. If $\int \exp(C \|z\|^2) \, d\nu(z) < \infty$, then $\int \exp(\tfrac{C}{2} \|x\|^2) \, d\mu(x) < \infty$.

*Proof.* Let $L$ be a continuous linear form with $L_* \mu = N(m, v)$. Then $L(X - Y) = L(X) - L(Y)$. By the theorem on affine maps of Section 3, $-L(Y)$ has the law $N(-m, v)$, and it is independent of $L(X)$. By the theorem on sums of the same section, $L(X - Y)$ has the law $N(0, 2v)$. So $\nu$ is Gaussian and centered.

For the second claim, the law of $X - Y$ and Tonelli's theorem give
$$\int \exp(C \|z\|^2) \, d\nu(z) = \int \Big( \int \exp(C \|x - y\|^2) \, d\mu(x) \Big) d\mu(y) < \infty.$$
So the inner integral is finite for $\mu$-almost every $y$. Since $\mu(E) = 1$, there is such a $y_0$. For each $x$, $\|x\| \le \|x - y_0\| + \|y_0\|$, and $2uv \le u^2 + v^2$ gives $\|x\|^2 \le 2\|x - y_0\|^2 + 2\|y_0\|^2$. So
$$\exp\big(\tfrac{C}{2} \|x\|^2\big) \le e^{C \|y_0\|^2} \exp(C \|x - y_0\|^2),$$
and the right side is integrable in $x$. $\square$

*Proof of the theorem of Fernique.* Let $\nu$ be as in Lemma 5. It is a centered Gaussian measure, so by Lemma 4 with $\theta = -\pi/4$ it has a rotation invariant square. By the theorem for a rotation invariant square, there is $C > 0$ with $\int \exp(C \|z\|^2) \, d\nu < \infty$. By Lemma 5, the constant $C/2 > 0$ works for $\mu$. $\square$

The two hypotheses on $E$ have different roles. Separability makes $R$ measurable and makes $\mu \otimes \mu$ the right measure on $E \times E$, in Lemma 1. Completeness is used only in the uniqueness theorem of Lemma 4.

### Examples

**Example (The real Gaussian law).** Let $E = \mathbb{R}$ and $\mu = N(0, 1)$. For $C < 1/2$,
$$\int \exp(C x^2) \, d\mu = \frac{1}{\sqrt{2\pi}} \int_{\mathbb{R}} \exp\Big(-\frac{(1 - 2C) x^2}{2}\Big) \, dx = \frac{1}{\sqrt{1 - 2C}},$$
by the substitution $u = \sqrt{1 - 2C}\, x$. For $C \ge 1/2$ the function $\exp(-(1 - 2C) x^2/2)$ is at least $1$ on all of $\mathbb{R}$, so the integral is infinite. The theorem cannot give each $C > 0$: the best constant is $1/(2v)$ for the variance $v$.

**Example (The constant of the proof).** For $\mu = N(0, 1)$ and $a = 1$, $m = P(|Z| \le 1) \approx 0.6827$, so $1/2 < m < 1$. Then $m/(1 - m) \approx 2.1515$, $r \approx 0.7662$ and $C = r/48 \approx 0.016$. Lemma 3 gives the bound $\int \exp(0.016\, x^2) \, d\mu \le e^{0.016} + 0.6827 \sum_n e^{-0.7662 \cdot 2^{n-1}}$. The constant is far from the best value $1/2$. The proof gives the existence of a constant, not its best value.

**Example (A standard Gaussian vector).** Let $E = \mathbb{R}^n$ with the Euclidean norm and let $\mu$ be the law of $(Z_1, \ldots, Z_n)$ with independent $Z_k \sim N(0, 1)$. Then $\exp(C\|x\|^2) = \prod_k \exp(C x_k^2)$, and by independence and the first example, $\int \exp(C \|x\|^2) \, d\mu = (1 - 2C)^{-n/2}$ for $C < 1/2$. The best constant does not depend on the dimension. The bound itself grows with $n$, and this is why the infinite dimensional case needs an argument that does not compute in coordinates.

**Example (All moments).** Let $\mu$ be Gaussian on $E$ and let $C$ be as in the theorem. For $s \ge 0$ and each integer $k \ge 0$, the series of the exponential gives $e^{C s^2} \ge (C s^2)^k / k!$. So $\|x\|^{2k} \le k!\, C^{-k} \exp(C \|x\|^2)$, and
$$\int \|x\|^{2k} \, d\mu \le \frac{k!}{C^k} \int \exp(C \|x\|^2) \, d\mu < \infty.$$
So the identity of $E$ is in $L^p(\mu)$ for each finite $p$. This is `ProbabilityTheory.IsGaussian.memLp_id`, and it gives the mean and the covariance of Section 4.

**Counterexample (The Laplace law).** Let $\mu$ on $\mathbb{R}$ have the density $\frac12 e^{-|x|}$. Then $\int \exp(C x^2) \, d\mu = \infty$ for each $C > 0$, because $C x^2 - |x| \to \infty$. By the theorem for a rotation invariant square, $\mu \otimes \mu$ is not invariant under $R$. A direct check: the density of $\mu \otimes \mu$ is $\frac14 e^{-|x| - |y|}$, and $|x| + |y|$ is not invariant under the rotation by $\pi/4$, since $(1, 0)$ goes to $(1/\sqrt{2}, 1/\sqrt{2})$ and $1 \ne \sqrt{2}$.

### The library around it

- `ProbabilityTheory.lintegral_exp_mul_sq_norm_le_of_map_rotation_eq_self`: Mathlib states, for a probability measure with a rotation invariant square and a number `c` with `c ≤ μ {x | ‖x‖ ≤ a}` and `2⁻¹ < c`, that the integral of `exp (Fernique.logRatio c * a⁻¹ ^ 2 * ‖x‖ ^ 2)` is at most `exp (Fernique.logRatio c)` plus the series of the terms `exp (-2⁻¹ * log (c / (1 - c)) * 2 ^ n)`.

The module `Mathlib.Probability.Distributions.Fernique` contains the part of the proof that does not mention Gaussian measures: the rotation `ContinuousLinearMap.rotation`, Lemma 1, the thresholds $t_n$ and the integral bound. The module `Mathlib.Probability.Distributions.Gaussian.Fernique` contains Lemma 4 as `ProbabilityTheory.IsGaussian.map_rotation_eq_self_of_forall_strongDual_eq_zero`, which uses the uniqueness theorem `MeasureTheory.Measure.ext_of_charFunDual` and the characteristic function `MeasureTheory.charFunDual` on the dual. The hypothesis is $\int L \, d\mu = 0$ for each $L$, and not $\int x \, d\mu = 0$, because the first moment is not known before the theorem. After the theorem, `ProbabilityTheory.IsGaussian.map_rotation_eq_self` gives the same result under the hypothesis $\int x \, d\mu = 0$.

Lemma 5 is split in two. `ProbabilityTheory.IsGaussian.integral_dual_conv_map_neg_eq_zero` says that the convolution `μ ∗ μ.map (ContinuousLinearEquiv.neg ℝ)` is centered, and the instance `ProbabilityTheory.isGaussian_conv` says that it is Gaussian. `ProbabilityTheory.IsGaussian.integrable_exp_sq_of_conv_neg` passes from the convolution back to $\mu$ for each constant $C' < C$, with an inequality $\|x\|^2 \le (1 + \varepsilon)\|x - y\|^2 + (1 + 1/\varepsilon)\|y\|^2$ in place of the factor $2$ of the text. The theorem of Fernique itself uses $C' = C/2$, as the text does.

### Exercises

1. (A) Let $\mu = N(m, v)$ on $\mathbb{R}$ with $v > 0$. Compute $\int \exp(C x^2) \, d\mu$ for $C < 1/(2v)$, and show that it is infinite for $C \ge 1/(2v)$.
2. (A) Let $(p_n)$ be a sequence with $0 \le p_{n+1} \le p_n^2$ and $p_0 < 1$. Show that $\sum_n p_n K^{2^n}$ converges for each $K$ with $K p_0 < 1$, and explain how Lemma 3 uses this fact.
3. (B) Let $\mu$ be a centered Gaussian measure on a separable Banach space, and let $X$ and $Y$ be independent with law $\mu$. Show with Lemma 4 that $(X + Y)/\sqrt{2}$ and $(X - Y)/\sqrt{2}$ are independent, each with law $\mu$.
4. (B) Show that the uniform law on $[-1, 1]$ satisfies the conclusion of the theorem of Fernique for each $C > 0$, but that its square is not rotation invariant. So the hypothesis of Lemma 1 is sufficient and not necessary.
5. (B) Let $\mu$ be Gaussian on $E$ and let $C$ be as in the theorem. Show that $\mu(\|x\| > t) \le K e^{-C t^2}$ for all $t \ge 0$, with $K = \int \exp(C \|x\|^2) \, d\mu$.
6. (C) Let $(\sigma_k)$ be a real sequence with $\sum_k \sigma_k^2 < \infty$, let $Z_k$ be independent with law $N(0, 1)$, and let $\mu$ be the law of the sequence $(\sigma_k Z_k)$ in $\ell^2$. Show that $\int \exp(C \|x\|^2) \, d\mu = \prod_k (1 - 2C\sigma_k^2)^{-1/2}$ for $C < 1/(2 \max_k \sigma_k^2)$, and that the product converges.
7. (B) Let $\mu$ be a finite measure on $E$ with a rotation invariant square. Show that $R \circ R (x, y) = (-y, x)$ and that $R^4(x, y) = (-x, -y)$. Deduce that the image of $\mu$ under $x \mapsto -x$ is $\mu$. So the theorem for a rotation invariant square applies only to symmetric laws.

### Notes and history

The textbooks call the result the theorem of Fernique or the integrability theorem of Fernique. Another proof uses the isoperimetric inequality of Borell, Sudakov and Tsirelson, and it gives the best constant: $\int \exp(C \|x\|^2) \, d\mu < \infty$ for each $C < 1/(2\sigma^2)$, with $\sigma^2$ the supremum of $\operatorname{Var}(L)$ over the forms of norm at most $1$. The Mathlib proof follows the lecture notes of Hairer on stochastic partial differential equations.

### Reference

<?reference?>
