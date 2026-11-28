---
title: The fundamental theorem for integrable derivatives
kind: theory
modules:
  - Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
  - Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
explains:
  E3: [intervalIntegral.integral_hasStrictDerivAt_of_tendsto_ae_right, intervalIntegral.integral_hasFDerivAt_of_tendsto_ae, Continuous.deriv_integral, intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le, intervalIntegral.integral_mul_deriv_eq_deriv_mul, intervalIntegral.integral_deriv_smul_comp]
  E2: []
  E1: auto
families: []
requires: [V13, V16, V18.C03, V18.C04, V18.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The fundamental theorem for integrable derivatives

### Overview

Section 1 of this chapter proves the fundamental theorem of calculus for a continuous integrand and for a continuous derivative. This section proves the forms that Mathlib uses. The first form needs only a limit of the integrand outside a null set, and it gives a strict derivative, also with respect to both limits of the integral. The second form needs only a right derivative at the interior points and an integrable derivative. Its proof uses a lower semicontinuous function above the derivative, the theorem of Vitali and Carathéodory, which this section proves for Lebesgue measure on an interval. Integration by parts and substitution then follow with integrable derivatives.

### Definitions

Let $E$ be a complete normed space over $\mathbb{R}$, $\lambda$ Lebesgue measure, and $\int_a^b$ the interval integral of Section 1.

**Definition (Limit outside null sets).** A function $f : \mathbb{R} \to E$ tends to $c \in E$ at $b$ *outside null sets* if for each $\varepsilon > 0$ there is $\delta > 0$ such that $\|f(x) - c\| \le \varepsilon$ for almost every $x$ with $|x - b| < \delta$.

**Definition (Strict derivative).** A function $F : \mathbb{R} \to E$ has the *strict derivative* $c$ at $b$ if for each $\varepsilon > 0$ there is $\delta > 0$ such that $\|F(v) - F(u) - (v - u) c\| \le \varepsilon |v - u|$ for all $u, v \in (b - \delta, b + \delta)$.

**Definition (Right derivative).** A function $f : [a, b] \to E$ has the *right derivative* $f'(x)$ at $x \in [a, b)$ if $\|f(t) - f(x) - (t - x) f'(x)\| / (t - x) \to 0$ as $t \to x$ with $t > x$.

**Definition (Lower semicontinuous).** A function $g : [a, b] \to (-\infty, \infty]$ is *lower semicontinuous* if for each $x$ and each real $r < g(x)$ there is $\delta > 0$ with $g(t) > r$ for all $t \in [a, b]$ with $|t - x| < \delta$.

The limit outside null sets ignores the values of $f$ on a null set, and so does the integral. So it is the right hypothesis for a theorem on the derivative of an integral. A strict derivative is stronger than a derivative: take $u = b$. It is the form that the inverse function theorem needs. A right derivative is weaker than a derivative, and a function such as $|x|$ has a right derivative at every point. Lower semicontinuity says that $g$ can jump up but not down. The indicator of an open set is lower semicontinuous, and the indicator of a closed set is upper semicontinuous, that is, its negative is lower semicontinuous. A sum of two lower semicontinuous functions, and the supremum of a family of them, are lower semicontinuous.

**Example.** If $f$ is continuous at $b$, then $f$ tends to $f(b)$ at $b$ outside null sets. If $f = \mathbf{1}_{\{0\}}$, then $f$ tends to $0$ at $0$ outside null sets, although $f(0) = 1$.

**Example.** The function $\mathbf{1}_{(0, 1)}$ on $[-1, 2]$ is lower semicontinuous, and $\mathbf{1}_{[0, 1]}$ is not: at $x = 0$ with $r = \frac12$, every neighbourhood contains points $t < 0$ with value $0$.

### Theorems and proofs

**Theorem 1 (Derivative in the upper limit).** Let $f$ be interval integrable between $a$ and $b$, measurable on a neighbourhood of $b$, and let $f$ tend to $c$ at $b$ outside null sets. Then $F(u) = \int_a^u f$ has the strict derivative $c$ at $b$.

*Proof.* Let $\varepsilon > 0$ and choose $\delta$ as in the definition. On $(b - \delta, b + \delta)$, and after a decrease of $\delta$ on the neighbourhood where $f$ is measurable, $f$ is measurable and $\|f\| \le \|c\| + \varepsilon$ almost everywhere. So $f$ is integrable on this interval, which has finite measure. For $u, v$ in the interval, Theorem 2 of Section 1 gives $F(v) - F(u) = \int_u^v f$, and $\int_u^v c = (v - u) c$. Thus
$$\|F(v) - F(u) - (v - u) c\| = \left\| \int_u^v (f - c) \right\| \le \left| \int_u^v \|f - c\| \right| \le \varepsilon |v - u|,$$
by item 3 of Proposition 1 of Section 1, since the integrand is at most $\varepsilon$ almost everywhere on the interval between $u$ and $v$. $\square$

::: mathlib
`intervalIntegral.integral_hasStrictDerivAt_of_tendsto_ae_right` · `Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus`

The limit outside null sets is `Tendsto f (𝓝 b ⊓ ae volume) (𝓝 c)`, and the measurability near $b$ is `StronglyMeasurableAtFilter f (𝓝 b)`. The conclusion is `HasStrictDerivAt (fun u ↦ ∫ x in a..u, f x) c b`.

<?decl intervalIntegral.integral_hasStrictDerivAt_of_tendsto_ae_right?>
:::

**Corollary 2 (Continuous integrand).** Let $f$ be continuous. Then for all $a$ and $b$, the function $u \mapsto \int_a^u f$ is differentiable at $b$ with derivative $f(b)$.

*Proof.* A continuous function is measurable, interval integrable between all $a$ and $b$ (Proposition 1 of Section 1), and tends to $f(b)$ at $b$ outside null sets. Theorem 1 with $u = b$ gives the derivative. $\square$

::: mathlib
`Continuous.deriv_integral` · `Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus`

The statement uses the function `deriv`: `deriv (fun u ↦ ∫ x in a..u, f x) b = f b`. The value of `deriv` is the derivative when it exists, so Corollary 2 gives this equation.

<?decl Continuous.deriv_integral?>
:::

**Theorem 3 (Derivative in both limits).** Let $f$ be interval integrable between $a$ and $b$, measurable near $a$ and near $b$, and let $f$ tend to $c_a$ at $a$ and to $c_b$ at $b$ outside null sets. Let $\Phi(u, v) = \int_u^v f$. Then
$$\Phi(a + h, b + k) - \Phi(a, b) - (k c_b - h c_a) = o(|h| + |k|) \quad \text{as } (h, k) \to 0.$$
So $\Phi$ has at $(a, b)$ the derivative $(h, k) \mapsto k c_b - h c_a$.

*Proof.* Let $\varepsilon > 0$. The proof of Theorem 1, at $a$ and at $b$, gives $\delta > 0$ such that $f$ is integrable near both points and
$$\left\|\int_a^{a + h} f - h c_a\right\| \le \varepsilon |h|, \qquad \left\|\int_b^{b + k} f - k c_b\right\| \le \varepsilon |k|$$
for $|h|, |k| < \delta$. Theorem 2 of Section 1 gives $\Phi(a + h, b + k) = -\int_a^{a + h} f + \int_a^b f + \int_b^{b + k} f$. Subtract $\Phi(a, b)$ and $k c_b - h c_a$. The norm of the rest is at most $\varepsilon (|h| + |k|)$. $\square$

::: mathlib
`intervalIntegral.integral_hasFDerivAt_of_tendsto_ae` · `Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus`

The map is `fun p : ℝ × ℝ ↦ ∫ x in p.1..p.2, f x`, and the derivative at `(a, b)` is the continuous linear map $(h, k) \mapsto k \cdot c_b - h \cdot c_a$, written with `ContinuousLinearMap.fst`, `ContinuousLinearMap.snd` and `smulRight`. The norm on `ℝ × ℝ` is the maximum norm, which changes no limit.

<?decl intervalIntegral.integral_hasFDerivAt_of_tendsto_ae?>
:::

**Lemma 4 (Vitali and Carathéodory on an interval).** Let $\varphi : [a, b] \to \mathbb{R}$ be integrable and $\varepsilon > 0$. There is a lower semicontinuous integrable $g : [a, b] \to (-\infty, \infty]$, bounded below, with $g > \varphi$ at every point and $\int_a^b g < \int_a^b \varphi + \varepsilon$.

*Proof.* Step 1. Let $A \subseteq [a, b]$ be a Borel set and $\eta > 0$. Theorem 5 of Chapter 3, Section 1 gives an open $U \supseteq A$ with $\lambda(U) \le \lambda(A) + \eta$, and an open $V \supseteq [a, b] \setminus A$ with $\lambda(V) \le \lambda([a, b] \setminus A) + \eta$. Then $K = [a, b] \setminus V$ is compact, $K \subseteq A \subseteq U$, and $\lambda(U \setminus K) \le 2 \eta$. On $[a, b]$, $\mathbf{1}_U$ is lower semicontinuous and $-\mathbf{1}_K$ is lower semicontinuous.

Step 2. Let $h \ge 0$ be integrable. Chapter 4, Section 1 gives simple functions $0 \le s_1 \le s_2 \le \dots$ with finite values that tend to $h$ at every point. Each difference $s_n - s_{n-1}$ is a finite sum of terms $c \mathbf{1}_A$ with $c > 0$. So $h = \sum_k c_k \mathbf{1}_{A_k}$ with $c_k > 0$, and monotone convergence gives $\sum_k c_k \lambda(A_k) = \int h < \infty$. Step 1 gives open $U_k$ and compact $K_k$ with $K_k \subseteq A_k \subseteq U_k$ and $c_k \lambda(U_k \setminus K_k) \le \varepsilon 2^{-k}$. Let $u = \sum_k c_k \mathbf{1}_{U_k}$. It is a supremum of finite sums of lower semicontinuous functions, so it is lower semicontinuous, $u \ge h$, and $\int (u - h) \le \sum_k c_k \lambda(U_k \setminus A_k) \le \varepsilon$. Choose $N$ with $\sum_{k > N} c_k \lambda(A_k) \le \varepsilon$, and let $v = \sum_{k \le N} c_k \mathbf{1}_{K_k}$. Then $-v$ is lower semicontinuous, $0 \le v \le h$, $v$ is bounded, and $\int (h - v) \le 2 \varepsilon$.

Step 3. Write $\varphi = \varphi^+ - \varphi^-$. Take $u$ for $h = \varphi^+$ and $v$ for $h = \varphi^-$, as in Step 2. Let $g = u - v + \varepsilon / (b - a)$. Then $g$ is lower semicontinuous, bounded below by $-\sum_{k \le N} c_k$, $g > \varphi^+ - \varphi^- = \varphi$, and $\int_a^b g - \int_a^b \varphi \le \varepsilon + 2\varepsilon + \varepsilon$. Start with $\varepsilon / 5$ in place of $\varepsilon$. $\square$

**Theorem 5 (Fundamental theorem with an integrable derivative).** Let $a \le b$, let $f : [a, b] \to E$ be continuous, let $f$ have the right derivative $f'(x)$ at each $x \in (a, b)$, and let $f'$ be integrable on $[a, b]$. Then
$$\int_a^b f' = f(b) - f(a).$$

*Proof.* Step 1: $E = \mathbb{R}$, and the right derivative also exists at $a$. Let $\varepsilon, \eta > 0$, and let $g$ be the function of Lemma 4 for $\varphi = f'$, with any value of $f'(b)$. Let
$$G(x) = \int_a^x g - (f(x) - f(a)) + \eta (x - a), \qquad x \in [a, b].$$
The function $G$ is continuous: $f$ is continuous, and $x \mapsto \int_a^x g$ is continuous by dominated convergence (Chapter 5, Section 3), with the bound $|g|$ and $\lambda(\{x\}) = 0$. Let $c$ be the supremum of the $t \in [a, b]$ with $G \ge 0$ on $[a, t]$. Since $G(a) = 0$, $c$ exists, and $G \ge 0$ on $[a, c]$ by continuity. Suppose $c < b$. Since $g(c) > f'(c)$ and $g$ is lower semicontinuous, there is $\delta > 0$ with $g(t) > f'(c)$ for $t \in [c, c + \delta)$. By the right derivative at $c$, after a decrease of $\delta$, $f(t) - f(c) < (f'(c) + \eta)(t - c)$ for $t \in (c, c + \delta)$. For these $t$,
$$G(t) - G(c) = \int_c^t g - (f(t) - f(c)) + \eta (t - c) > f'(c)(t - c) - (f'(c) + \eta)(t - c) + \eta (t - c) = 0.$$
So $G \ge 0$ on $[a, c + \delta)$, which contradicts the choice of $c$. Thus $c = b$ and $G(b) \ge 0$, so
$$f(b) - f(a) \le \int_a^b g + \eta (b - a) < \int_a^b f' + \varepsilon + \eta (b - a).$$
Let $\varepsilon, \eta \to 0$. This gives $f(b) - f(a) \le \int_a^b f'$. The same argument for $-f$ gives the reverse inequality.

Step 2: $E = \mathbb{R}$. For $a < a' < b$, Step 1 on $[a', b]$ gives $\int_{a'}^b f' = f(b) - f(a')$. As $a' \to a$, the right side tends to $f(b) - f(a)$ by continuity, and the left side tends to $\int_a^b f'$ by dominated convergence with the bound $|f'|$.

Step 3: general $E$. Let $\ell : E \to \mathbb{R}$ be continuous and linear. Then $\ell \circ f$ is continuous with the right derivative $\ell(f'(x))$, and $\ell \circ f'$ is integrable. Also $\ell(\int_a^b f') = \int_a^b \ell \circ f'$: this holds for simple functions by linearity, and the integral of Chapter 5, Section 2 is a limit of integrals of simple functions $s_n$ with $\int \|s_n - f'\| \to 0$, so that $\int |\ell \circ s_n - \ell \circ f'| \le \|\ell\| \int \|s_n - f'\| \to 0$. Step 2 gives $\ell(\int_a^b f' - f(b) + f(a)) = 0$ for every $\ell$. By the theorem of Hahn and Banach (Volume 16, Chapter 5), a vector that every continuous linear functional sends to $0$ is $0$. $\square$

::: mathlib
`intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le` · `Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus`

The hypotheses are `a ≤ b`, `ContinuousOn f (Icc a b)`, `∀ x ∈ Ioo a b, HasDerivWithinAt f (f' x) (Ioi x) x` and `IntervalIntegrable f' volume a b`. Section 1 uses its consequence `intervalIntegral.integral_eq_sub_of_hasDerivAt`, with a derivative at every point of `uIcc a b` and no order on $a$ and $b$. Mathlib proves Lemma 4 for weakly regular measures as `MeasureTheory.exists_lt_lowerSemicontinuous_integral_lt`.

<?decl intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le?>
:::

**Corollary 6 (Integration by parts).** Let $A$ be a complete normed algebra over $\mathbb{R}$, and let $u, v : \mathbb{R} \to A$ have derivatives $u'$ and $v'$ at each point of the closed interval between $a$ and $b$, with $u'$ and $v'$ interval integrable. Then
$$\int_a^b u v' = u(b) v(b) - u(a) v(a) - \int_a^b u' v.$$

*Proof.* By the rule $\int_b^a = -\int_a^b$ of Section 1, it is enough to take $a \le b$. A function with a derivative at each point of $[a, b]$ is continuous there. The product rule for a bilinear map gives the derivative $u' v + u v'$ of $uv$, with the factors in this order, since $A$ need not be commutative. The functions $u$ and $v$ are continuous on the compact interval $[a, b]$, so they are bounded and measurable, and the products $u' v$ and $u v'$ are integrable. Theorem 5 applied to $uv$ gives $\int_a^b (u' v + u v') = u(b) v(b) - u(a) v(a)$. Linearity of the integral gives the claim. $\square$

::: mathlib
`intervalIntegral.integral_mul_deriv_eq_deriv_mul` · `Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts`

The algebra is `[NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]`, the derivatives are `HasDerivAt` on `uIcc a b`, and both `u'` and `v'` are `IntervalIntegrable`.

<?decl intervalIntegral.integral_mul_deriv_eq_deriv_mul?>
:::

**Corollary 7 (Substitution).** Let $\varphi : \mathbb{R} \to \mathbb{R}$ have a derivative $\varphi'$ at each point of the closed interval between $a$ and $b$, with $\varphi'$ continuous there, and let $g : \mathbb{R} \to E$ be continuous. Then
$$\int_a^b \varphi'(x) \, g(\varphi(x)) \, dx = \int_{\varphi(a)}^{\varphi(b)} g.$$

*Proof.* As before, take $a \le b$. Let $G(y) = \int_{\varphi(a)}^y g$. By Corollary 2, $G$ has the derivative $g(y)$ at every $y$. The chain rule follows from the two estimates $G(y + k) - G(y) = k g(y) + o(k)$ and $\varphi(x + h) - \varphi(x) = h \varphi'(x) + o(h)$, with $k = \varphi(x + h) - \varphi(x) = O(h)$. It gives the derivative $\varphi'(x) g(\varphi(x))$ of $G \circ \varphi$ at each $x \in [a, b]$. This function is continuous on $[a, b]$, so it is integrable there. Theorem 5 gives $\int_a^b \varphi' \cdot (g \circ \varphi) = G(\varphi(b)) - G(\varphi(a)) = G(\varphi(b))$. $\square$

::: mathlib
`intervalIntegral.integral_deriv_smul_comp` · `Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts`

The integrand is `f' x • (g ∘ f) x`, with a real function `f`, `ContinuousOn f' (uIcc a b)` and `Continuous g`. The function `g` takes values in a real normed space `E`.

<?decl intervalIntegral.integral_deriv_smul_comp?>
:::

### Examples

**Example (A jump).** Let $f = \mathbf{1}_{[0, \infty)}$ and $F(u) = \int_{-1}^u f = \max(u, 0)$. At $b = 1$, $f$ tends to $1$ outside null sets and $F'(1) = 1$, as Theorem 1 says. At $b = 0$, $f$ has no limit outside null sets, and $F$ has the right derivative $1$ and the left derivative $0$, so no derivative.

**Example (A value on a null set).** Let $f = 5 \cdot \mathbf{1}_{\{0\}}$. Then $\int_0^u f = 0$ for all $u$, so the derivative at $0$ is $0$. Theorem 1 gives this value, since $f$ tends to $0$ at $0$ outside null sets. The value $f(0) = 5$ plays no part.

**Example (An unbounded derivative).** Let $f(x) = \sqrt{x}$ on $[0, 1]$. Then $f$ is continuous, $f'(x) = \frac{1}{2\sqrt{x}}$ on $(0, 1)$, and $f'$ is integrable, with $\int_{(\varepsilon, 1]} f' \le 1$ for all $\varepsilon$. Theorem 4 of Section 1 does not apply, because $f'$ is not continuous on $[0, 1]$. Theorem 5 gives $\int_0^1 \frac{dx}{2\sqrt{x}} = 1$.

**Example (Only right derivatives).** Let $f(x) = |x|$ on $[-1, 1]$. Its right derivative is $-1$ for $x < 0$ and $1$ for $x \ge 0$. Theorem 5 gives $\int_{-1}^1 f' = 0 = f(1) - f(-1)$, although $f$ has no derivative at $0$.

**Counterexample (The Cantor function).** The Cantor function $f$ on $[0, 1]$ is continuous and increasing, with $f(0) = 0$ and $f(1) = 1$, and it is constant on each interval of the complement of the Cantor set. So its derivative is $0$ at almost every point. Suppose that it had a finite right derivative at every point of $(0, 1)$. That right derivative would be a limit of continuous difference quotients, so measurable, and $0$ almost everywhere, so integrable with integral $0$. Theorem 5 would give $1 = 0$. So the hypothesis "at each point of $(a, b)$" cannot be weakened to "almost everywhere". At $0$, for example, $f(3^{-n}) / 3^{-n} = (3/2)^n \to \infty$.

### The library around it

The file `Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus` has many forms of Theorem 1. The forms with `_right` and `_left` treat the upper and the lower limit, the forms without `Strict` give `HasDerivAt`, and the forms with `Within` give one sided derivatives, with filters such as `𝓝[≥] b`. For example, `intervalIntegral.integral_hasDerivAt_right` of Section 1 is a consequence of the strict form. The form `intervalIntegral.integral_hasStrictFDerivAt_of_tendsto_ae` gives the strict derivative of Theorem 3. The real case, Step 2 of the proof of Theorem 5, is `intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le_real`, and Step 1 rests on the statement with an inequality, `intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le`.

Common errors of a learner:

- Using `Continuous.deriv_integral` when $f$ is continuous only near $b$. Then Theorem 1 applies, but the lemma does not.
- Dropping the integrability of `f'` in `integral_eq_sub_of_hasDeriv_right_of_le`. Section 1 gives a derivative that is not integrable, and then the integral is $0$.

### Exercises

1. (A) Let $f$ be integrable on $\mathbb{R}$ and continuous at $b$. Show that $u \mapsto \int_u^b f$ has the derivative $-f(b)$ at $b$.
2. (A) Show that $\mathbf{1}_{\mathbb{Q}}$ tends to $0$ at each point outside null sets, and compute the derivative of $u \mapsto \int_0^u \mathbf{1}_{\mathbb{Q}}$.
3. (B) Let $\alpha, \beta : \mathbb{R} \to \mathbb{R}$ be differentiable and $f$ continuous. Use Theorem 3 and the chain rule to compute the derivative of $x \mapsto \int_{\alpha(x)}^{\beta(x)} f$.
4. (B) Compute $\int_0^1 \log x \, dx$ with Corollary 6, where $u = \log$ and $v(x) = x$ on $[\varepsilon, 1]$, and then let $\varepsilon \to 0$.
5. (B) Show that a continuous $f : [a, b] \to \mathbb{R}$ with a right derivative $0$ at each point of $(a, b)$ is constant.
6. (C) Let $f : [a, b] \to \mathbb{R}$ be continuous with a right derivative $f'(x) \ge 0$ at each $x \in (a, b)$. Show that $f$ is increasing, without integrability of $f'$. *Hint:* for $\eta > 0$, show that $f(x) - f(a) + \eta (x - a) \ge 0$ with the supremum argument of Step 1 of Theorem 5.

### Notes and history

The proof of Theorem 5 through a semicontinuous majorant is the standard proof in texts on real analysis. A proof through the differentiation theorem of Section 2 needs more: a continuous function with derivative $0$ almost everywhere need not be constant, as the Cantor function shows. The form with a strict derivative is the one that the inverse function theorem needs.

### Reference

<?reference?>
