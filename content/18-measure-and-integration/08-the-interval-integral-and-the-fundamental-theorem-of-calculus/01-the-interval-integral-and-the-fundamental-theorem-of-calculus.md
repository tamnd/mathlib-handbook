---
title: The interval integral and the fundamental theorem of calculus
kind: theory
modules:
  - Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
  - Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
  - Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
  - Mathlib.MeasureTheory.Integral.IntegralEqImproper
  - Mathlib.Analysis.SpecialFunctions.Integrals.Basic
  - Mathlib.Analysis.SpecialFunctions.Integrals.Log
  - Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
explains:
  E3: [intervalIntegral, IntervalIntegrable, intervalIntegral.integral_add_adjacent_intervals, intervalIntegral.integral_hasDerivAt_right, intervalIntegral.integral_eq_sub_of_hasDerivAt, MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto]
  E2: [intervalIntegrable_iff, intervalIntegral.integral_of_le, intervalIntegral.integral_same, intervalIntegral.integral_symm, intervalIntegral.integral_const, intervalIntegral.norm_integral_le_integral_norm, Continuous.intervalIntegrable, intervalIntegral.integral_comp_mul_deriv, integrableOn_Ioi_rpow_iff, integral_Ioi_rpow_of_lt, integral_exp_neg_Ioi_zero, integral_pow, integral_inv_one_add_sq, integral_Ioi_inv_one_add_sq, MeasureTheory.intervalIntegral_tendsto_integral_Ioi, MeasureTheory.AECover.lintegral_tendsto_of_countably_generated, MeasureTheory.AECover.integral_tendsto_of_countably_generated, MeasureTheory.AECover.integrable_of_integral_norm_tendsto, MeasureTheory.integrableOn_Ioi_deriv_of_nonneg, MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg, MeasureTheory.tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi, MeasureTheory.tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi, MeasureTheory.integral_deriv_smul_comp_Ioi]
  E1: auto
lower:
  MeasureTheory.AECover.lintegral_tendsto_of_countably_generated: "the form of MeasureTheory.AECover.integral_tendsto_of_countably_generated for the lower Lebesgue integral of a nonnegative function"
  MeasureTheory.AECover.integral_tendsto_of_countably_generated: "the dominated convergence theorem for an exhaustion by sets, the general form of the limit step in the proof of MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto"
  MeasureTheory.AECover.integrable_of_integral_norm_tendsto: "the integrability test for improper integrals over an exhaustion, a tool to check the hypothesis of MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto"
  MeasureTheory.integrableOn_Ioi_deriv_of_nonneg: "the integrability half of MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg"
  MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg: "a variant of MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto that replaces the integrability of the derivative by its sign"
  MeasureTheory.tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi: "a converse step to MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto: an integrable derivative gives a limit at infinity"
  MeasureTheory.tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi: "a corollary of MeasureTheory.tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi for an integrable function"
  MeasureTheory.integral_deriv_smul_comp_Ioi: "the form of intervalIntegral.integral_deriv_smul_comp on a half line"
families: []
requires: [V15, V18.C03, V18.C05]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The interval integral and the fundamental theorem of calculus

### Overview

This section defines $\int_a^b f$ as a Bochner integral over an interval, with a sign when $b < a$, so that additivity holds in all orders. It proves the two forms of the fundamental theorem of calculus: the derivative of an integral in its upper limit, and an integral computed from a primitive. Integration by parts, substitution and improper integrals on half lines follow in short.

### Definitions

Let $\lambda$ be Lebesgue measure on $\mathbb{R}$ (Chapter 3), let $E$ be a complete normed space and let $f : \mathbb{R} \to E$.

**Definition (Interval integrable).** The function $f$ is interval integrable between $a$ and $b$ if $f$ is integrable on $(\min(a, b), \max(a, b)]$.

**Definition (Interval integral).** For real $a$ and $b$,
$$\int_a^b f = \int_{(a, b]} f \, d\lambda - \int_{(b, a]} f \, d\lambda.$$

One of the two sets is empty. Thus $\int_a^b f = \int_{(a, b]} f$ when $a \le b$, and $\int_b^a f = -\int_a^b f$ for all $a$ and $b$. A point has measure $0$, so the choice of $(a, b]$ in place of $[a, b]$ does not change the value.

### Theorems and proofs

**Proposition 1 (Rules).** For all $a$, $b$ and a constant $c \in E$:

1. $\int_a^a f = 0$ and $\int_b^a f = -\int_a^b f$;
2. $\int_a^b c = (b - a)c$;
3. $\| \int_a^b f \| \le |\int_a^b \|f\||$;
4. a continuous function is interval integrable between all $a$ and $b$.

*Proof.* Items 1 and 2 follow from the definition and $\lambda((a, b]) = b - a$. Item 3 is the norm inequality of Chapter 5. For item 4, a continuous function is bounded on a compact interval, which has finite measure. $\square$

**Theorem 2 (Additivity).** If $f$ is interval integrable between $a$ and $b$ and between $b$ and $c$, then
$$\int_a^b f + \int_b^c f = \int_a^c f.$$

*Proof.* First let $a \le b \le c$. The sets $(a, b]$ and $(b, c]$ are disjoint with union $(a, c]$, and $f$ is integrable on both. Additivity of the integral over disjoint sets (Chapter 5) gives the formula. The other orders of $a$, $b$ and $c$ reduce to this one with item 1 of Proposition 1. $\square$

**Theorem 3 (Fundamental theorem of calculus, first form).** Let $f$ be interval integrable between $a$ and $b$, and continuous at $b$. Let $F(u) = \int_a^u f$. Then $F$ has the derivative $f(b)$ at $b$.

*Proof.* Let $\varepsilon > 0$. Continuity at $b$ gives $\delta > 0$ with $\|f(x) - f(b)\| \le \varepsilon$ for $|x - b| < \delta$. Then $f$ is bounded near $b$. With measurability of $f$ near $b$, it is interval integrable between $b$ and $b + h$ for $|h| < \delta$. By Theorem 2 and item 2 of Proposition 1,
$$F(b + h) - F(b) - h f(b) = \int_b^{b + h} (f(x) - f(b)) \, dx.$$
By item 3, the norm of the right side is at most $\varepsilon |h|$. Thus $\|F(b + h) - F(b) - h f(b)\| \le \varepsilon |h|$ for $|h| < \delta$, which is the definition of the derivative from Volume 15, Chapter 3. $\square$

Mathlib states this measurability as a hypothesis. It is true for continuous $f$. When $f$ is continuous everywhere, the result is `Continuous.deriv_integral`. Section 5 of this chapter proves `Continuous.deriv_integral` in full.

**Theorem 4 (Fundamental theorem of calculus, second form).** Let $f$ be differentiable at all points of $[a, b]$, with derivative $f'$, and let $f'$ be continuous on $[a, b]$. Then
$$\int_a^b f' = f(b) - f(a).$$

*Proof.* Take $E = \mathbb{R}$; for a general $E$ apply the result to $\ell \circ f$ for each continuous linear functional $\ell$. Let $G(x) = \int_a^x f' - f(x)$ for $x \in [a, b]$. By Theorem 3, applied to $f'$ extended continuously outside $[a, b]$, the function $G$ has derivative $f'(x) - f'(x) = 0$ at each point of $(a, b)$. $G$ is continuous on $[a, b]$, because both terms are. By the mean value theorem (Volume 15, Chapter 3), $G$ is constant on $[a, b]$. Then $G(b) = G(a) = -f(a)$, which is the claim. $\square$

Mathlib asks only that $f'$ be interval integrable, and Section 5 of this chapter proves this form. Its proof bounds $f'$ above by a lower semicontinuous function with a near integral, from the theorem of Vitali and Carathéodory. The counterexample below shows that integrability of $f'$ is necessary.

**Corollary 5 (Integration by parts).** Let $u$ and $v$ have derivatives $u'$ and $v'$ at each point of $[a, b]$, with $u'$ and $v'$ continuous on $[a, b]$. Then
$$\int_a^b u v' = u(b)v(b) - u(a)v(a) - \int_a^b u' v.$$

*Proof.* The product $uv$ has the derivative $u'v + uv'$, which is continuous on $[a, b]$ because $u$, $v$, $u'$ and $v'$ are. Apply the second form to $uv$ and use the linearity of the integral. $\square$

Section 5 of this chapter proves the form with interval integrable $u'$ and $v'$, `intervalIntegral.integral_mul_deriv_eq_deriv_mul`, in full.

**Corollary 6 (Substitution).** Let $\varphi$ have a derivative $\varphi'$ at each point of $[a, b]$, with $\varphi'$ continuous on $[a, b]$, and let $g$ be continuous. Then
$$\int_a^b g(\varphi(x)) \varphi'(x) \, dx = \int_{\varphi(a)}^{\varphi(b)} g.$$

*Proof.* Let $G(y) = \int_{\varphi(a)}^y g$. By the first form, $G' = g$. By the chain rule, $(G \circ \varphi)' = (g \circ \varphi)\varphi'$, a continuous function. The second form gives $\int_a^b (g \circ \varphi)\varphi' = G(\varphi(b)) - G(\varphi(a)) = \int_{\varphi(a)}^{\varphi(b)} g$. $\square$

**Theorem 7 (Improper integrals).** Let $f$ be continuous on $[a, \infty)$ and differentiable on $(a, \infty)$, with derivative $f'$ integrable on $(a, \infty)$. If $f(x) \to m$ as $x \to \infty$, then
$$\int_{(a, \infty)} f' \, d\lambda = m - f(a).$$

*Proof.* For $n > a$, Mathlib's form of Theorem 4 gives $\int_a^n f' = f(n) - f(a)$. The functions $f' \mathbf{1}_{(a, n]}$ converge to $f' \mathbf{1}_{(a, \infty)}$ and are dominated by $|f'|$. By dominated convergence (Chapter 5), $\int_a^n f' \to \int_{(a, \infty)} f'$. The right side tends to $m - f(a)$. $\square$

Theorem 7 is one of a family of results on improper integrals. The general results use an *exhaustion*: a family of measurable sets $\varphi_i$, indexed along a filter $l$, such that almost every point lies in $\varphi_i$ for all $i$ far enough along $l$. The intervals $(a, n]$ for $n \to \infty$ form an exhaustion of $(a, \infty)$. A filter is *countably generated* if it has a countable base, as the filter of $n \to \infty$ has. Then a function tends to a limit along $l$ if it tends to that limit along each sequence $i_n$ that tends to $l$.

**Proposition (Limits over an exhaustion).** Let $(\varphi_i)$ be an exhaustion of $X$ for $\mu$ along a countably generated filter $l$.

1. For a measurable $f : X \to [0, \infty]$, $\int_{\varphi_i} f \, d\mu \to \int_X f \, d\mu$ along $l$.
2. For an integrable $f : X \to E$, $\int_{\varphi_i} f \, d\mu \to \int_X f \, d\mu$ along $l$.
3. Let $l$ be a proper filter. If $f$ is integrable on each $\varphi_i$ and $\int_{\varphi_i} \|f\| \, d\mu \to I < \infty$ along $l$, then $f$ is integrable on $X$.

*Proof.* Let $i_n$ be a sequence that tends to $l$. Then $\mathbf{1}_{\varphi_{i_n}} \to 1$ almost everywhere. For 1, the lemma of Fatou (Chapter 4) gives $\int f \le \liminf_n \int_{\varphi_{i_n}} f$, and $\int_{\varphi_{i_n}} f \le \int f$ for each $n$. For 2, apply dominated convergence (Chapter 5) to $\mathbf{1}_{\varphi_{i_n}} f$, dominated by $\|f\|$. For 3, the function $f$ is almost everywhere strongly measurable, because almost every point lies in one of the countably many sets $\varphi_{i_n}$. The lemma of Fatou gives $\int \|f\| \le \liminf_n \int_{\varphi_{i_n}} \|f\| = I$. $\square$

The next result removes the hypothesis of integrability from Theorem 7 when the derivative has a sign. Then integrability is a consequence.

**Proposition (Nonnegative derivatives).** Let $g : [a, \infty) \to \mathbb{R}$ be continuous at $a$ from the right, with a derivative $g'(x) \ge 0$ at each $x > a$, and let $g(x) \to l$ as $x \to \infty$. Then $g'$ is integrable on $(a, \infty)$, and
$$\int_{(a, \infty)} g' \, d\lambda = l - g(a).$$

*Proof idea.* The function $g$ is increasing by the mean value theorem, so $g \le l$. On a bounded interval $[a, b]$, the difference quotients of $g$ are nonnegative, and the lemma of Fatou bounds $\int_a^b g'$ by $g(b) - g(a)$. So $g'$ is integrable on $[a, b]$, and Theorem 5 of Section 5 gives $\int_a^b g' = g(b) - g(a) \le l - g(a)$. Monotone convergence as $b \to \infty$ gives the integrability on $(a, \infty)$, and Theorem 7 gives the value. $\square$

An integrable derivative also forces the function to have a limit at infinity. This is a converse to Theorem 7.

**Proposition (Limits from integrable derivatives).** Let $f : \mathbb{R} \to E$ have a derivative $f'(x)$ at each $x > a$, with $f'$ integrable on $(a, \infty)$.

1. If $E$ is complete, then $f(x)$ has a limit as $x \to \infty$.
2. If $f$ is also integrable on $(a, \infty)$, then $f(x) \to 0$ as $x \to \infty$.

*Proof.* For $a < x < y$, Theorem 5 of Section 5 gives $f(y) - f(x) = \int_x^y f'$. So $\|f(y) - f(x)\| \le \int_{(x, \infty)} \|f'\|$, and the right side tends to $0$ as $x \to \infty$ by dominated convergence. Thus $f$ satisfies the criterion of Cauchy at infinity, and 1 follows. For 2, work in the completion of $E$, and let $c$ be the limit. If $c \ne 0$, then $\|f\| \ge \|c\|/2$ on some interval $(b, \infty)$, and $\int_{(a, \infty)} \|f\| = \infty$. So $c = 0$. $\square$

The substitution rule of Section 5 also has a form on a half line.

**Proposition (Substitution on a half line).** Let $f : [a, \infty) \to \mathbb{R}$ be continuous, with $f(x) \to \infty$ as $x \to \infty$ and a right derivative $f'(x)$ at each $x > a$. Let $g : \mathbb{R} \to E$ be continuous on $f((a, \infty))$ and integrable on $f([a, \infty))$, and let $f' \cdot (g \circ f)$ be integrable on $[a, \infty)$. Then
$$\int_{(a, \infty)} f'(x) \, g(f(x)) \, dx = \int_{(f(a), \infty)} g(u) \, du.$$

*Proof idea.* For $b > a$, the substitution rule of Section 5 gives $\int_a^b f' \cdot (g \circ f) = \int_{f(a)}^{f(b)} g$. As $b \to \infty$, the left side tends to the left side of the claim by dominated convergence. Since $f(b) \to \infty$ and $g$ is integrable on $[f(a), \infty)$, the right side tends to $\int_{(f(a), \infty)} g$. $\square$

### Examples

**Example (Three integrals).** By Theorem 4 with $f(x) = x^{n+1}/(n+1)$, $\int_a^b x^n \, dx = \frac{b^{n+1} - a^{n+1}}{n + 1}$. Let $s < -1$ and $c > 0$. The function $f(x) = x^{s+1}/(s+1)$ tends to $0$ at $\infty$, and $f' = x^s$ is positive. Its integral on $(c, n]$ is $f(n) - f(c) \le -f(c)$, so $x^s$ is integrable on $(c, \infty)$ by monotone convergence, and Theorem 7 gives $\int_{(c, \infty)} x^s \, dx = -\frac{c^{s+1}}{s+1}$. With $f = -e^{-x}$ the same argument gives $\int_{(0, \infty)} e^{-x} \, dx = 1$. With $f = \arctan$, whose derivative $\frac{1}{1 + x^2}$ is given in Volume 15, Chapter 6, $\int_{(0, \infty)} \frac{dx}{1 + x^2} = \frac{\pi}{2}$.

**Counterexample (A derivative that is not integrable).** Let $f(x) = x^2 \sin(x^{-2})$ for $x \ne 0$ and $f(0) = 0$. Then $f$ is differentiable at every point of $[0, 1]$, with $f'(0) = 0$, because $|f(h)| \le h^2$. For $x \ne 0$, $f'(x) = 2x \sin(x^{-2}) - 2x^{-1}\cos(x^{-2})$. Let $b_k = (2k\pi)^{-1/2}$ and $a_k = (2k\pi + \pi/2)^{-1/2}$ for $k \ge 1$. The intervals $[a_k, b_k]$ are disjoint and do not contain $0$, so $f'$ is continuous on them. Theorem 4 gives
$$\int_{a_k}^{b_k} |f'| \ge |f(b_k) - f(a_k)| = a_k^2 = \frac{1}{2k\pi + \pi/2}.$$
The sum over $k$ diverges, so $f'$ is not integrable on $[0, 1]$. In Mathlib the integral of a function that is not integrable is $0$. Thus `∫ x in 0..1, deriv f x` is $0$, but $f(1) - f(0) = \sin 1 \ne 0$. The hypothesis of integrability in `integral_eq_sub_of_hasDerivAt` is necessary.

### The library around it

Lean writes $\int_a^b f$ as `∫ x in a..b, f x`, notation for `intervalIntegral f a b volume`; any measure on $\mathbb{R}$ can replace `volume`. The rules of Proposition 1 are `intervalIntegral.integral_same`, `intervalIntegral.integral_symm`, `intervalIntegral.integral_const` and `intervalIntegral.norm_integral_le_integral_norm`. The lemma `intervalIntegral.integral_of_le` rewrites the integral as a set integral on `Ioc a b` when `a ≤ b`, and `intervalIntegrable_iff` gives `IntervalIntegrable` as integrability on `Ι a b`, the interval $(\min, \max]$.

::: mathlib
`intervalIntegral.integral_eq_sub_of_hasDerivAt` · `Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus`

The second form of the fundamental theorem, with derivatives on `uIcc a b` and an interval integrable derivative.

<?decl intervalIntegral.integral_eq_sub_of_hasDerivAt?>
:::

::: mathlib
`intervalIntegral.integral_hasDerivAt_right` · `Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus`

The first form. The hypothesis `StronglyMeasurableAtFilter f (𝓝 b)` asks for measurability of $f$ near $b$.

<?decl intervalIntegral.integral_hasDerivAt_right?>
:::

Integration by parts is `intervalIntegral.integral_mul_deriv_eq_deriv_mul`, for functions with values in a normed algebra. Substitution is `intervalIntegral.integral_comp_mul_deriv`, for real functions. The index of this edition has no declaration for `intervalIntegral.integral_comp_smul_deriv`.

The computed integrals live in `Mathlib.Analysis.SpecialFunctions.Integrals.Basic`: `integral_pow`, `integral_exp`, `integral_sin`, `integral_inv_one_add_sq` (the value $\arctan b - \arctan a$) and others. The file `Mathlib.Analysis.SpecialFunctions.Integrals.Log` computes an integral with a singular integrand: `integral_log_sin_zero_pi` gives $\int_0^\pi \log(\sin x) \, dx = -\pi \log 2$, and `integral_log_sin_zero_pi_div_two` gives the value $-\frac{\pi}{2} \log 2$ on $[0, \pi/2]$. Improper integrals use `MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto` and `MeasureTheory.intervalIntegral_tendsto_integral_Ioi`. The values of the first example are `integral_Ioi_rpow_of_lt`, `integral_exp_neg_Ioi_zero` and `integral_Ioi_inv_one_add_sq`, and `integrableOn_Ioi_rpow_iff` states that $x^s$ is integrable on $(t, \infty)$ with $t > 0$ if and only if $s < -1$.

The exhaustions of the proposition on limits are `MeasureTheory.AECover μ l φ`. The other improper integrals of this section have these names:

- `MeasureTheory.AECover.lintegral_tendsto_of_countably_generated`: for an `AECover` along a countably generated filter and an `AEMeasurable` function `f` to `ENNReal`, the lower integrals over `φ i` tend to the lower integral of `f`.
- `MeasureTheory.AECover.integral_tendsto_of_countably_generated`: the same for the Bochner integral of an integrable `f`.
- `MeasureTheory.AECover.integrable_of_integral_norm_tendsto`: if `f` is integrable on each `φ i` and the integrals of `‖f‖` over `φ i` tend to a real `I`, then `f` is integrable.
- `MeasureTheory.integrableOn_Ioi_deriv_of_nonneg`: a nonnegative derivative of a function with a limit at infinity is integrable on `Ioi a`.
- `MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg`: under the same hypotheses, the integral of `g'` on `Ioi a` is `l - g a`.
- `MeasureTheory.tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi`: in a complete space, a function with an integrable derivative on `Ioi a` tends to `Filter.limUnder` of `f` at `atTop`.
- `MeasureTheory.tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi`: a function that is integrable on `Ioi a`, with an integrable derivative there, tends to `0`. It needs no completeness.
- `MeasureTheory.integral_deriv_smul_comp_Ioi`: the substitution on a half line, with `f' x • (g ∘ f) x` and the integral of `g` on `Ioi (f a)`.

::: mathlib
`MeasureTheory.ContinuousOn.hasBoxIntegral` · `Mathlib.Analysis.BoxIntegral.Integrability`

`BoxIntegral` defines integrals as limits of Riemann sums over boxes. For a continuous function the two integrals agree.

<?decl MeasureTheory.ContinuousOn.hasBoxIntegral?>
:::

Common errors of a learner:

- The order of the limits matters: `∫ x in 1..0, x` is $-\frac{1}{2}$.
- An integral of a function that is not integrable is $0$, so a computation that drops the integrability hypothesis can give a false value without an error.
- `deriv f` is $0$ at points where $f$ is not differentiable. Use `HasDerivAt` hypotheses, not `deriv`, when the derivative is not known to exist.

### Exercises

1. (A) Compute $\int_{-1}^{2} (3x^2 - 2x) \, dx$ with Theorem 4.
2. (A) Show that $\int_a^b f + \int_b^a f = 0$ for all $a$, $b$ and all $f$, also when $f$ is not interval integrable.
3. (A) Use integration by parts to compute $\int_0^1 x e^x \, dx$.
4. (B) Show that $\int_0^\pi \sin^2 x \, dx = \frac{\pi}{2}$. *Hint:* integrate $\sin \cdot \sin$ by parts and use $\sin^2 + \cos^2 = 1$.
5. (B) Let $f$ be continuous and let $\alpha$ and $\beta$ be differentiable. Compute the derivative of $x \mapsto \int_{\alpha(x)}^{\beta(x)} f$. *Hint:* write the integral as $F(\beta(x)) - F(\alpha(x))$ with $F(u) = \int_0^u f$.
6. (B) Show that $\int_{(0, 1]} x^s \, dx = \frac{1}{s + 1}$ for $s > -1$. *Hint:* use Theorem 4 on $[\varepsilon, 1]$ and monotone convergence as $\varepsilon \to 0$.
7. (C) Let $f$ be integrable on $\mathbb{R}$ and $F(u) = \int_0^u f$. Show that $F$ is uniformly continuous. *Hint:* $|F(v) - F(u)| \le \int_{(u, v]} |f|$, and $\int_A |f| \le N \lambda(A) + \int_{\{|f| > N\}} |f|$, where the last term is small for large $N$ by dominated convergence.

### Notes and history

Lebesgue showed that the second form holds with his integral for a bounded derivative. Mathlib proves the form with an integrable derivative by semicontinuous approximation, not by the differentiation theorem of Section 2.

The interval integral, the fundamental theorem and integration by parts in Mathlib are by Yury Kudryashov, Patrick Massot and Sébastien Gouëzel. The improper integrals in `Mathlib.MeasureTheory.Integral.IntegralEqImproper` are by Anatole Dedecker and Bhavik Mehta. The computed integrals in `Mathlib.Analysis.SpecialFunctions.Integrals.Basic` are by Benjamin Davidson, and those in `Mathlib.Analysis.SpecialFunctions.ImproperIntegrals` by David Loeffler.

### Reference

<?reference?>
