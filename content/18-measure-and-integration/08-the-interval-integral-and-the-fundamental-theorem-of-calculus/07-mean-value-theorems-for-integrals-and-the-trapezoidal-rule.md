---
title: Mean value theorems for integrals and the trapezoidal rule
kind: theory
modules:
  - Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
  - Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule
explains:
  E3: [exists_eq_const_mul_intervalIntegral_of_nonneg, exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn, trapezoidal_error_le]
  E2: [exists_eq_const_mul_intervalIntegral_of_ae_nonneg, exists_eq_const_mul_intervalIntegral_of_nonneg_of_monotoneOn, exists_le_const_mul_norm_intervalIntegral_of_nonneg_of_antitoneOn, exists_le_const_mul_norm_intervalIntegral_of_nonneg_of_monotoneOn]
  E1: auto
lower:
  exists_eq_const_mul_intervalIntegral_of_ae_nonneg: "a variant of exists_eq_const_mul_intervalIntegral_of_nonneg with a weight that is nonnegative only almost everywhere"
  exists_eq_const_mul_intervalIntegral_of_nonneg_of_monotoneOn: "the form of exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn for an increasing weight, by the reflection of the interval"
  exists_le_const_mul_norm_intervalIntegral_of_nonneg_of_antitoneOn: "the form of exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn for a function with values in a normed space, with an inequality of norms"
  exists_le_const_mul_norm_intervalIntegral_of_nonneg_of_monotoneOn: "the form of exists_le_const_mul_norm_intervalIntegral_of_nonneg_of_antitoneOn for an increasing weight"
families: []
requires: [V15, V18.C03, V18.C05, V18.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Mean value theorems for integrals and the trapezoidal rule

### Overview

The mean value theorem of differential calculus compares a difference quotient with a value of the derivative. The integral has two theorems of the same kind. The first mean value theorem for integrals says that a weighted integral $\int_a^b f g$ with a nonnegative weight $g$ is a value $f(c)$ times the total weight $\int_a^b g$. The second mean value theorem treats a monotone factor $f$ and a weight $g$ of any sign. It replaces the total weight by the weight $\int_a^\xi g$ of a part of the interval. The second theorem is the tool behind the test of Dirichlet for improper integrals such as $\int_1^\infty \frac{\sin x}{x} \, dx$.

The last part of the section treats a question of numerical analysis: how good is the trapezoidal rule? The answer is an error bound of order $N^{-2}$ for $N$ steps, with the constant $\frac{1}{12}$. The proof writes the error on one step as an integral of $f''$ against a nonnegative weight. This is the same idea as in the first mean value theorem.

Section 3 of this chapter lists these results among the other results on the interval integral. This section proves them. It uses the fundamental theorem of Section 1 and Section 5, dominated convergence from Chapter 5 and the theorem of Fubini from Chapter 6. Throughout, $\int_a^b$ is the interval integral of Section 1, and $[a, b]$ means the closed interval between $a$ and $b$ when the order of $a$ and $b$ is not known.

### Definitions

**Definition (Trapezoidal sum).** Let $f : \mathbb{R} \to \mathbb{R}$, let $a, b$ be real and $N \ge 1$. Put $h = (b - a)/N$ and $x_k = a + k h$ for $k = 0, \dots, N$. The trapezoidal sum of $f$ with $N$ steps is
$$T_N(f) = h \sum_{k=0}^{N-1} \frac{f(x_k) + f(x_{k+1})}{2},$$
and the error of the rule is $E_N(f) = T_N(f) - \int_a^b f$.

On each step, the trapezoidal sum replaces $f$ by the affine function with the same values at the two end points. So the rule is exact for affine functions, and its error measures how far $f$ is from affine. The second derivative measures this, and the error bound below uses it.

::: mathlib
`trapezoidal_integral` · `Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule`

The sum `trapezoidal_integral f N a b` is $T_N(f)$, and `trapezoidal_error f N a b` is $T_N(f) - \int_a^b f$. Mathlib writes the sum with the two end values once and the inner values once each, which is the same number.

<?decl trapezoidal_integral?>
:::

### Theorems and proofs

**Theorem (First mean value theorem for integrals).** Let $\mu$ be a measure on $\mathbb{R}$, let $f$ be continuous on $[a, b]$, and let $g$ be interval integrable between $a$ and $b$ for $\mu$, with $g \ge 0$ on the interval $(\min(a, b), \max(a, b)]$. Then there is $c \in [a, b]$ with
$$\int_a^b f g \, d\mu = f(c) \int_a^b g \, d\mu.$$

*Proof.* If $a$ and $b$ change places, both sides change sign. So let $a \le b$. The function $f$ is continuous on the compact interval $[a, b]$, so it is bounded and measurable there, and it takes a least value $m = f(c_1)$ and a greatest value $M = f(c_2)$. The product $f g$ is integrable on $(a, b]$, since $|f g| \le \max(|m|, |M|) \, g$. Because $g \ge 0$, the inequalities $m g \le f g \le M g$ hold on $(a, b]$. Integrate them and put $I = \int_a^b g \, d\mu \ge 0$:
$$m I \le \int_a^b f g \, d\mu \le M I.$$
If $I = 0$, then $\int_a^b f g \, d\mu = 0$, and every $c$ works. If $I > 0$, the number $\frac{1}{I} \int_a^b f g \, d\mu$ lies between $f(c_1)$ and $f(c_2)$. The intermediate value theorem gives $c$ between $c_1$ and $c_2$ with $f(c)$ equal to this number. $\square$

::: mathlib
`exists_eq_const_mul_intervalIntegral_of_nonneg` · `Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue`

The hypotheses are `ContinuousOn f (uIcc a b)`, `IntervalIntegrable g μ a b` and `0 ≤ g x` for `x ∈ uIoc a b`. The point `c` lies in `uIcc a b`. The measure `μ` is arbitrary, as in the theorem.

<?decl exists_eq_const_mul_intervalIntegral_of_nonneg?>
:::

The proof uses the sign of $g$ only through the integrals of $m g$, $f g$ and $M g$. These integrals do not see a null set.

**Corollary (Weight nonnegative almost everywhere).** The first mean value theorem holds when $g \ge 0$ holds only for $\mu$-almost every point of $(\min(a, b), \max(a, b)]$.

*Proof.* The inequalities $m g \le f g \le M g$ hold almost everywhere on the interval, and that is enough for the inequalities of the integrals. The rest of the proof does not change. $\square$

The second mean value theorem rests on a formula that writes $f$ as an integral of indicator functions, the layer cake formula on an interval.

**Lemma (Layer cake on an interval).** Let $a \le b$, let $f$ be decreasing on $[a, b]$ with $f(b) \ge 0$, and let $g$ be integrable on $[a, b]$ with values in a complete normed space $E$. Put $G(x) = \int_a^x g$. For $0 \le t \le f(a)$, let $c_t$ be the supremum of the set $\{x \in [a, b] : f(x) > t\}$, and $c_t = a$ if this set is empty. Then $t \mapsto G(c_t)$ is integrable on $[0, f(a)]$, and
$$\int_a^b f g = \int_0^{f(a)} G(c_t) \, dt.$$

*Proof.* For $x \in [a, b]$, the value $f(x)$ lies in $[0, f(a)]$, so
$$f(x) = \int_0^{f(a)} \mathbf{1}_{\{t < f(x)\}} \, dt.$$
The function $f$ is measurable on $[a, b]$, because each set $\{x : f(x) > t\}$ is an interval. So the set of pairs $(x, t)$ with $t < f(x)$ is measurable in $[a, b] \times [0, f(a)]$. The function $(x, t) \mapsto \mathbf{1}_{\{t < f(x)\}} g(x)$ has norm at most $\|g(x)\|$, and $\int_a^b \int_0^{f(a)} \|g(x)\| \, dt \, dx = f(a) \int_a^b \|g\| < \infty$. So it is integrable on the product, and the theorem of Fubini of Chapter 6, Section 2 lets the order of integration change:
$$\int_a^b f g = \int_0^{f(a)} \left( \int_{\{x \in (a, b] : f(x) > t\}} g \right) dt.$$
The function $f$ is decreasing, so the set $\{x \in (a, b] : f(x) > t\}$ is an interval with left end $a$ and right end $c_t$, open or closed at $c_t$. A point is a null set, so the inner integral is $G(c_t)$. The theorem of Fubini also gives the integrability of the inner integral as a function of $t$. $\square$

The function $G$ is continuous on $[a, b]$: for $x, y \in [a, b]$, $\|G(x) - G(y)\| \le \int \mathbf{1}_{(\min(x, y), \max(x, y)]} \|g\|$, and this tends to $0$ as $y \to x$ by dominated convergence (Chapter 5). The second mean value theorem combines this continuity with the lemma.

**Theorem (Second mean value theorem, form of Bonnet).** Let $a \le b$, let $f$ be decreasing on $[a, b]$ with $f(b) \ge 0$, and let $g$ be a real function, interval integrable between $a$ and $b$. Then there is $\xi \in [a, b]$ with
$$\int_a^b f g = f(a) \int_a^\xi g.$$

*Proof.* Let $G(x) = \int_a^x g$. By the remark above, $G$ is continuous on $[a, b]$, so it takes a least value $m$ and a greatest value $M$ there. Each $c_t$ of the lemma lies in $[a, b]$, so $m \le G(c_t) \le M$. The lemma gives
$$m f(a) \le \int_a^b f g = \int_0^{f(a)} G(c_t) \, dt \le M f(a).$$
If $f(a) = 0$, then $\int_a^b f g = 0$, and $\xi = a$ works because $G(a) = 0$. If $f(a) > 0$, the number $\frac{1}{f(a)} \int_a^b f g$ lies in $[m, M]$. The intermediate value theorem for the continuous function $G$ on $[a, b]$ gives $\xi$ with $G(\xi)$ equal to this number. $\square$

The theorem needs no continuity and no measurability of $f$: monotonicity gives both the measurability and the layer cake formula. The sign condition $f(b) \ge 0$ is needed. On $[0, 1]$, the function $f(x) = -x$ is decreasing with $f(1) = -1$. For $g = 1$ the left side is $-\frac12$, but $f(0) \int_0^\xi g = 0$ for every $\xi$.

::: mathlib
`exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn` · `Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue`

The hypotheses are `a ≤ b`, `0 ≤ f b`, `AntitoneOn f (Icc a b)` and `IntervalIntegrable g volume a b`. The conclusion gives `ξ ∈ Icc a b` with `∫ x in a..b, f x * g x = f a * ∫ x in a..ξ, g x`. The measure is Lebesgue measure.

<?decl exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn?>
:::

The theorem has a form for an increasing factor and a form for functions with values in a normed space.

**Corollary (Increasing factor).** Let $a \le b$, let $f$ be increasing on $[a, b]$ with $f(a) \ge 0$, and let $g$ be a real function, interval integrable between $a$ and $b$. Then there is $\xi \in [a, b]$ with
$$\int_a^b f g = f(b) \int_\xi^b g.$$

*Proof.* Put $\tilde f(x) = f(a + b - x)$ and $\tilde g(x) = g(a + b - x)$. Then $\tilde f$ is decreasing on $[a, b]$ with $\tilde f(b) = f(a) \ge 0$ and $\tilde f(a) = f(b)$. The substitution $x \mapsto a + b - x$ of Section 1 gives $\int_a^b \tilde f \tilde g = \int_a^b f g$ and $\int_a^{\eta} \tilde g = \int_{a + b - \eta}^b g$. Apply the theorem to $\tilde f$ and $\tilde g$, and put $\xi = a + b - \eta$. $\square$

**Corollary (Values in a normed space).** Let $a \le b$, let $f$ be decreasing on $[a, b]$ with $f(b) \ge 0$, and let $g$ be interval integrable with values in a normed space $E$. Then there is $\xi \in [a, b]$ with
$$\Big\| \int_a^b f g \Big\| \le f(a) \Big\| \int_a^\xi g \Big\|.$$
If $f$ is increasing with $f(a) \ge 0$, there is $\xi$ with $\| \int_a^b f g \| \le f(b) \| \int_\xi^b g \|$.

*Proof.* If $E$ is not complete, the integrals are $0$ by the convention of Chapter 5, and $\xi = a$ works. Let $E$ be complete. The norm $\|G\|$ is continuous on $[a, b]$ and takes its greatest value at some $\xi$. The lemma gives $\| \int_a^b f g \| \le \int_0^{f(a)} \|G(c_t)\| \, dt \le f(a) \|G(\xi)\|$. The increasing case follows by the reflection of the last corollary. $\square$

The error of the trapezoidal rule on one step is an integral of $f''$ against a nonnegative weight. In the rest of the section, a derivative on a closed interval means a derivative within the interval, so it is one sided at the end points.

**Lemma (Error on one step).** Let $\alpha < \beta$ and $h = \beta - \alpha$. Let $f$ have a derivative $f'$ on $[\alpha, \beta]$, let $f'$ have a derivative $f''$ on $[\alpha, \beta]$, and let $|f''| \le \zeta$. Put $w(x) = \frac12 (x - \alpha)(\beta - x)$. Then
$$\frac{h}{2} \big( f(\alpha) + f(\beta) \big) - \int_\alpha^\beta f = \int_\alpha^\beta w f'', \qquad \text{so} \qquad \Big| \frac{h}{2} \big( f(\alpha) + f(\beta) \big) - \int_\alpha^\beta f \Big| \le \frac{\zeta h^3}{12}.$$

*Proof.* The function $f''$ is measurable on $[\alpha, \beta)$, as a limit of the difference quotients $n (f'(x + 1/n) - f'(x))$ of the continuous function $f'$. It is bounded, so it is integrable on $[\alpha, \beta]$. Let $m = \frac12 (\alpha + \beta)$. Then $w(\alpha) = w(\beta) = 0$ and $w'(x) = m - x$.

First, the function $w f'$ is continuous on $[\alpha, \beta]$, with the derivative $w' f' + w f''$, a bounded measurable function. Theorem 5 of Section 5 gives $\int_\alpha^\beta (w' f' + w f'') = w(\beta) f'(\beta) - w(\alpha) f'(\alpha) = 0$, so
$$\int_\alpha^\beta w f'' = -\int_\alpha^\beta (m - x) f'(x) \, dx.$$
Second, the function $(m - x) f(x)$ has the continuous derivative $-f(x) + (m - x) f'(x)$. The fundamental theorem of Section 1 gives
$$\int_\alpha^\beta (m - x) f'(x) \, dx = (m - \beta) f(\beta) - (m - \alpha) f(\alpha) + \int_\alpha^\beta f = -\frac{h}{2} \big( f(\alpha) + f(\beta) \big) + \int_\alpha^\beta f.$$
The two equations give the formula. For the bound, $w \ge 0$ on $[\alpha, \beta]$, so $|\int_\alpha^\beta w f''| \le \zeta \int_\alpha^\beta w$. With the substitution $x = \alpha + h s$,
$$\int_\alpha^\beta w = \frac{h^3}{2} \int_0^1 s (1 - s) \, ds = \frac{h^3}{2} \cdot \frac{1}{6} = \frac{h^3}{12}. \qquad \square$$

**Theorem (Error of the trapezoidal rule).** Let $f$ have a derivative $f'$ on $[a, b]$, let $f'$ have a derivative $f''$ on $[a, b]$, and let $|f''| \le \zeta$ there. Then for every $N \ge 1$,
$$\Big| T_N(f) - \int_a^b f \Big| \le \frac{|b - a|^3 \, \zeta}{12 N^2}.$$

*Proof.* If $a$ and $b$ change places, the step $h$ changes sign and the points $x_k$ are the same points in the reverse order. So $T_N(f)$ changes sign, and so does $\int_a^b f$. Thus let $a < b$; for $a = b$ both sides are $0$. Let $h = (b - a)/N$. On each step $[x_k, x_{k+1}]$, the derivatives within the step agree with the derivatives within $[a, b]$, because a derivative within an interval with nonempty interior is unique. The additivity of Section 1 gives
$$T_N(f) - \int_a^b f = \sum_{k=0}^{N-1} \Big( \frac{h}{2} \big( f(x_k) + f(x_{k+1}) \big) - \int_{x_k}^{x_{k+1}} f \Big).$$
By the lemma, each term has absolute value at most $\frac{\zeta h^3}{12}$. So the sum has absolute value at most $N \cdot \frac{\zeta h^3}{12} = \frac{\zeta (b - a)^3}{12 N^2}$. $\square$

::: mathlib
`trapezoidal_error_le` · `Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule`

The hypotheses are `DifferentiableOn ℝ f (uIcc a b)`, `DifferentiableOn ℝ (derivWithin f (uIcc a b)) (uIcc a b)` and a bound `|iteratedDerivWithin 2 f (uIcc a b) x| ≤ ζ` for all `x`. The conclusion is `|trapezoidal_error f N a b| ≤ |b - a| ^ 3 * ζ / (12 * N ^ 2)` for `0 < N`. The form `trapezoidal_error_le_of_c2` asks for a function of class $C^2$ instead.

<?decl trapezoidal_error_le?>
:::

### Examples

**Example (A first mean value).** Let $f(x) = x^2$ and $g(x) = x$ on $[0, 1]$. Then $\int_0^1 f g = \int_0^1 x^3 \, dx = \frac14$ and $\int_0^1 g = \frac12$. The first mean value theorem gives $c \in [0, 1]$ with $c^2 \cdot \frac12 = \frac14$, and indeed $c = 1/\sqrt{2}$ is the only such point.

**Counterexample (A weight of both signs).** Let $f(x) = x$ and $g(x) = x$ on $[-1, 1]$. Then $\int_{-1}^1 f g = \frac23$, but $\int_{-1}^1 g = 0$, so $f(c) \int_{-1}^1 g = 0$ for every $c$. The sign condition on $g$ is necessary.

**Example (The integral of $\sin x / x$).** Let $1 \le A < B$, $f(x) = 1/x$ and $g = \sin$ on $[A, B]$. The function $f$ is decreasing and positive. The theorem of Bonnet gives $\xi \in [A, B]$ with
$$\int_A^B \frac{\sin x}{x} \, dx = \frac{1}{A} \int_A^\xi \sin x \, dx = \frac{\cos A - \cos \xi}{A},$$
so $|\int_A^B \frac{\sin x}{x} \, dx| \le \frac{2}{A}$. Thus $F(B) = \int_1^B \frac{\sin x}{x} \, dx$ satisfies the criterion of Cauchy as $B \to \infty$, and it has a limit. The function $\frac{\sin x}{x}$ is not integrable on $(1, \infty)$, so the limit is an improper integral in the sense of a limit, not a Lebesgue integral. The first mean value theorem does not apply here, because $\sin$ changes sign.

**Example (The constant $\frac{1}{12}$ is sharp).** Let $f(x) = x^2$ on $[0, 1]$, so $f'' = 2$ and $\zeta = 2$. With $h = 1/N$,
$$T_N(f) = \frac{h^3}{2} \sum_{k=0}^{N-1} \big( k^2 + (k+1)^2 \big) = \frac{h^3}{2} \Big( \frac{N(N+1)(2N+1)}{3} - N^2 \Big) = \frac{2N^2 + 1}{6N^2}.$$
So $T_N(f) - \int_0^1 f = \frac{2N^2 + 1}{6N^2} - \frac13 = \frac{1}{6N^2}$. The theorem gives the bound $\frac{2}{12 N^2} = \frac{1}{6N^2}$. The bound is an equality, so the constant cannot be smaller.

### The library around it

The two files of this section are `Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue` and `Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule`. The forms of the mean value theorems have these names:

- `exists_eq_const_mul_intervalIntegral_of_ae_nonneg`: the first mean value theorem with `0 ≤ g x` for `μ.restrict (uIoc a b)`-almost every `x`, the corollary on weights nonnegative almost everywhere.
- `exists_eq_const_mul_intervalIntegral_of_nonneg_of_monotoneOn`: for `MonotoneOn f (Icc a b)` with `0 ≤ f a`, some `ξ ∈ Icc a b` gives `∫ x in a..b, f x * g x = f b * ∫ x in ξ..b, g x`.
- `exists_le_const_mul_norm_intervalIntegral_of_nonneg_of_antitoneOn`: for `AntitoneOn f (Icc a b)` with `0 ≤ f b` and `g` with values in a normed space, some `ξ` gives `‖∫ x in a..b, f x • g x‖ ≤ f a * ‖∫ x in a..ξ, g x‖`.
- `exists_le_const_mul_norm_intervalIntegral_of_nonneg_of_monotoneOn`: the same for an increasing `f` with `0 ≤ f a`, with `f b` and the integral from `ξ` to `b`.

The error is written `trapezoidal_error f N a b`, and the sum of the errors over the steps is `sum_trapezoidal_error_adjacent_intervals`. Mathlib proves the bound on one step with the same weight $w$ as the lemma above.

Common errors of a learner:

- Applying the first mean value theorem with a weight of both signs. The counterexample above shows that the conclusion fails.
- Forgetting `0 ≤ f b` in the theorem of Bonnet. A decreasing function that becomes negative breaks the layer cake formula.
- Reading the bound of `trapezoidal_error_le` as a bound for one step. It is the bound for the whole interval.

### Exercises

1. (A) Find the point $c$ of the first mean value theorem for $f(x) = e^x$ and $g = 1$ on $[0, 1]$.
2. (A) Let $f = \mathbf{1}_{[1/2, 1]}$ and $g = 1$ on $[0, 1]$. Show that no $c$ satisfies the conclusion of the first mean value theorem. Which hypothesis fails?
3. (A) Show that $T_N(f) = \int_a^b f$ for every affine function $f$, directly and with the lemma on one step.
4. (B) Compute $T_N(f)$ for $f(x) = x^3$ on $[0, 1]$. Show that the error is $\frac{1}{4N^2}$ and compare it with the bound of the theorem.
5. (B) Let $f$ be convex on $[a, b]$ with two derivatives there. Show that $T_N(f) \ge \int_a^b f$ for $a < b$.
6. (B) Prove the test of Dirichlet: let $f$ be decreasing on $[a, \infty)$ with $f(x) \to 0$, and let $|\int_a^x g| \le K$ for all $x \ge a$. Show that $\int_a^B f g$ has a limit as $B \to \infty$.
7. (C) Let $f$ be decreasing and nonnegative on $[a, b]$. Show that $|\int_a^b f(x) \sin(\lambda x) \, dx| \le \frac{2 f(a)}{\lambda}$ for $\lambda > 0$.

### Notes and history

The form of the second mean value theorem with the value $f(a)$ carries the name of Bonnet. Another form, for a decreasing $f$ of any sign, gives $\int_a^b f g = f(a) \int_a^\xi g + f(b) \int_\xi^b g$, and it follows from the form of this section applied to $f - f(b)$. The trapezoidal rule is the simplest of the rules of Newton and Cotes. The weight $w$ of the lemma on one step is the Peano kernel of the rule.

### Reference

<?reference?>
