---
title: Binary and q-ary entropy
kind: theory
modules:
  - Mathlib.Analysis.SpecialFunctions.BinaryEntropy
explains:
  E3: [Real.binEntropy]
  E2: [Real.qaryEntropy, Real.binEntropy_continuous, Real.qaryEntropy_continuous, Real.hasDerivAt_binEntropy, Real.hasDerivAt_qaryEntropy, Real.binEntropy_strictMonoOn, Real.binEntropy_strictAntiOn, Real.qaryEntropy_strictMonoOn, Real.qaryEntropy_strictAntiOn, Real.strictConcave_binEntropy, Real.strictConcaveOn_qaryEntropy]
  E1: auto
lower:
  Real.qaryEntropy: "the generalization of Real.binEntropy by one linear term p log(q - 1); each property follows from the property of Real.binEntropy"
  Real.binEntropy_continuous: "a regularity property of Real.binEntropy, from the continuity of Real.negMulLog"
  Real.qaryEntropy_continuous: "the form of Real.binEntropy_continuous for Real.qaryEntropy, with one more linear term"
  Real.hasDerivAt_binEntropy: "the derivative of Real.binEntropy by the chain rule from Real.hasDerivAt_negMulLog; a step of the monotonicity"
  Real.hasDerivAt_qaryEntropy: "the form of Real.hasDerivAt_binEntropy for Real.qaryEntropy, with one more constant term"
  Real.binEntropy_strictMonoOn: "the case q = 2 of Real.qaryEntropy_strictMonoOn, a step of the bound Real.binEntropy_le_log_two"
  Real.binEntropy_strictAntiOn: "the case q = 2 of Real.qaryEntropy_strictAntiOn, a step of the bound Real.binEntropy_le_log_two"
  Real.qaryEntropy_strictMonoOn: "a monotonicity property of Real.qaryEntropy from the sign of its derivative"
  Real.qaryEntropy_strictAntiOn: "the decreasing half of the monotonicity of Real.qaryEntropy, from the sign of its derivative"
  Real.strictConcave_binEntropy: "the case q = 2 of Real.strictConcaveOn_qaryEntropy"
  Real.strictConcaveOn_qaryEntropy: "a concavity property of Real.qaryEntropy from the sign of its second derivative"
families: []
requires: [V02, V13, V15.C02, V15.C03]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Binary and q-ary entropy

### Overview

A coin shows heads with probability $p$ and tails with probability $1 - p$. The *binary entropy* of the coin is
$$h(p) = -p \log p - (1 - p) \log(1 - p).$$
It measures the uncertainty of one throw. It is $0$ for $p = 0$ and $p = 1$, where the result is certain, and it has its maximum $\log 2$ at $p = \frac12$, where the two results have the same probability. With the natural logarithm the unit is the *nat*; division by $\log 2$ gives the entropy in bits.

The *$q$-ary entropy* generalizes $h$ to a random variable with $q$ outcomes, where one outcome has the probability $1 - p$ and the $q - 1$ others share the probability $p$ equally. Its value is $h_q(p) = p \log(q - 1) + h(p)$, and $h_2 = h$.

Section 2 of this chapter defines the function $\eta(x) = -x \log x$, and Section 5 lists the library of the entropy functions. This section proves the main properties in full: the continuity on $\mathbb{R}$, the derivative, the strict monotonicity on the two sides of the maximum, the value of the maximum and the strict concavity. The proofs use only the derivative of $\eta$, the chain rule and the mean value theorem of Chapter 3.

### Definitions

**Definition (Binary entropy).** For $p \in \mathbb{R}$ put
$$h(p) = p \log \frac{1}{p} + (1 - p) \log \frac{1}{1 - p}.$$

::: mathlib
`Real.binEntropy` · `Mathlib.Analysis.SpecialFunctions.BinaryEntropy`

The definition is `Real.binEntropy p = p * log p⁻¹ + (1 - p) * log (1 - p)⁻¹`, a function `ℝ → ℝ`. Since `Real.log_inv` gives $\log x^{-1} = -\log x$ for each real $x$, it is equal to $\eta(p) + \eta(1 - p)$ (`Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub`). Most proofs of the module start with this rewrite.

<?decl Real.binEntropy?>
:::

The values at the end points use the convention $\log 0 = 0$ of Mathlib: $h(0) = 0 + 1 \cdot \log 1 = 0$ and $h(1) = 0$ (`Real.binEntropy_zero`, `Real.binEntropy_one`). This agrees with the limit $p \log p \to 0$ as $p \to 0^+$ of Section 2. The definition is symmetric: the substitution $p \mapsto 1 - p$ exchanges the two terms, so $h(1 - p) = h(p)$ (`Real.binEntropy_one_sub`). At $p = \frac12$ the two terms are equal, and $h(\frac12) = 2 \cdot \frac12 \log 2 = \log 2$ (`Real.binEntropy_two_inv`). For $0 < p < 1$ both terms are positive, so $h(p) > 0$ (`Real.binEntropy_pos`).

Outside $[0, 1]$ the definition still gives a value, because `Real.log` satisfies $\log x = \log |x|$ (`Real.log_abs`). These values are negative (`Real.binEntropy_neg_of_neg`, `Real.binEntropy_neg_of_one_lt`), and they have no meaning in probability.

**Definition ($q$-ary entropy).** For a natural number $q$ and $p \in \mathbb{R}$ put
$$h_q(p) = p \log(q - 1) + h(p) = p \log(q - 1) - p \log p - (1 - p) \log(1 - p).$$

- `Real.qaryEntropy`: `Real.qaryEntropy q p = p * log (q - 1 : ℤ) + Real.binEntropy p`, for `q : ℕ` and `p : ℝ`. The cast to `ℤ` makes `q - 1` the integer subtraction, so for `q = 0` the logarithm is $\log(-1) = 0$. The case $q = 2$ is `Real.qaryEntropy_two`: `Real.qaryEntropy 2 = Real.binEntropy`.

The formula comes from the probabilities. One outcome has the probability $1 - p$, and each of the $q - 1$ others has the probability $\frac{p}{q - 1}$. The entropy is
$$-(1 - p) \log(1 - p) - (q - 1) \cdot \frac{p}{q - 1} \log \frac{p}{q - 1} = -(1 - p)\log(1 - p) - p \log p + p \log(q - 1).$$

**Definition (Strict concavity).** A function $f$ is *strictly concave* on an interval $I$ if
$$f\big((1 - s)x + s y\big) > (1 - s) f(x) + s f(y)$$
for all $x \ne y$ in $I$ and all $s \in (0, 1)$: each chord lies strictly below the graph. In Mathlib this is `StrictConcaveOn ℝ I f`.

### Theorems and proofs

**Proposition (Continuity).** The functions $h$ and $h_q$ are continuous on $\mathbb{R}$.

*Proof.* Section 2 proves that $\eta(x) = -x \log x$ is continuous on $\mathbb{R}$: away from $0$ it is a product of continuous functions, and at $0$ the limit $x \log x \to 0$ matches the value $\eta(0) = 0$. So $h(p) = \eta(p) + \eta(1 - p)$ is continuous, as a sum of composites of continuous functions. The function $h_q$ adds the linear term $p \log(q - 1)$, which is continuous. $\square$

These are `Real.binEntropy_continuous` and `Real.qaryEntropy_continuous`, from `Real.continuous_negMulLog`.

**Theorem (Derivative).** Let $p \ne 0$ and $p \ne 1$. Then
$$h'(p) = \log(1 - p) - \log p, \qquad h_q'(p) = \log(q - 1) + \log(1 - p) - \log p.$$

*Proof.* For $x \ne 0$, $\eta'(x) = -\log x - 1$ (`Real.hasDerivAt_negMulLog`). The chain rule with the inner function $1 - p$, of derivative $-1$, gives
$$h'(p) = \eta'(p) - \eta'(1 - p) = (-\log p - 1) - (-\log(1 - p) - 1) = \log(1 - p) - \log p.$$
The hypotheses $p \ne 0$ and $1 - p \ne 0$ are the hypotheses of the two derivatives of $\eta$. For $h_q$, the linear term adds the constant $\log(q - 1)$. $\square$

::: mathlib
`Real.hasDerivAt_binEntropy` · `Mathlib.Analysis.SpecialFunctions.BinaryEntropy`

`p ≠ 0 → p ≠ 1 → HasDerivAt Real.binEntropy (log (1 - p) - log p) p`. The $q$-ary form `Real.hasDerivAt_qaryEntropy` has the derivative `log (q - 1) + log (1 - p) - log p`, with the cast `(q : ℝ) - 1`. The form with `deriv` and no hypothesis is `Real.deriv_binEntropy` of Section 5.

<?decl Real.hasDerivAt_binEntropy?>
:::

At $p = 0$ the function $h$ has no derivative: $h'(p) \to +\infty$ as $p \to 0^+$, and $h$ is negative on the left of $0$. The second derivative on $(0, 1)$ is
$$h''(p) = -\frac1p - \frac{1}{1 - p} = -\frac{1}{p(1 - p)},$$
and $h_q'' = h''$, because the linear term has the second derivative $0$ (`Real.deriv2_binEntropy`, `Real.deriv2_qaryEntropy`).

**Theorem (Monotonicity and maximum).** Let $q \ge 2$. The function $h_q$ is strictly increasing on $[0, 1 - \frac1q]$ and strictly decreasing on $[1 - \frac1q, 1]$. Its maximum on $[0, 1]$ is $h_q(1 - \frac1q) = \log q$. For $q = 2$: $h$ is strictly increasing on $[0, \frac12]$, strictly decreasing on $[\frac12, 1]$, and $h \le \log 2$ on $[0, 1]$.

*Proof.* For $0 < p < 1$ the derivative is
$$h_q'(p) = \log \frac{(q - 1)(1 - p)}{p}.$$
It is positive exactly when $(q - 1)(1 - p) > p$, that is $q - 1 > qp$, that is $p < 1 - \frac1q$. In the same way it is negative exactly when $p > 1 - \frac1q$. The function $h_q$ is continuous on each closed interval. By the mean value theorem of Chapter 3, a continuous function on an interval with a positive derivative in the interior is strictly increasing on the interval (`strictMonoOn_of_deriv_pos`), and the same holds with a negative derivative and decreasing (`strictAntiOn_of_deriv_neg`). For the value, put $p = \frac{q - 1}{q}$, so $1 - p = \frac1q$:
$$h_q(p) = p \log(q - 1) - p \log \frac{q - 1}{q} - \frac1q \log \frac1q = p \log q + \frac1q \log q = \log q. \qquad \square$$

::: mathlib
`Real.qaryEntropy_strictMonoOn` · `Mathlib.Analysis.SpecialFunctions.BinaryEntropy`

`2 ≤ q → StrictMonoOn (Real.qaryEntropy q) (Set.Icc 0 (1 - 1 / q))`, and `Real.qaryEntropy_strictAntiOn` on `Set.Icc (1 - 1 / q) 1`. The binary forms are `Real.binEntropy_strictMonoOn` on `Set.Icc 0 2⁻¹` and `Real.binEntropy_strictAntiOn` on `Set.Icc 2⁻¹ 1`. The bound `Real.binEntropy_le_log_two` holds for each real $p$, since $h$ is negative outside $[0, 1]$.

<?decl Real.qaryEntropy_strictMonoOn?>
:::

**Theorem (Strict concavity).** For each natural number $q$, the functions $h$ and $h_q$ are strictly concave on $[0, 1]$.

*Proof.* Let $f = h_q$; the case $h$ is $q = 2$. On $(0, 1)$, $f'' = -\frac{1}{p(1 - p)} < 0$, so $f'$ is strictly decreasing on $(0, 1)$. Let $0 \le x < y \le 1$, $s \in (0, 1)$ and $z = (1 - s)x + s y$, so $x < z < y$. By the mean value theorem there are $\xi_1 \in (x, z)$ and $\xi_2 \in (z, y)$ with
$$\frac{f(z) - f(x)}{z - x} = f'(\xi_1) > f'(\xi_2) = \frac{f(y) - f(z)}{y - z}.$$
Here $f$ is continuous on $[x, y]$ and differentiable on $(x, y) \subseteq (0, 1)$. Since $z - x = s(y - x)$ and $y - z = (1 - s)(y - x)$, the inequality is $(1 - s)(f(z) - f(x)) > s(f(y) - f(z))$, that is $f(z) > (1 - s) f(x) + s f(y)$. $\square$

In Mathlib these are `Real.strictConcaveOn_qaryEntropy` and `Real.strictConcave_binEntropy`, both on `Set.Icc 0 1`. The proof is `strictConcaveOn_of_deriv2_neg`, the second derivative test, which packages the argument above. The binary form follows from the $q$-ary form with `Real.qaryEntropy_two`.

### Examples

**Example (Values).** For $p = \frac13$, $h(\frac13) = \frac13 \log 3 + \frac23 \log \frac32 = \log 3 - \frac23 \log 2 \approx 0.6365$ nats, that is about $0.9183$ bits. For $q = 3$ and $p = \frac12$, $h_3(\frac12) = \frac12 \log 2 + \log 2 = \frac32 \log 2 \approx 1.0397$, below the maximum $h_3(\frac23) = \log 3 \approx 1.0986$.

**Example (A tangent line).** At $p = \frac14$ the derivative is $h'(\frac14) = \log \frac34 - \log \frac14 = \log 3$. The value is $h(\frac14) = \frac14 \log 4 + \frac34 \log \frac43 = 2 \log 2 - \frac34 \log 3$. By the strict concavity, the graph lies below the tangent line: $h(p) \le h(\frac14) + (p - \frac14) \log 3$ for $p \in [0, 1]$, with equality only at $p = \frac14$.

**Example (Values outside $[0, 1]$).** At $p = 2$, $h(2) = 2 \log \frac12 + (-1) \log(-1) = -2 \log 2 + 0 = -2 \log 2$, since $\log(-1) = \log 1 = 0$ in Mathlib. At $p = -1$, $h(-1) = h(2)$ by the symmetry. These junk values are negative, and the bound $h \le \log 2$ holds on all of $\mathbb{R}$.

**Counterexample (No derivative at the end points).** The formula $h'(p) = \log(1 - p) - \log p$ fails at $p = 0$: the right side has the value $\log 1 - \log 0 = 0$ in Mathlib, but the difference quotient $\frac{h(p) - h(0)}{p} = -\log p - \frac{1 - p}{p} \log(1 - p)$ tends to $+\infty$ as $p \to 0^+$. So `Real.hasDerivAt_binEntropy` needs $p \ne 0$ and $p \ne 1$, and the value $0$ of `deriv` at $0$ is a convention.

**Counterexample (The hypothesis $q \ge 2$).** For $q = 1$ the linear term is $p \log 0 = 0$, so $h_1 = h$, and its maximum is at $\frac12$, not at $1 - \frac11 = 0$. So the monotonicity theorem needs $q \ge 2$. The strict concavity holds for each $q$, because the linear term does not change the second derivative.

### The library around it

The module `Mathlib.Analysis.SpecialFunctions.BinaryEntropy` builds on `Real.negMulLog`. Besides the names of this section, it holds the values `Real.binEntropy_zero`, `Real.binEntropy_one`, `Real.binEntropy_two_inv`, `Real.qaryEntropy_zero` and `Real.qaryEntropy_one`, the symmetries `Real.binEntropy_one_sub` and `Real.binEntropy_two_inv_add`, the signs `Real.binEntropy_pos`, `Real.binEntropy_nonneg`, `Real.qaryEntropy_pos` and `Real.qaryEntropy_nonneg`, the characterizations `Real.binEntropy_eq_zero` and `Real.binEntropy_eq_log_two`, and the second derivatives `Real.deriv2_binEntropy` and `Real.deriv2_qaryEntropy`. Section 5 of this chapter lists these names with the other variants of the logarithm.

The names of this section at the level of a statement:

- `Real.qaryEntropy`: `Real.qaryEntropy q p = p * log (q - 1 : ℤ) + Real.binEntropy p`, as in the Definitions.
- `Real.binEntropy_continuous`: `Continuous Real.binEntropy`.
- `Real.qaryEntropy_continuous`: `Continuous (Real.qaryEntropy q)` for each `q : ℕ`.
- `Real.hasDerivAt_binEntropy`: the derivative `log (1 - p) - log p` at `p`, for `p ≠ 0` and `p ≠ 1`.
- `Real.hasDerivAt_qaryEntropy`: the derivative `log (q - 1) + log (1 - p) - log p` at `p`, for `p ≠ 0` and `p ≠ 1`.
- `Real.binEntropy_strictMonoOn`: `StrictMonoOn Real.binEntropy (Set.Icc 0 2⁻¹)`.
- `Real.binEntropy_strictAntiOn`: `StrictAntiOn Real.binEntropy (Set.Icc 2⁻¹ 1)`.
- `Real.qaryEntropy_strictMonoOn`: for `2 ≤ q`, `StrictMonoOn (Real.qaryEntropy q) (Set.Icc 0 (1 - 1 / q))`.
- `Real.qaryEntropy_strictAntiOn`: for `2 ≤ q`, `StrictAntiOn (Real.qaryEntropy q) (Set.Icc (1 - 1 / q) 1)`.
- `Real.strictConcave_binEntropy`: `StrictConcaveOn ℝ (Set.Icc 0 1) Real.binEntropy`.
- `Real.strictConcaveOn_qaryEntropy`: `StrictConcaveOn ℝ (Set.Icc 0 1) (Real.qaryEntropy q)` for each `q : ℕ`.

Common errors of a learner:

- Using the formula $-p \log p - (1 - p)\log(1 - p)$ in a goal about `Real.binEntropy`. The definition uses `log p⁻¹`, and a rewrite with `Real.log_inv` or with `Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub` is necessary first.
- Forgetting the cast in `Real.qaryEntropy`. The term `log (q - 1 : ℤ)` is not `log ((q - 1 : ℕ) : ℝ)`, and the two differ for `q = 0`.
- Expecting the monotonicity lemmas of the $q$-ary entropy without the hypothesis `2 ≤ q`.

### Exercises

1. (A) Compute $h_3(\frac13)$ and compare it with $h(\frac13)$.
2. (A) Show that $h(\frac12 + t) = h(\frac12 - t)$ for each real $t$.
3. (A) Show that $h_q(0) = 0$ and $h_q(1) = \log(q - 1)$ for $q \ge 2$.
4. (B) Show that $h(p) \ge 2 \log 2 \cdot \min(p, 1 - p)$ for $p \in [0, 1]$. Hint: the chords from $(0, 0)$ and from $(1, 0)$ to $(\frac12, \log 2)$.
5. (B) Show that $h(p) \le \log 2 - 2(p - \frac12)^2$ for $p \in [0, 1]$. Hint: $h'' \le -4$ on $(0, 1)$.
6. (B) Show that $h(p) = 0$ for $p \in [0, 1]$ only at $p = 0$ and $p = 1$.
7. (C) Show that $\binom{n}{k} \le e^{n h(k/n)}$ for $0 \le k \le n$. Hint: expand $1 = (p + (1 - p))^n$ with $p = \frac{k}{n}$ and keep one term.
8. (C) Let $q \ge 2$. Show that $h_q(p) \le \log q$ for each $p \in [0, 1]$, with equality only at $p = 1 - \frac1q$, and deduce the case $q = 2$ from it.

### Notes and history

The binary entropy is the Shannon entropy of a Bernoulli random variable, and the $q$-ary entropy is the entropy of the distribution of the Overview. With the logarithm in base $q$ in place of the natural logarithm, the maximum of $h_q$ is $1$. The $q$-ary entropy is a standard tool of coding theory: the number of words of length $n$ over an alphabet of $q$ letters at a Hamming distance at most $pn$ from a fixed word is at most $e^{n h_q(p)}$ for $0 \le p \le 1 - \frac1q$. Exercise 7 is the case $q = 2$ of a bound of this type. The probability theory of Volume 20 treats entropy for general distributions.

### Reference

<?reference?>
