---
title: Divisors, the logarithmic derivative and Jensen's formula
kind: theory
modules:
  - Mathlib.Analysis.Meromorphic.Divisor
  - Mathlib.Analysis.Meromorphic.LogDeriv
  - Mathlib.Analysis.Meromorphic.FactorizedRational
  - Mathlib.Analysis.Meromorphic.TrailingCoefficient
  - Mathlib.Analysis.Complex.JensenFormula
  - Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
explains:
  E3: [MeromorphicOn.divisor, MeromorphicOn.logDeriv_mul_eventuallyEq, Function.factorizedRational, MeromorphicOn.extract_zeros_poles, AnalyticOnNhd.circleAverage_log_norm, MeromorphicOn.circleAverage_log_norm, ValueDistribution.characteristic_sub_characteristic_inv_le]
  E2: [MeromorphicOn.divisor_def, MeromorphicOn.divisor_mul, MeromorphicOn.divisor_inv, MeromorphicOn.AnalyticOnNhd.divisor_nonneg, MeromorphicOn.logDeriv_zpow_eventuallyEq, Function.FactorizedRational.meromorphicOrderAt_eq, meromorphicTrailingCoeffAt, MeromorphicAt.tendsto_nhds_meromorphicTrailingCoeffAt, AnalyticOnNhd.circleAverage_log_norm_of_ne_zero, AnalyticOnNhd.sum_divisor_le, MeromorphicOn.log_norm_meromorphicTrailingCoeffAt]
  E1: auto
families: []
requires: [V19.C02, V19.C03, V18.C08, V17.C07]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Divisors, the logarithmic derivative and Jensen's formula

### Overview

This section collects the orders of Section 1 into the divisor and uses it in three ways. The logarithmic derivative $f'/f$ turns products into sums. On a disc, the zeros and poles come out as a finite product $\prod (z - u)^{d(u)}$ times a zero free analytic factor. Jensen's formula computes the average of $\log|f|$ on a circle from the value at the centre and the zeros inside. Its first consequence in value distribution theory is the first main theorem for the values $0$ and $\infty$, which ends the section.

### Definitions

**Definition (Divisor).** Let $f$ be meromorphic on $U \subseteq \mathbb{K}$. Its divisor is the function $D_f : U \to \mathbb{Z}$ with $D_f(u) = \operatorname{ord}_u f$ when this order is finite and $D_f(u) = 0$ when it is $\infty$.

By the theorem on isolated zeros and poles of Section 1, the support of $D_f$ is locally finite in $U$: each $u \in U$ has a neighbourhood $V$ with $D_f = 0$ on $U \cap V \setminus \{u\}$.

**Definition (Logarithmic derivative).** For $f : \mathbb{K} \to \mathbb{K}$, the logarithmic derivative is $f'/f$.

**Definition (Factorized rational function).** For $d : \mathbb{K} \to \mathbb{Z}$ with finite support, $R_d(z) = \prod_u (z - u)^{d(u)}$.

**Definition (Trailing coefficient).** If $f = (z - x)^n g$ off $x$ near $x$, with $g$ analytic and $g(x) \ne 0$, the trailing coefficient of $f$ at $x$ is $g(x) = \lim_{z \to x} (z - x)^{-n} f(z)$.

**Definition (Nevanlinna functions).** Let $f$ be meromorphic on $\mathbb{C}$ with divisor $D$, and let $r \ge 0$. Write $\log^+ x = \max(0, \log x)$. For a function $d : \mathbb{C} \to \mathbb{Z}$ with locally finite support, put
$$N_d(r) = \sum_{0 < |z| \le r} d(z) \log\frac{r}{|z|} + d(0) \log r.$$
The counting function of the poles is $N(r, \infty, f) = N_{D^-}(r)$, with $D^- = \max(-D, 0)$. The proximity function is $m(r, \infty, f) = \frac{1}{2\pi}\int_0^{2\pi} \log^+|f(re^{i\theta})|\,d\theta$. The characteristic function is $T(r, \infty, f) = m(r, \infty, f) + N(r, \infty, f)$.

The function $m$ is large when $|f|$ is large on much of the circle, and $N$ is large when $f$ has many poles in the disc. Section 3 studies these functions for every value, not only $\infty$. Two first properties follow from the definitions. The poles of $1/f$ are the zeros of $f$, with the same orders, so $N(r, \infty, 1/f) = N_{D^+}(r)$ with $D^+ = \max(D, 0)$. Since $D = D^+ - D^-$, the function $N_d$ is additive in $d$, and $N(r, \infty, 1/f) - N(r, \infty, f) = N_D(r)$. In Lean the convention $\log 0 = 0$ makes $N_d(0) = 0$.

### Theorems and proofs

**Theorem (Divisors).** Let $f, g : \mathbb{K} \to \mathbb{K}$ be meromorphic on $U$ with no order $\infty$. Then $D_{fg} = D_f + D_g$ and $D_{1/f} = -D_f$. If $U$ is compact, $D_f$ has finite support.

*Proof.* The first two claims are the product theorem of Section 1 at each point. For the third, finitely many of the neighbourhoods $V$ of the definition cover $U$, so the support lies in the finite set of their centres. $\square$

::: mathlib
`MeromorphicOn.divisor` · `Mathlib.Analysis.Meromorphic.Divisor`

`MeromorphicOn.divisor f U` is a function `𝕜 → ℤ` with locally finite support in `U`. By `MeromorphicOn.divisor_def` its value at `z` is `(meromorphicOrderAt f z).untop₀` if `MeromorphicOn f U ∧ z ∈ U`, and `0` otherwise. The rules are `MeromorphicOn.divisor_mul` and `MeromorphicOn.divisor_inv`.

<?decl MeromorphicOn.divisor?>
:::

**Theorem (Logarithmic derivative).** Let $f, g$ be meromorphic at $x$ with finite orders. Then $(fg)'/(fg) = f'/f + g'/g$ off $x$ near $x$. If $f = (z - x)^n h$ with $h(x) \ne 0$, then
$$\frac{f'(z)}{f(z)} = \frac{n}{z - x} + \frac{h'(z)}{h(z)}$$
off $x$ near $x$, with $h'/h$ analytic at $x$.

*Proof.* Off $x$ near $x$, $f$ and $g$ are differentiable and nonzero, by the factorization theorem of Section 1. Divide the product rule $(fg)' = f'g + fg'$ by $fg$. For the second, $((z - x)^n)' / (z - x)^n = n/(z - x)$, and $h'/h$ is analytic at $x$ because $h$ is analytic with $h(x) \ne 0$. $\square$

So $f'/f$ has a simple pole with residue $n$ at a zero or pole of order $n \ne 0$.

::: mathlib
`MeromorphicOn.logDeriv_mul_eventuallyEq` · `Mathlib.Analysis.Meromorphic.LogDeriv`

`logDeriv f` is `deriv f / f`. The theorem gives `logDeriv (f * g) =ᶠ[Filter.codiscreteWithin U] logDeriv f + logDeriv g`, an equality off a discrete subset of `U`. Powers are `MeromorphicOn.logDeriv_zpow_eventuallyEq`.

<?decl MeromorphicOn.logDeriv_mul_eventuallyEq?>
:::

**Theorem (Extraction of zeros and poles).** Let $f$ be meromorphic on $U$ with no order $\infty$, and let $D_f$ have finite support. Then there is $g$ analytic on $U$ with $g(u) \ne 0$ for all $u \in U$ and $f = R_{D_f} \cdot g$ on $U$ off a discrete subset of $U$.

*Proof.* Put $d = D_f$, extended by $0$ off $U$. Step 1: $R_d$ has order $d(u)$ at each $u$, since the other factors are analytic and nonzero at $u$. Step 2: $h = f / R_d$ is meromorphic on $U$ with order $d(u) - d(u) = 0$ at each $u \in U$, by the product theorem of Section 1. Step 3: let $g$ be the normal form of $h$ on $U$. At each point it is analytic with order $0$, so $g(u) \ne 0$. Step 4: $g = h$ off a discrete set, so $f = R_d \, g$ there. $\square$

::: mathlib
`MeromorphicOn.extract_zeros_poles` · `Mathlib.Analysis.Meromorphic.FactorizedRational`

`Function.factorizedRational d` is `fun z ↦ ∏ᶠ u, (z - u) ^ d u`. The theorem gives `g` with `AnalyticOnNhd 𝕜 g U`, `∀ u : U, g u ≠ 0` and `f` equal to `factorizedRational (divisor f U) • g` off a discrete set. Step 1 is `Function.FactorizedRational.meromorphicOrderAt_eq`.

<?decl Function.factorizedRational?>
<?decl MeromorphicOn.extract_zeros_poles?>
:::

**Theorem (Argument principle).** Let $f$ be meromorphic on a neighbourhood of $\overline{B}(c, R) \subseteq \mathbb{C}$, with no order $\infty$ and no zero or pole on the circle $|z - c| = R$. Then
$$\frac{1}{2\pi i} \oint_{|z - c| = R} \frac{f'(z)}{f(z)}\, dz = \sum_{|u - c| < R} D_f(u),$$
the number of zeros minus the number of poles, counted with order.

*Proof.* The divisor on a slightly larger closed disc has finite support, so there is $R' > R$ with $f$ meromorphic on $\overline{B}(c, R')$ and no zero or pole with $R \le |u - c| < R'$. Apply the extraction theorem on $B(c, R')$: $f = R_d \, g$ with $g$ analytic and without zeros, off a discrete set. Then the derivatives agree off a discrete set too, and on the circle $f'/f = \sum_u d(u)/(z - u) + g'/g$ by the product rule. The function $g'/g$ is holomorphic on $B(c, R')$, so its circle integral is $0$ by Chapter 2, Section 2. For $|u - c| < R$, $\oint (z - u)^{-1} dz = 2\pi i$. $\square$

::: mathlib
`circleIntegral.integral_sub_inv_of_mem_ball` · `Mathlib.MeasureTheory.Integral.CircleIntegral`

This gives `∮ z in C(c, R), (z - w)⁻¹ = 2 * π * I` for `w` in the ball, and `circleIntegral.integral_sub_zpow_of_ne` gives `0` for other integer powers. The index of this edition has no declaration for residues, the residue theorem or the argument principle.

<?decl circleIntegral.integral_sub_inv_of_mem_ball?>
<?decl circleIntegral.integral_sub_zpow_of_ne?>
:::

**Theorem (Jensen's formula).** Let $f$ be holomorphic on a neighbourhood of $\overline{B}(c, R)$, $R > 0$, with $f(c) \ne 0$. Then
$$\frac{1}{2\pi} \int_0^{2\pi} \log|f(c + Re^{i\theta})|\, d\theta = \log|f(c)| + \sum_{|a - c| \le R} D_f(a) \log \frac{R}{|a - c|}.$$

*Proof.* Step 1: the zeros of $f$ in the closed disc are finitely many, by the divisor theorem. By the extraction theorem, $f(z) = \prod_a (z - a)^{n_a}\, g(z)$ with $g$ holomorphic and zero free on a neighbourhood of $\overline{B}(c, R)$. Both sides are continuous off the zeros, so they agree there. So
$$\log|f(z)| = \sum_a n_a \log|z - a| + \log|g(z)|$$
for $z$ not a zero, so for all but finitely many points of the circle.

Step 2: the average of $\log|g|$ is $\log|g(c)|$. On a disc $B(c, R'')$ with $R'' > R$, $g$ has a holomorphic logarithm $L$, a primitive of $g'/g$ (Chapter 2, Section 2) plus a constant. Then $\log|g| = \operatorname{Re} L$, and the Cauchy formula at the centre (Chapter 2, Section 3) gives the claim.

Step 3: for $|a - c| \le R$, the average of $\log|z - a|$ is $\log R$. Write $z = c + R\zeta$ with $|\zeta| = 1$ and $b = (a - c)/R$. Then $|z - a| = R|\zeta - b| = R|1 - \bar b \zeta|$, since $|\zeta| = 1$. For $|b| < 1$, $1 - \bar b \zeta$ is zero free on a disc of radius $1/|b| > 1$, so Step 2 gives the average $0$. For $|b| = 1$, the integral $\int_0^{2\pi} \log|1 - e^{i\theta}|\, d\theta = 0$ of Exercise 3 gives the same value.

Step 4: averaging Step 1 gives $\sum_a n_a \log R + \log|g(c)|$. At $z = c$, Step 1 gives $\log|f(c)| = \sum_a n_a \log|c - a| + \log|g(c)|$. Subtract. $\square$

::: mathlib
`AnalyticOnNhd.circleAverage_log_norm` · `Mathlib.Analysis.Complex.JensenFormula`

The conclusion is `circleAverage (fun x ↦ log ‖f x‖) c R = ∑ᶠ u, divisor f (closedBall c |R|) u * log (R * ‖c - u‖⁻¹) + log ‖f c‖`. `Real.circleAverage f c R` is the average on the circle, for any real `R`, so the disc has radius `|R|`. Step 2 is `AnalyticOnNhd.circleAverage_log_norm_of_ne_zero`, and Step 3 is `circleAverage_log_norm_sub_const_of_mem_closedBall`.

<?decl AnalyticOnNhd.circleAverage_log_norm?>
:::

**Theorem (Counting zeros).** In Jensen's formula, let $|f| \le M$ on the circle $|z - c| = R$, and let $0 < r < R$. Then the number $N(r)$ of zeros in $\overline{B}(c, r)$, with order, satisfies $N(r) \log(R/r) \le \log(M/|f(c)|)$.

*Proof.* The left side of Jensen's formula is at most $\log M$. Every term of the sum is $\ge 0$, and a zero in $\overline{B}(c, r)$ contributes at least $n_a \log(R/r)$. So $\log|f(c)| + N(r)\log(R/r) \le \log M$. $\square$

For meromorphic $f$, the same proof gives
$$\frac{1}{2\pi} \int_0^{2\pi} \log|f(c + Re^{i\theta})|\, d\theta = \log|t_c| + \sum_{u \ne c} D_f(u) \log \frac{R}{|u - c|} + D_f(c) \log R,$$
with $t_c$ the trailing coefficient at $c$ and the sum over $|u - c| \le R$.

::: mathlib
`MeromorphicOn.circleAverage_log_norm` · `Mathlib.Analysis.Complex.JensenFormula`

For `R ≠ 0`, this is the formula above. The term `u = c` of the sum is `log 0 = 0` in Lean. The counting theorem is `AnalyticOnNhd.sum_divisor_le`. `MeromorphicOn.log_norm_meromorphicTrailingCoeffAt` is the Poisson-Jensen formula.

<?decl MeromorphicOn.circleAverage_log_norm?>
:::

**Theorem (First main theorem for $0$ and $\infty$).** Let $f : \mathbb{C} \to \mathbb{C}$ be meromorphic on $\mathbb{C}$, and let $t_0$ be its trailing coefficient at $0$. Then for every $r > 0$,
$$T(r, \infty, f) - T(r, \infty, 1/f) = \log|t_0|,$$
and at $r = 0$ the difference is $\log|f(0)|$. So $|T(r, \infty, f) - T(r, \infty, 1/f)| \le \max(|\log|f(0)||, |\log|t_0||)$ for all $r \ge 0$.

The idea: the proximity terms give the average of $\log|f|$ on the circle, the counting terms give the sum over the divisor, and Jensen's formula says that the two differ by the constant $\log|t_0|$.

*Proof.* Step 1, the proximity terms. For $x > 0$, $\log^+ x - \log^+(1/x) = \log x$: if $x \ge 1$ the left side is $\log x - 0$, and if $x < 1$ it is $0 - \log(1/x)$. The identity also holds at $x = 0$ with the conventions $1/0 = 0$ and $\log 0 = 0$ of Lean, so it holds at every point of the circle, whatever value $f$ takes at a pole. Average over the circle $|z| = r$:
$$m(r, \infty, f) - m(r, \infty, 1/f) = \frac{1}{2\pi}\int_0^{2\pi} \log|f(re^{i\theta})|\,d\theta.$$

Step 2, the counting terms. By the first properties above, $N(r, \infty, f) - N(r, \infty, 1/f) = -N_D(r)$. Add Step 1 and Step 2:
$$T(r, \infty, f) - T(r, \infty, 1/f) = \frac{1}{2\pi}\int_0^{2\pi} \log|f(re^{i\theta})|\,d\theta - N_D(r).$$

Step 3, the case $r > 0$. If $f = 0$ off a discrete set, then $\log|f| = 0$ on the circle off a finite set, $D = 0$ and $t_0 = 0$, so both sides are $0$ with $\log 0 = 0$. Otherwise all orders of $f$ are finite. The function $f$ is meromorphic on a neighbourhood of $\overline{B}(0, r)$. The formula for meromorphic functions after the counting theorem, with $c = 0$ and $R = r$, says that the average of $\log|f|$ on the circle is $\log|t_0| + N_D(r)$, because its sum is exactly $N_D(r)$. So the difference is $\log|t_0|$.

Step 4, the case $r = 0$. The circle of radius $0$ is the point $0$, so the average is $\log|f(0)|$, and $N_D(0) = 0$. So the difference is $\log|f(0)|$. The bound follows from Steps 3 and 4, since each value is at most the maximum of the two absolute values. $\square$

The value at $r = 0$ depends on the value of $f$ at $0$, which is a convention when $0$ is a zero or a pole. The theorem says that the growth of $T(r, \infty, f)$ and the growth of $T(r, 0, f) = T(r, \infty, 1/f)$ are the same up to a constant.

::: mathlib
`ValueDistribution.characteristic_sub_characteristic_inv_le` · `Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem`

`ValueDistribution.characteristic f ⊤ R` is $T(R, \infty, f)$, where the value `⊤ : WithTop ℂ` plays the role of $\infty$. The hypothesis `Meromorphic f` asks meromorphy at every point of $\mathbb{C}$. The radius `R` runs over all of $\mathbb{R}$, and each term depends only on $|R|$. The exact values of Steps 3 and 4 are `ValueDistribution.characteristic_sub_characteristic_inv_of_ne_zero` and `ValueDistribution.characteristic_sub_characteristic_inv_at_zero`, and Step 1 is `ValueDistribution.proximity_sub_proximity_inv_eq_circleAverage`.

<?decl ValueDistribution.characteristic_sub_characteristic_inv_le?>
:::

### Examples

**Example (One zero).** Let $f(z) = z - a$ with $0 < |a| < 1$, $c = 0$, $R = 1$. The right side of Jensen's formula is $\log|a| + \log(1/|a|) = 0$, and the left side is $0$ by Step 3.

**Example (First main theorem for $3z^2$).** Let $f(z) = 3z^2$. It has no poles, so $N(r, \infty, f) = 0$ and $T(r, \infty, f) = \log^+(3r^2)$. The function $1/f$ has a pole of order $2$ at $0$, so $N(r, \infty, 1/f) = 2\log r$, and $m(r, \infty, 1/f) = \log^+(1/(3r^2))$. For $r > 0$,
$$T(r, \infty, f) - T(r, \infty, 1/f) = \log^+(3r^2) - \log^+\frac{1}{3r^2} - 2\log r = \log(3r^2) - 2\log r = \log 3.$$
The trailing coefficient at $0$ is $t_0 = 3$, as the theorem says. At $r = 0$ the difference is $\log|f(0)| = \log 0 = 0$ in Lean. The bound of Mathlib is $\max(0, \log 3) = \log 3$.

**Example (The cotangent).** The sine has simple zeros at $k\pi$, so $(\sin)'/\sin = \cot$ has simple poles with residue $1$ there. On the circle $|z| = 4$, the argument principle counts the zeros $0, \pm\pi$: $\frac{1}{2\pi i}\oint \cot z\, dz = 3$.

### The library around it

`meromorphicTrailingCoeffAt f x` is the trailing coefficient, with `MeromorphicAt.tendsto_nhds_meromorphicTrailingCoeffAt` for the limit. The divisor of an analytic function is nonnegative by `MeromorphicOn.AnalyticOnNhd.divisor_nonneg`.

Common errors of a learner:

- Applying `MeromorphicOn.divisor_mul` without the hypotheses that no order is `⊤`. If $f = 0$, then $D_f = 0$ and $D_{fg} = 0$, but $D_g$ need not be $0$.
- Reading `log` as a function that fails at $0$. In Mathlib `Real.log 0 = 0`.

### Exercises

1. (A) Compute the divisor of $z^3/(z - 1)^2$ on $\mathbb{C}$ and its trailing coefficients at $0$ and $1$. Check Jensen's formula for $e^z$ on $|z| = R$.
2. (B) Use the argument principle to count the zeros of $z^5 + 3z + 1$ in $|z| < 2$. Hint: on the circle, $f = z^5 (1 + w)$ with $|w| \le 7/32$.
3. (B) Prove the identity $\int_0^{2\pi} \log|1 - e^{i\theta}|\, d\theta = 0$. Hint: use $|1 - e^{i\theta}| = 2|\sin(\theta/2)|$.
4. (C) Let $f$ be entire with $|f(z)| \le e^{|z|}$ and $f(0) = 1$. Show that the number of zeros in $|z| \le r$ is at most $2r/\log 2$. Hint: take $R = 2r$.
5. (C) Show that $\log|f|$ is subharmonic for holomorphic $f$: its value at the centre of a disc is at most its average on the circle.
6. (A) Let $f(z) = 2/z$. Compute $T(r, \infty, f)$ and $T(r, \infty, 1/f)$ for $r > 0$, and check that their difference is $\log|t_0|$ for the trailing coefficient $t_0$ of $f$ at $0$.
7. (B) Let $f$ be entire with $f(0) = 1$. Show that $T(r, \infty, 1/f) \le T(r, \infty, f)$ for all $r > 0$, and that $N(r, \infty, 1/f) \le T(r, \infty, f)$. Deduce a bound for the number of zeros of $f$ in $|z| \le r/2$.

### Notes and history

Jensen published his formula in 1899. The residue theorem is due to Cauchy.

### Reference

<?reference?>
