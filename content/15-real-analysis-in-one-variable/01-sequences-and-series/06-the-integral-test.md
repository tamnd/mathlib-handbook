---
title: The integral test
kind: theory
modules:
  - Mathlib.Analysis.SumIntegralComparisons
explains:
  E3: [AntitoneOn.tsum_le_integral]
  E1: auto
families: []
requires: [V02, V13]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The integral test

### Overview

A decreasing function $f \ge 0$ on $[0, \infty)$ gives two objects: the series $\sum_{n \ge 0} f(n)$ and the integral $\int_0^\infty f$. The graph of $f$ lies between two staircases, one above and one below. So the series and the integral are close, and one is finite exactly when the other is finite. This is the integral test. This section proves the upper bound
$$\sum_{n = 0}^{\infty} f(n) \le f(0) + \int_0^\infty f(x)\,dx,$$
which gives the convergence of the series and a bound for its sum. It shows by counterexamples why $f$ must be decreasing.

Section 4 of this chapter proved the comparison of a finite sum with an integral over a bounded interval. This section passes to the limit. The integral here is the Lebesgue integral of Volume 18. The proofs use only four facts about it, and the next part states them.

### Definitions

The integral over the half line is the subject of Volume 18. This section uses it through the following definition and its first properties.

**Definition (Integrable on a half line).** A function $f : \mathbb{R} \to \mathbb{R}$ is *integrable on* $(0, \infty)$ if it is measurable on $(0, \infty)$ and $\int_{(0, \infty)} |f| < \infty$. Then $\int_{(0, \infty)} f$ is a real number, written $\int_0^\infty f(x)\,dx$.

The definition replaces the improper Riemann integral $\lim_{N \to \infty} \int_0^N f$ of a first course. For a function $f \ge 0$ the two agree, and the following properties connect them. Each is a theorem of Volume 18, outside the subject of this volume.

1. A monotone function on a bounded closed interval is integrable there.
2. The integral is monotone: if $f \le g$ on a set, then the integral of $f$ over it is at most the integral of $g$.
3. If $f \ge 0$ on $(0, \infty)$ and $f$ is integrable there, then $\int_0^N f \le \int_0^\infty f$ for each $N \ge 0$.
4. If $f$ is integrable on $(0, \infty)$, then $\int_0^N f \to \int_0^\infty f$ as $N \to \infty$.

Property 3 is property 2 applied to $f \mathbf{1}_{(0, N]} \le f$. Property 4 is the dominated convergence theorem, with $|f|$ as the bound.

**Definition (The two staircases).** Let $f$ be decreasing on $[0, \infty)$. The *upper staircase* is the function equal to $f(i)$ on $[i, i + 1)$, and the *lower staircase* is the function equal to $f(i + 1)$ on $[i, i + 1)$, for $i = 0, 1, 2, \ldots$.

Since $f$ is decreasing, $f(i + 1) \le f(x) \le f(i)$ for $x \in [i, i + 1]$. So the graph of $f$ lies between the two staircases. The integral of the upper staircase over $[0, N]$ is $\sum_{i < N} f(i)$, and the integral of the lower one is $\sum_{i < N} f(i + 1)$. A first example: for $f(x) = 2^{-x}$ the upper staircase over $[0, 3]$ has the integral $1 + \frac12 + \frac14 = 1.75$, the lower one $\frac12 + \frac14 + \frac18 = 0.875$, and $\int_0^3 2^{-x}\,dx = \frac{7}{8 \log 2} \approx 1.262$ lies between them.

::: mathlib
`MeasureTheory.IntegrableOn` · `Mathlib.MeasureTheory.Integral.IntegrableOn`

`IntegrableOn f s μ` says that `f` is integrable for the measure `μ` restricted to `s`. In this section the measure is `MeasureTheory.volume`, the Lebesgue measure of `ℝ`, and the set is `Set.Ioi 0`. The integral `∫ x in Set.Ioi 0, f x` is the Bochner integral of Volume 18. It is the junk value `0` when `f` is not integrable.

<?decl MeasureTheory.IntegrableOn?>
:::

### Theorems and proofs

**Lemma (Finite comparison).** Let $f$ be decreasing on $[0, N]$, with $N$ a natural number. Then
$$\sum_{i < N} f(i + 1) \le \int_0^N f(x)\,dx \le \sum_{i < N} f(i).$$

*Proof.* This is the theorem on sums against integrals of Section 4 of this chapter, with $x_0 = 0$ and $a = N$. In short: $f$ is integrable on $[0, N]$ by property 1. Integrate $f(i + 1) \le f(x) \le f(i)$ over $[i, i + 1]$, an interval of length $1$, and add the $N$ inequalities. $\square$

**Lemma (Summability).** Let $f$ be decreasing on $[0, \infty)$, integrable on $(0, \infty)$, and $f(t) \ge 0$ for $t > 0$. Then every term $f(n)$ is nonnegative, and $\sum_{n \ge 0} f(n)$ converges.

*Proof.* For $n \ge 1$, $f(n) \ge 0$ by hypothesis. For $n = 0$, $f(0) \ge f(1) \ge 0$, because $f$ is decreasing. Put $I = \int_0^\infty f$. For each $N$, the first inequality of the finite comparison and property 3 give
$$\sum_{n = 0}^{N} f(n) = f(0) + \sum_{i < N} f(i + 1) \le f(0) + \int_0^N f \le f(0) + I.$$
So the partial sums of a series of nonnegative terms are bounded by $f(0) + I$. By the comparison test of Section 3, the series converges. $\square$

**Theorem (The integral bound).** Let $f : \mathbb{R} \to \mathbb{R}$ be decreasing on $[0, \infty)$, integrable on $(0, \infty)$, with $f(t) \ge 0$ for each $t > 0$. Then
$$\sum_{n = 0}^{\infty} f(n) \le f(0) + \int_0^\infty f(x)\,dx.$$

*Proof.* By the summability lemma, the terms are nonnegative and the series converges. Its partial sums are bounded by $f(0) + I$, with $I = \int_0^\infty f$, by the display in that proof. The sum of the series is the limit of the partial sums, and a limit of numbers $\le f(0) + I$ is $\le f(0) + I$. Since the terms are nonnegative, the series converges absolutely. By the theorem on unconditional and absolute summability of Section 3, the unconditional sum exists and equals the limit of the partial sums. $\square$

Each hypothesis has a role. The decrease gives the lower staircase below $f$. The integrability makes $I$ finite, and property 3 needs it. The sign $f \ge 0$ makes property 3 true: a negative part of $f$ beyond $N$ would make $\int_0^\infty f$ smaller than $\int_0^N f$. Exercise 3 shows that this sign follows from the other two hypotheses.

::: mathlib
`AntitoneOn.tsum_le_integral` · `Mathlib.Analysis.SumIntegralComparisons`

The statement `∑' n : ℕ, f n ≤ f 0 + ∫ x in Set.Ioi 0, f x`, with the hypotheses `AntitoneOn f (Set.Ici 0)`, `IntegrableOn f (Set.Ioi 0)` and `∀ t ∈ Set.Ioi 0, 0 ≤ f t`. The function is defined on all of `ℝ`, and its values on negative numbers play no part. The summability that the proof needs is `AntitoneOn.summable_of_integrableOn_Ioi` with `N = 0`, and the finite comparison is `AntitoneOn.sum_le_integral`. Without the summability, the `tsum` would be the junk value `0`, and the bound would hold for a false reason.

<?decl AntitoneOn.tsum_le_integral?>
:::

**Theorem (The integral test).** Let $f$ be decreasing on $[0, \infty)$ with $f \ge 0$. Then $\sum_{n \ge 0} f(n)$ converges if and only if $f$ is integrable on $(0, \infty)$. In that case
$$\int_0^\infty f(x)\,dx \le \sum_{n = 0}^{\infty} f(n) \le f(0) + \int_0^\infty f(x)\,dx.$$

*Proof.* If $f$ is integrable, the summability lemma gives the convergence, and the integral bound gives the right inequality. Conversely, let the series converge with sum $S$. The second inequality of the finite comparison gives $\int_0^N f \le \sum_{i < N} f(i) \le S$ for each $N$. The functions $f \mathbf{1}_{(0, N]}$ are nonnegative and increase to $f$ on $(0, \infty)$. By the monotone convergence theorem of Volume 18, Chapter 4, Section 2, $\int_{(0, \infty)} f = \sup_N \int_0^N f \le S < \infty$. So $f$ is integrable, and the left inequality holds. $\square$

The left inequality in Mathlib is `AntitoneOn.integral_le_tsum`, and the direction from the series to the integral is `AntitoneOn.integrableOn_Ioi_of_summable_comp_add`.

### Examples

**Example (The series of $1/(n+1)^2$).** Let $f(x) = (1 + x)^{-2}$. It is positive and decreasing on $[0, \infty)$. The function $F(x) = -(1 + x)^{-1}$ has $F' = f$, so $\int_0^N f = F(N) - F(0) = 1 - \frac{1}{N + 1}$, and property 4 gives $\int_0^\infty f = 1$. The integral bound gives
$$\sum_{n = 0}^{\infty} \frac{1}{(n + 1)^2} \le f(0) + 1 = 2,$$
and the integral test gives the lower bound $1$. The true value is $\pi^2/6 \approx 1.645$ (`hasSum_zeta_two`), inside $[1, 2]$. Section 3 obtained the same upper bound $2$ by a telescoping sum.

**Example (A geometric series).** Let $f(x) = e^{-x}$. Then $f(0) = 1$ and $\int_0^\infty e^{-x}\,dx = 1$ (`integral_exp_neg_Ioi_zero`). The integral test gives $1 \le \sum_{n \ge 0} e^{-n} \le 2$. The exact sum is $\frac{1}{1 - e^{-1}} = \frac{e}{e - 1} \approx 1.582$, by the geometric series of Section 3.

**Example (A shift of the index).** Let $f(x) = (1 + x^2)^{-1}$. It is decreasing on $[0, \infty)$, and $\int_0^\infty f = \frac{\pi}{2}$ (`integral_Ioi_inv_one_add_sq` with $i = 0$). So
$$\frac{\pi}{2} \le \sum_{n = 0}^{\infty} \frac{1}{1 + n^2} \le 1 + \frac{\pi}{2}.$$
The bounds are $1.571$ and $2.571$, and the sum is about $2.077$. To improve the bound, apply the theorem to $g(x) = f(x + 3)$, which is also decreasing and integrable. With $\int_0^\infty g = \frac{\pi}{2} - \arctan 3 \approx 0.322$, it gives $\sum_{n \ge 3} \frac{1}{1 + n^2} \le \frac{1}{10} + 0.322$. Add the first three terms $1 + \frac12 + \frac15 = 1.7$: the sum is at most $2.122$, and at least $1.7 + 0.322 = 2.022$.

**Counterexample (The decrease is necessary).** Let $f$ be $1$ at the point $1$ and $0$ elsewhere. Then $f \ge 0$, $f$ is integrable on $(0, \infty)$ with $\int_0^\infty f = 0$, and $f(0) = 0$. The sum $\sum f(n) = f(1) = 1$ is larger than $f(0) + \int_0^\infty f = 0$. The function is not decreasing on $[0, \infty)$, since $f(0) < f(1)$. A sum of bumps of height $1$ and width $2^{-n}$ around each $n \ge 1$ gives an integrable $f$ with a divergent series.

### The library around it

The module `Mathlib.Analysis.SumIntegralComparisons` holds the finite comparisons `AntitoneOn.sum_le_integral` and `AntitoneOn.integral_le_sum` on $[x_0, x_0 + a]$, the versions for increasing functions, and the passages to the half line. With a start at $N$ in place of $0$, `AntitoneOn.summable_of_integrableOn_Ioi` gives the summability, and `AntitoneOn.abs_tsum_sub_sum_range_le_integral` bounds the tail of a series by $\int_{N-1}^\infty f$. To compute an integral over $(a, \infty)$ from an antiderivative, Volume 18 gives `MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto`. For powers, `integrableOn_Ioi_rpow_iff` says that $x^s$ is integrable on $(t, \infty)$ for $t > 0$ exactly when $s < -1$. Section 4 of this chapter lists these names with the rest of the module.

### Exercises

1. (A) Use the integral bound with $f(x) = e^{-2x}$ to show $\sum_{n \ge 0} e^{-2n} \le \frac32$. Compare with the exact sum.
2. (A) Let $f(x) = (1 + x)^{-3}$. Compute $\int_0^\infty f$, and deduce $1 + \frac18 + \frac{1}{27} + \cdots \le \frac32$.
3. (B) Let $f$ be decreasing on $[0, \infty)$ and integrable on $(0, \infty)$. Show that $f(t) \ge 0$ for each $t > 0$. Hint: if $f(t_0) < 0$, then $|f| \ge |f(t_0)|$ on $[t_0, \infty)$.
4. (B) Let $p > 1$ and $f(x) = (1 + x)^{-p}$. Show that $\sum_{n \ge 1} n^{-p} \le \frac{p}{p - 1}$.
5. (B) Let $f(x) = (1 + x)^{-1}$. Use the finite comparison to show $H_N \ge \int_0^N f = \log(N + 1)$, where $H_N = \sum_{n < N} \frac{1}{n + 1}$. Deduce again that the harmonic series diverges, and that $f$ is not integrable on $(0, \infty)$.
6. (C) Let $f$ be decreasing and nonnegative on $[0, \infty)$. Show that the sequence $\sum_{n < N} f(n) - \int_0^N f$ is increasing and bounded by $f(0)$, so it converges. For $f(x) = (1 + x)^{-1}$ the limit is the constant $\gamma$ of Euler and Mascheroni.

### Notes and history

Many textbooks give the integral test the names of Maclaurin and Cauchy. The two staircases are the upper and lower Riemann sums of $f$ for the partition of $[0, N]$ into intervals of length $1$. The constant $\gamma$ of Exercise 6 is the limit $\lim_N (H_N - \log N)$, and Chapter 5 treats the logarithm.

### Reference

<?reference?>
