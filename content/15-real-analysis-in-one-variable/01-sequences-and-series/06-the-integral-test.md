---
title: The integral test
kind: theory
modules:
  - Mathlib.Analysis.SumIntegralComparisons
explains:
  E3: [AntitoneOn.tsum_le_integral]
  E2: [MonotoneOn.sum_le_integral, MonotoneOn.integral_le_sum, AntitoneOn.sum_le_integral_of_integrableOn, integral_le_sum_mul_Ico_of_antitone_monotone, sum_mul_Ico_le_integral_of_monotone_antitone, AntitoneOn.summable_of_integrableOn_Ioi_zero, AntitoneOn.integral_le_tsum, AntitoneOn.integrableOn_Ioi_zero_of_summable, AntitoneOn.abs_tsum_sub_sum_range_le_integral, AntitoneOn.integral_le_sum_of_integrableOn]
  E1: auto
lower:
  MonotoneOn.sum_le_integral: "the form of AntitoneOn.integral_le_sum for an increasing function, by the same staircase argument"
  MonotoneOn.integral_le_sum: "the form of AntitoneOn.sum_le_integral for an increasing function, by the same staircase argument"
  AntitoneOn.sum_le_integral_of_integrableOn: "a variant of AntitoneOn.sum_le_integral with monotonicity on the half open interval and an integrability hypothesis"
  integral_le_sum_mul_Ico_of_antitone_monotone: "a weighted form of AntitoneOn.integral_le_sum for a product of an antitone and a monotone function"
  sum_mul_Ico_le_integral_of_monotone_antitone: "a weighted form of MonotoneOn.sum_le_integral for a product of a monotone and an antitone function"
  AntitoneOn.summable_of_integrableOn_Ioi_zero: "a step of the proof of AntitoneOn.tsum_le_integral, the case N = 0 of AntitoneOn.summable_of_integrableOn_Ioi"
  AntitoneOn.integral_le_tsum: "the left inequality of the integral test, the companion of AntitoneOn.tsum_le_integral"
  AntitoneOn.integrableOn_Ioi_zero_of_summable: "the converse direction of the integral test, from the series to the integral; the case N = 0 of AntitoneOn.integrableOn_Ioi_of_summable_comp_add"
  AntitoneOn.abs_tsum_sub_sum_range_le_integral: "a tail bound that follows from the lower staircase, the form of AntitoneOn.tsum_le_integral for a start at N"
  AntitoneOn.integral_le_sum_of_integrableOn: "a variant of AntitoneOn.integral_le_sum with monotonicity on the half open interval and an integrability hypothesis"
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

The finite comparison has two variants that the rest of the chapter uses. The first treats increasing functions. The second allows a function that is unbounded near the left end point, such as $x^{-1/2}$ on $(0, 1]$.

**Lemma (Increasing functions and a singular end point).** Let $x_0 \in \mathbb{R}$ and let $a$ be a natural number.
1. If $f$ is increasing on $[x_0, x_0 + a]$, then $\sum_{i < a} f(x_0 + i) \le \int_{x_0}^{x_0 + a} f(x)\,dx \le \sum_{i < a} f(x_0 + i + 1)$.
2. If $f$ is decreasing on $(x_0, x_0 + a]$ and integrable on $[x_0, x_0 + a]$, then $\sum_{i < a} f(x_0 + i + 1) \le \int_{x_0}^{x_0 + a} f(x)\,dx$.
3. If $f$ is decreasing on $[x_0, x_0 + a)$ and integrable on $[x_0, x_0 + a]$, then $\int_{x_0}^{x_0 + a} f(x)\,dx \le \sum_{i < a} f(x_0 + i)$.

*Proof.* For part 1, $f$ is integrable by property 1. Integrate $f(x_0 + i) \le f(x) \le f(x_0 + i + 1)$ over $[x_0 + i, x_0 + i + 1]$ and add the $a$ inequalities. For part 2, the decrease gives $f(x) \ge f(x_0 + i + 1)$ for $x \in (x_0 + i, x_0 + i + 1]$. The left end point is a set of measure zero, so the integral of $f$ over $[x_0 + i, x_0 + i + 1]$ is at least $f(x_0 + i + 1)$. Add over $i$. Property 1 does not apply in part 2, because $f$ can be unbounded near $x_0$. So the integrability is a hypothesis. Part 3 is the same argument with $f(x) \le f(x_0 + i)$ for $x \in [x_0 + i, x_0 + i + 1)$, where the right end point has measure zero. $\square$

::: mathlib
`MonotoneOn.sum_le_integral` · `Mathlib.Analysis.SumIntegralComparisons`

`MonotoneOn f (Set.Icc x₀ (x₀ + a)) → ∑ i ∈ Finset.range a, f (x₀ + i) ≤ ∫ x in x₀..x₀ + a, f x`, with `a : ℕ`. The upper bound is `MonotoneOn.integral_le_sum`, with the values `f (x₀ + ↑(i + 1))`. Part 2 is `AntitoneOn.sum_le_integral_of_integrableOn`, with the hypotheses `AntitoneOn f (Set.Ioc x₀ (x₀ + a))` and `IntegrableOn f (Set.Icc x₀ (x₀ + a))`. Part 3 is `AntitoneOn.integral_le_sum_of_integrableOn`, with `AntitoneOn f (Set.Ico x₀ (x₀ + a))`.

<?decl MonotoneOn.sum_le_integral?>
:::

**Lemma (Products of monotone functions).** Let $a \le b$ be natural numbers. Let $f$ be decreasing on $[a, b]$ and $g$ increasing on $[a - 1, b - 1]$, with $f(b) \ge 0$ and $g(a - 1) \ge 0$. Then
$$\int_a^b f(x)\,g(x - 1)\,dx \le \sum_{i = a}^{b - 1} f(i)\,g(i).$$
If $f$ is increasing on $[a, b]$ and $g$ is decreasing on $[a - 1, b - 1]$, with $f(a) \ge 0$ and $g(b - 1) \ge 0$, then the reverse inequality holds.

*Proof.* Let $a \le i < b$ and $x \in [i, i + 1]$, so $x - 1 \in [i - 1, i]$. In the first case, $0 \le f(b) \le f(x) \le f(i)$ and $0 \le g(a - 1) \le g(x - 1) \le g(i)$. The product of two inequalities between nonnegative numbers gives $f(x)\,g(x - 1) \le f(i)\,g(i)$. Integrate over $[i, i + 1]$ and add over $i$. The integral exists, because a product of two bounded monotone functions is bounded and measurable. In the second case, $f(x) \ge f(i) \ge f(a) \ge 0$ and $g(x - 1) \ge g(i) \ge g(b - 1) \ge 0$, and the same steps give the reverse inequality. $\square$

The shift $x - 1$ in $g$ puts both factors on the same side of their values at $i$. Without the shift, the two factors move in opposite directions on $[i, i + 1]$, and no inequality follows.

::: mathlib
`integral_le_sum_mul_Ico_of_antitone_monotone` · `Mathlib.Analysis.SumIntegralComparisons`

The first case, with the sum over `Finset.Ico a b` and the hypotheses `a ≤ b`, `AntitoneOn f (Set.Icc ↑a ↑b)`, `MonotoneOn g (Set.Icc (↑a - 1) (↑b - 1))`, `0 ≤ f ↑b` and `0 ≤ g (↑a - 1)`. The second case is `sum_mul_Ico_le_integral_of_monotone_antitone`. The module `Mathlib.Analysis.SumIntegralExpDecay` applies the second case with $f(x) = x^k$ and $g(x) = e^{-cx}$ to bound $\sum_{i < M} i^k e^{-ci}$.

<?decl integral_le_sum_mul_Ico_of_antitone_monotone?>
:::

**Lemma (Summability).** Let $f$ be decreasing on $[0, \infty)$, integrable on $(0, \infty)$, and $f(t) \ge 0$ for $t > 0$. Then every term $f(n)$ is nonnegative, and $\sum_{n \ge 0} f(n)$ converges.

*Proof.* For $n \ge 1$, $f(n) \ge 0$ by hypothesis. For $n = 0$, $f(0) \ge f(1) \ge 0$, because $f$ is decreasing. Put $I = \int_0^\infty f$. For each $N$, the first inequality of the finite comparison and property 3 give
$$\sum_{n = 0}^{N} f(n) = f(0) + \sum_{i < N} f(i + 1) \le f(0) + \int_0^N f \le f(0) + I.$$
So the partial sums of a series of nonnegative terms are bounded by $f(0) + I$. By the comparison test of Section 3, the series converges. $\square$

::: mathlib
`AntitoneOn.summable_of_integrableOn_Ioi_zero` · `Mathlib.Analysis.SumIntegralComparisons`

`Summable fun n : ℕ ↦ f n`, with the three hypotheses of the lemma: `AntitoneOn f (Set.Ici 0)`, `IntegrableOn f (Set.Ioi 0)` and `∀ t ∈ Set.Ioi 0, 0 ≤ f t`. It is the case of a start at $0$ of `AntitoneOn.summable_of_integrableOn_Ioi`.

<?decl AntitoneOn.summable_of_integrableOn_Ioi_zero?>
:::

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

The left inequality in Mathlib is `AntitoneOn.integral_le_tsum`, and the direction from the series to the integral is `AntitoneOn.integrableOn_Ioi_zero_of_summable`, the case of a start at $0$ of `AntitoneOn.integrableOn_Ioi_of_summable_comp_add`.

**Corollary (A bound for the tail).** Let $N \ge 1$. Let $f$ be decreasing on $[N - 1, \infty)$, integrable on $(N - 1, \infty)$, with $f(t) \ge 0$ for $t > N - 1$. Then $\sum_n f(n)$ converges, and
$$\left|\sum_{n = 0}^{\infty} f(n) - \sum_{n < N} f(n)\right| \le \int_{N-1}^\infty f(x)\,dx.$$

*Proof.* Apply the summability lemma to $x \mapsto f(x + N - 1)$; a finite number of terms does not change the convergence. The difference is the tail $\sum_{n \ge N} f(n)$, which is nonnegative. For $n \ge N$, $f(n) \le f(x)$ on $[n - 1, n]$, so $f(n) \le \int_{n-1}^n f$. Add over $n \ge N$. $\square$

In Mathlib this is `AntitoneOn.abs_tsum_sub_sum_range_le_integral`, with the hypothesis `1 ≤ N`. For $f(x) = (1 + x)^{-2}$ and $N = 10$ it says that $\sum_{n < 10} (n + 1)^{-2}$ is within $\frac{1}{10}$ of $\frac{\pi^2}{6}$.

### Examples

**Example (The series of $1/(n+1)^2$).** Let $f(x) = (1 + x)^{-2}$. It is positive and decreasing on $[0, \infty)$. The function $F(x) = -(1 + x)^{-1}$ has $F' = f$, so $\int_0^N f = F(N) - F(0) = 1 - \frac{1}{N + 1}$, and property 4 gives $\int_0^\infty f = 1$. The integral bound gives
$$\sum_{n = 0}^{\infty} \frac{1}{(n + 1)^2} \le f(0) + 1 = 2,$$
and the integral test gives the lower bound $1$. The true value is $\pi^2/6 \approx 1.645$ (`hasSum_zeta_two`), inside $[1, 2]$. Section 3 obtained the same upper bound $2$ by a telescoping sum.

**Example (A geometric series).** Let $f(x) = e^{-x}$. Then $f(0) = 1$ and $\int_0^\infty e^{-x}\,dx = 1$ (`integral_exp_neg_Ioi_zero`). The integral test gives $1 \le \sum_{n \ge 0} e^{-n} \le 2$. The exact sum is $\frac{1}{1 - e^{-1}} = \frac{e}{e - 1} \approx 1.582$, by the geometric series of Section 3.

**Example (A shift of the index).** Let $f(x) = (1 + x^2)^{-1}$. It is decreasing on $[0, \infty)$, and $\int_0^\infty f = \frac{\pi}{2}$ (`integral_Ioi_inv_one_add_sq` with $i = 0$). So
$$\frac{\pi}{2} \le \sum_{n = 0}^{\infty} \frac{1}{1 + n^2} \le 1 + \frac{\pi}{2}.$$
The bounds are $1.571$ and $2.571$, and the sum is about $2.077$. To improve the bound, apply the theorem to $g(x) = f(x + 3)$, which is also decreasing and integrable. With $\int_0^\infty g = \frac{\pi}{2} - \arctan 3 \approx 0.322$, it gives $\sum_{n \ge 3} \frac{1}{1 + n^2} \le \frac{1}{10} + 0.322$. Add the first three terms $1 + \frac12 + \frac15 = 1.7$: the sum is at most $2.122$, and at least $1.7 + 0.322 = 2.022$.

**Counterexample (The decrease is necessary).** Let $f$ be $1$ at the point $1$ and $0$ elsewhere. Then $f \ge 0$, $f$ is integrable on $(0, \infty)$ with $\int_0^\infty f = 0$, and $f(0) = 0$. The sum $\sum f(n) = f(1) = 1$ is larger than $f(0) + \int_0^\infty f = 0$. The function is not decreasing on $[0, \infty)$, since $f(0) < f(1)$. A sum of bumps of height $1$ and width $2^{-n}$ around each $n \ge 1$ gives an integrable $f$ with a divergent series.

**Example (A function with a singular end point).** Let $f(x) = x^{-1/2}$ for $x > 0$ and $f(0) = 0$. It is decreasing on $(0, N]$ but not on $[0, N]$, and it is unbounded near $0$. It is integrable on $[0, N]$ with $\int_0^N x^{-1/2}\,dx = 2\sqrt{N}$. Part 2 of the lemma on a singular end point gives $\sum_{n = 1}^{N} n^{-1/2} \le 2\sqrt{N}$. For $N = 100$ the sum is about $18.59$, and the bound is $20$.

**Example (A weighted sum).** Let $c > 0$, $f(x) = x$ and $g(x) = e^{-cx}$. Then $f$ is increasing with $f(1) = 1 \ge 0$, and $g$ is decreasing and positive. The lemma on products, with $a = 1$ and $b = N$, gives
$$\sum_{i = 1}^{N - 1} i\,e^{-ci} \le \int_1^N x\,e^{-c(x - 1)}\,dx \le e^{c} \int_0^\infty x\,e^{-cx}\,dx = \frac{e^{c}}{c^2}.$$
For $c = 1$ the bound is $e \approx 2.718$, and the full sum $\sum_{i \ge 1} i e^{-i} = e/(e - 1)^2 \approx 0.921$ lies below it.

### The library around it

The module `Mathlib.Analysis.SumIntegralComparisons` holds the finite comparisons `AntitoneOn.sum_le_integral` and `AntitoneOn.integral_le_sum` on $[x_0, x_0 + a]$, the versions for increasing functions, and the passages to the half line. With a start at $N$ in place of $0$, `AntitoneOn.summable_of_integrableOn_Ioi` gives the summability, and `AntitoneOn.abs_tsum_sub_sum_range_le_integral` bounds the tail of a series by $\int_{N-1}^\infty f$. To compute an integral over $(a, \infty)$ from an antiderivative, Volume 18 gives `MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto`. For powers, `integrableOn_Ioi_rpow_iff` says that $x^s$ is integrable on $(t, \infty)$ for $t > 0$ exactly when $s < -1$. Section 4 of this chapter lists these names with the rest of the module.

Four names of this section at the level of a statement:

- `AntitoneOn.integral_le_tsum`: `∫ x in Set.Ioi 0, f x ≤ ∑' n : ℕ, f n` for `f` antitone on `Set.Ici 0`, summable on the naturals and nonnegative on `Set.Ioi 0`.
- `AntitoneOn.integrableOn_Ioi_zero_of_summable`: under the same hypotheses, `IntegrableOn f (Set.Ioi 0)`.
- `AntitoneOn.abs_tsum_sub_sum_range_le_integral`: the corollary on the tail, with the integral `∫ x in Set.Ioi (N - 1), f x`.
- `AntitoneOn.integral_le_sum_of_integrableOn`: part 3 of the lemma, `∫ x in x₀..x₀ + a, f x ≤ ∑ i ∈ Finset.range a, f (x₀ + i)`.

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
