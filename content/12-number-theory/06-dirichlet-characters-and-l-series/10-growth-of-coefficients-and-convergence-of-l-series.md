---
title: Growth of coefficients and convergence of L-series
kind: theory
modules:
  - Mathlib.NumberTheory.LSeries.Basic
  - Mathlib.NumberTheory.LSeries.SumCoeff
explains:
  E3: []
  E2: [LSeriesSummable.isBigO_rpow, LSeriesSummable_of_isBigO_rpow, LSeriesSummable_of_sum_norm_bigO, LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div]
  E1: auto
lower:
  LSeriesSummable.isBigO_rpow: "the bound on the coefficients from the convergence at one point, the asymptotic form of LSeriesSummable.le_const_mul_rpow"
  LSeriesSummable_of_isBigO_rpow: "the comparison test with the series of n to the power x - 1 - Re s, the asymptotic form of LSeriesSummable_of_le_const_mul_rpow"
  LSeriesSummable_of_sum_norm_bigO: "a convergence test from the partial sums of the norms of the coefficients, proved by the Abel summation formula sum_mul_eq_sub_integral_mul"
  LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div: "an Abelian theorem for L-series, the general form of the residue of riemannZeta at 1, from LSeries_eq_mul_integral"
families: []
requires: [V12.C02, V15, V19]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Growth of coefficients and convergence of L-series

### Overview

Section 2 defined the L-series $L(f, s) = \sum_{n \ge 1} f(n)n^{-s}$ of a function $f : \mathbb{N} \to \mathbb{C}$ and proved that it converges absolutely on a half plane $\operatorname{Re}s > \sigma_a$. This section relates the abscissa $\sigma_a$ and the behaviour near its boundary to the size of $f$.

There are two kinds of information about $f$. The first is a bound on the single values $f(n)$. The second is a bound on the partial sums $A(x) = \sum_{1 \le k \le x}f(k)$, or on the sums of $\lvert f(k) \rvert$. Partial sums are often easier to control. For a Dirichlet character $\chi \ne \chi_0$ the values have absolute value $1$ on the units, but the partial sums are bounded. For the divisor function $d(n)$ no bound of the form $d(n) \le C$ holds, but $\sum_{k \le x}d(k)$ is about $x\log x$.

The section proves four results. First, convergence at one point $s$ gives $f(n) = O(n^{\operatorname{Re}s})$. Second, conversely, $f(n) = O(n^{x - 1})$ gives convergence for $\operatorname{Re}s > x$. Third, $\sum_{k \le n}\lvert f(k) \rvert = O(n^r)$ with $r \ge 0$ gives convergence for $\operatorname{Re}s > r$. Fourth, if the mean value $A(n)/n$ tends to $l$, then $(s - 1)L(f, s)$ tends to $l$ as the real number $s$ tends to $1$ from above. For $f = 1$ the fourth result says that $\zeta$ has a simple pole with residue $1$ at $s = 1$. The tool for the last two results is Abel summation, which Section 3 states as `sum_mul_eq_sub_integral_mul`.

### Definitions

**Definition (Big O).** Let $g, h : \mathbb{N} \to \mathbb{C}$. Then $g = O(h)$ if there are $C \ge 0$ and $n_0$ with $\lvert g(n) \rvert \le C\lvert h(n) \rvert$ for all $n \ge n_0$.

Mathlib writes `g =O[Filter.atTop] h`. The bound is only for large $n$. When $h(n) \ne 0$ for all $n \ge 1$, a larger constant gives the bound for all $n \ge 1$, because only finitely many $n$ are below $n_0$.

**Definition (Summatory function).** For $f : \mathbb{N} \to \mathbb{C}$ and real $x \ge 0$, the summatory function is $A(x) = \sum_{1 \le k \le x}f(k)$. The mean value of $f$ is $\lim_{n \to \infty}A(n)/n$, if the limit exists.

The value $f(0)$ does not enter $A$, in the same way as it does not enter $L(f, s)$. The function $A$ is constant on each interval $[n, n + 1)$, so $A(t) = A(\lfloor t \rfloor)$. Mathlib writes $A(n)$ as `∑ k ∈ Finset.Icc 1 n, f k`.

### Theorems and proofs

Write $\sigma = \operatorname{Re}s$. Then $\lvert n^{-s} \rvert = n^{-\sigma}$ for $n \ge 1$.

**Proposition.** If $L(f, s)$ converges absolutely, then $f(n) = O(n^{\sigma})$.

*Proof.* The terms of a convergent series tend to $0$, so $\lvert f(n) \rvert n^{-\sigma} \le C$ for some $C$ and all $n \ge 1$. Multiply by $n^{\sigma}$. $\square$

::: mathlib
`LSeriesSummable.isBigO_rpow` · `Mathlib.NumberTheory.LSeries.Basic`

From `LSeriesSummable f s` it gives `f =O[Filter.atTop] fun n ↦ (n : ℝ) ^ s.re`. The form with an explicit constant for all $n \ne 0$ is `LSeriesSummable.le_const_mul_rpow`.

<?decl LSeriesSummable.isBigO_rpow?>
:::

The converse direction loses $1$ in the exponent, because $\sum n^{-1}$ diverges.

**Proposition.** If $f(n) = O(n^{x - 1})$ for a real $x$, then $L(f, s)$ converges absolutely for $\sigma > x$.

*Proof.* As in the Definition of big O, there is $C$ with $\lvert f(n) \rvert \le Cn^{x - 1}$ for all $n \ge 1$. Then $\lvert f(n)n^{-s} \rvert \le Cn^{x - 1 - \sigma}$. The exponent is $-(1 + \delta)$ with $\delta = \sigma - x > 0$, and $\sum_n n^{-1 - \delta}$ converges. The comparison test gives the claim. $\square$

::: mathlib
`LSeriesSummable_of_isBigO_rpow` · `Mathlib.NumberTheory.LSeries.Basic`

The hypotheses are `x < s.re` and `f =O[Filter.atTop] fun n ↦ (n : ℝ) ^ (x - 1)`, and the conclusion is `LSeriesSummable f s`. The form with a constant for all $n \ne 0$ is `LSeriesSummable_of_le_const_mul_rpow`.

<?decl LSeriesSummable_of_isBigO_rpow?>
:::

The two Propositions fix the abscissa $\sigma_a$ up to an interval of length $1$. Let $\alpha$ be the infimum of the real $x$ with $f(n) = O(n^x)$. The first Proposition gives $\alpha \le \sigma_a$, and the second gives $\sigma_a \le \alpha + 1$. The next result uses the partial sums of $\lvert f \rvert$ and has no such loss.

**Proposition.** Let $r \ge 0$. If $\sum_{k = 1}^n\lvert f(k) \rvert = O(n^r)$, then $L(f, s)$ converges absolutely for $\sigma > r$.

*Proof.* Put $B(t) = \sum_{1 \le k \le t}\lvert f(k) \rvert$. The bound holds for large $n$. For $1 \le t$ the value $t^r$ is at least $1$, because $r \ge 0$. So a larger constant $C$ gives $B(t) \le Ct^r$ for all $t \ge 1$. Abel summation with the weight $t^{-\sigma}$ on $[1, N]$ gives
$$\sum_{k = 1}^N\lvert f(k) \rvert k^{-\sigma} = B(N)N^{-\sigma} + \sigma\int_1^N B(t)t^{-\sigma - 1}\,dt.$$
The first term is at most $CN^{r - \sigma} \le C$. The integral is at most $C\int_1^\infty t^{r - \sigma - 1}\,dt = C/(\sigma - r)$. Here $\sigma > r \ge 0$, so $\sigma > 0$ and both terms are nonnegative. So the partial sums of the series of nonnegative terms $\lvert f(k) \rvert k^{-\sigma}$ are bounded, and the series converges. $\square$

::: mathlib
`LSeriesSummable_of_sum_norm_bigO` · `Mathlib.NumberTheory.LSeries.SumCoeff`

The hypothesis is `(fun n ↦ ∑ k ∈ Finset.Icc 1 n, ‖f k‖) =O[Filter.atTop] fun n ↦ (n : ℝ) ^ r` with `0 ≤ r` and `r < s.re`. The version for nonnegative real coefficients is `LSeriesSummable_of_sum_norm_bigO_and_nonneg`.

<?decl LSeriesSummable_of_sum_norm_bigO?>
:::

The hypothesis $r \ge 0$ cannot be dropped in this proof: the step from large $n$ to all $t \ge 1$ needs $t^r \ge 1$. It is no real loss, since $B$ is increasing, so $B(n) = O(n^r)$ with $r < 0$ forces $f = 0$.

The last result is about the boundary point $s = 1$. Section 3 gives the formula
$$L(f, s) = s\int_1^\infty A(t)t^{-s - 1}\,dt$$
for $\sigma > r \ge 0$, when $A(n) = O(n^r)$ and $L(f, s)$ converges. This is `LSeries_eq_mul_integral`.

**Proposition (Mean value and the pole at $s = 1$).** Suppose that $A(n)/n \to l$ as $n \to \infty$, and that $L(f, s)$ converges for each real $s > 1$. Then $(s - 1)L(f, s) \to l$ as $s \to 1$ with $s$ real and $s > 1$.

*Proof.* Since $A(n)/n$ converges, $A(n) = O(n)$. So the formula of Section 3 holds with $r = 1$ for each real $s > 1$. For real $s > 1$ also $s\int_1^\infty t \cdot t^{-s - 1}\,dt = s/(s - 1)$. Subtract $l$ times this identity from the formula:
$$(s - 1)L(f, s) - ls = s(s - 1)\int_1^\infty\big(A(t) - lt\big)t^{-s - 1}\,dt.$$
Let $\varepsilon > 0$. Since $A(t) = A(\lfloor t \rfloor)$ and $\lfloor t \rfloor/t \to 1$, $A(t)/t \to l$ as $t \to \infty$. So there is $T \ge 1$ with $\lvert A(t) - lt \rvert \le \varepsilon t$ for $t \ge T$. Split the integral at $T$. On $[1, T]$ the function $\lvert A(t) - lt \rvert t^{-s - 1}$ is at most $M = \sup_{[1, T]}\lvert A(t) - lt \rvert$, which is finite because $A$ takes finitely many values on $[1, T]$, so this part is at most $s(s - 1)(T - 1)M$. This tends to $0$ as $s \to 1$. On $[T, \infty)$ the integrand is at most $\varepsilon t^{-s}$, and $\int_1^\infty t^{-s}\,dt = 1/(s - 1)$, so this part is at most $s\varepsilon$. Hence $\limsup_{s \to 1^+}\lvert (s - 1)L(f, s) - ls \rvert \le \varepsilon$. This holds for each $\varepsilon > 0$, and $ls \to l$. $\square$

::: mathlib
`LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div` · `Mathlib.NumberTheory.LSeries.SumCoeff`

The hypotheses are `Filter.Tendsto (fun n ↦ (∑ k ∈ Finset.Icc 1 n, f k) / n) Filter.atTop (nhds l)` and `LSeriesSummable f s` for all real `s > 1`. The limit is along `nhdsWithin 1 (Set.Ioi 1)`, the real numbers $s > 1$. For nonnegative real coefficients the version `LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_and_nonneg` drops the summability hypothesis, which then follows from the third Proposition with $r = 1$.

<?decl LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div?>
:::

The summability hypothesis is needed in general. The mean value controls only the partial sums $A(n)$, and these do not control $\lvert f \rvert$: the last Counterexample below has mean value $0$ and no absolute convergence on $1 < s \le 3/2$.

### Examples

**Example (The zeta function).** Let $f = 1$. Then $A(n) = n$, so $A(n)/n \to 1$, and $\sum_{k \le n}\lvert f(k) \rvert = n = O(n^1)$. The third Proposition gives convergence of $\zeta(s)$ for $\operatorname{Re}s > 1$, and the last one gives $(s - 1)\zeta(s) \to 1$ as $s \to 1^+$. So $\zeta$ has a pole with residue $1$ at $s = 1$, seen from the real axis. The formula of Section 3 becomes $\zeta(s) = s\int_1^\infty\lfloor t \rfloor t^{-s - 1}\,dt$.

**Example (Squares).** Let $f(n) = 1$ if $n$ is a perfect square and $f(n) = 0$ otherwise. Then $A(n) = \lfloor\sqrt n\rfloor = O(n^{1/2})$, so $L(f, s)$ converges for $\operatorname{Re}s > 1/2$ by the third Proposition. Indeed $L(f, s) = \sum_m m^{-2s} = \zeta(2s)$. The bound $f(n) = O(n^0)$ with the second Proposition gives only $\operatorname{Re}s > 1$. Here the partial sums give the exact abscissa, and the values lose $1/2$. The mean value is $0$, so $(s - 1)\zeta(2s) \to 0$, which agrees with $\zeta(2) = \pi^2/6$ from Section 2.

**Example (Powers).** Let $f(n) = n^a$ with real $a \ge 0$. Then $\sum_{k \le n}k^a \le n^{a + 1}$, so $L(f, s) = \zeta(s - a)$ converges for $\operatorname{Re}s > a + 1$. The second Proposition with $x = a + 1$ gives the same half plane.

**Example (A character).** Let $\chi \ne \chi_0$ be a Dirichlet character modulo $q$. Its values on a full period sum to $0$, by the orthogonality of Section 1, so $\lvert A(n) \rvert \le \varphi(q)$ and $A(n)/n \to 0$. The last Proposition gives $(s - 1)L(\chi, s) \to 0$. This is weaker than the truth: $L(\chi, s)$ tends to the finite value $L(\chi, 1)$. For $\chi_0$ the mean value is $\varphi(q)/q$, so $(s - 1)L(\chi_0, s) \to \varphi(q)/q$.

**Counterexample (The mean value does not give absolute convergence).** Let $f(2k - 1) = \sqrt k$ and $f(2k) = -\sqrt k$ for $k \ge 1$. Then $A(2k) = 0$ and $A(2k - 1) = \sqrt k$, so $A(n)/n \to 0$. But $\lvert f(n) \rvert \ge \sqrt{n/2}$, so $\sum\lvert f(n) \rvert n^{-s}$ diverges for $1 < s \le 3/2$, by comparison with $\sum n^{1/2 - s}$. The series converges absolutely for $s > 3/2$ by the second Proposition. So the summability hypothesis of the last Proposition is not a consequence of the mean value.

### The library around it

The results of this section are in two modules.

- `LSeriesSummable.isBigO_rpow`: convergence at $s$ gives $f = O(n^{\operatorname{Re}s})$.
- `LSeriesSummable_of_isBigO_rpow`: $f = O(n^{x - 1})$ gives convergence for $\operatorname{Re}s > x$.
- `LSeriesSummable_of_sum_norm_bigO`: the partial sums of $\lvert f \rvert$ are $O(n^r)$ with $r \ge 0$, so the series converges for $\operatorname{Re}s > r$.
- `LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div`: a mean value $l$ gives $(s - 1)L(f, s) \to l$ as $s \to 1^+$.

The module `Mathlib.NumberTheory.LSeries.Basic` also has the versions with explicit constants, `LSeriesSummable.le_const_mul_rpow` and `LSeriesSummable_of_le_const_mul_rpow`. The module `Mathlib.NumberTheory.LSeries.SumCoeff` has the integral formula `LSeries_eq_mul_integral` of Section 3, its variant `LSeries_eq_mul_integral'` with the hypothesis on the partial sums of $\lvert f \rvert$, and the versions `LSeries_eq_mul_integral_of_nonneg` and `LSeriesSummable_of_sum_norm_bigO_and_nonneg` for real $f \ge 0$. All of them come from the Abel summation formula `sum_mul_eq_sub_integral_mul` in `Mathlib.NumberTheory.AbelSummation`.

### Exercises

1. (A) Show that $L(f, s)$ with $f(n) = (-1)^n$ converges absolutely exactly for $\operatorname{Re}s > 1$, and compute its mean value.
2. (A) Let $d(n)$ be the number of divisors of $n$. Use $d(n) \le 2\sqrt n$ and the second Proposition to show that $L(d, s)$ converges for $\operatorname{Re}s > 3/2$. Then use $\sum_{k \le n}d(k) \le n(1 + \log n)$ and the third Proposition to improve this to $\operatorname{Re}s > 1$.
3. (A) Let $f(n) = \varphi(n)$. Show that $\sum_{k \le n}\varphi(k) \le n^2$, and deduce that $L(\varphi, s)$ converges for $\operatorname{Re}s > 2$.
4. (B) Show that the converse of the first Proposition fails: give $f$ with $f(n) = O(n^0)$ such that $L(f, 0)$ does not converge.
5. (B) Prove that if $A(n) = O(n^r)$ for some $r$ with $0 \le r < 1$ and $L(f, s)$ converges for real $s > 1$, then $(s - 1)L(f, s) \to 0$ as $s \to 1^+$.
6. (B) Let $f$ be the indicator function of the integers coprime to $q$. Show that its mean value is $\varphi(q)/q$, and derive $(s - 1)\sum_{(n, q) = 1}n^{-s} \to \varphi(q)/q$ as $s \to 1^+$. Check the result with the Euler product of Section 2.
7. (C) Let $f(n) \ge 0$ for all $n$ and suppose that $(s - 1)L(f, s) \to l$ as $s \to 1^+$. Show by an example that $A(n)/n$ need not converge. (A result in the other direction needs more hypotheses; it is a Tauberian theorem.)

### Notes and history

The relation between the growth of the partial sums and the half plane of convergence is the theory of the abscissa of a Dirichlet series in Hardy and Riesz, *The General Theory of Dirichlet's Series*, and in Apostol, *Introduction to Analytic Number Theory*, Chapter 11. A result that goes from the coefficients to the function, as the last Proposition, is an Abelian theorem. A result in the other direction, from the behaviour of $L(f, s)$ near $s = 1$ to the mean value of $f$, is a Tauberian theorem. The theorem of Wiener and Ikehara is a Tauberian theorem of this kind, and it gives the prime number theorem. In Mathlib the last Proposition gives the residue of the Dedekind zeta function of a number field.

### Reference

<?reference?>
