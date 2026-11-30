---
title: Bernoulli polynomials and the values of zeta at integers
kind: theory
modules:
  - Mathlib.NumberTheory.ZetaValues
  - Mathlib.NumberTheory.LSeries.HurwitzZetaValues
explains:
  E3: [hasSum_zeta_nat]
  E2: [hasSum_one_div_nat_pow_mul_cos, hasSum_one_div_nat_pow_mul_sin, hasSum_zeta_four, HurwitzZeta.hurwitzZeta_neg_nat, riemannZeta_neg_nat_eq_bernoulli]
  E1: auto
lower:
  hasSum_one_div_nat_pow_mul_cos: "the cosine half of the Fourier series of the Bernoulli polynomial of even degree, the general form of hasSum_zeta_nat at a point x of [0, 1]"
  hasSum_one_div_nat_pow_mul_sin: "the sine half of the Fourier series of the Bernoulli polynomial of odd degree, the companion of hasSum_one_div_nat_pow_mul_cos"
  hasSum_zeta_four: "the case k = 2 of hasSum_zeta_nat, with the Bernoulli number B_4 = -1/30"
  HurwitzZeta.hurwitzZeta_neg_nat: "a consequence of the functional equation HurwitzZeta.hurwitzZeta_one_sub and of the Fourier series of the Bernoulli polynomials in hasSum_one_div_nat_pow_mul_cos and hasSum_one_div_nat_pow_mul_sin"
  riemannZeta_neg_nat_eq_bernoulli: "the case x = 0 of HurwitzZeta.hurwitzZeta_neg_nat, with the value riemannZeta_zero for k = 0"
families: []
requires: [V12.C02, V15, V19]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Bernoulli polynomials and the values of zeta at integers

### Overview

Euler found the sums $\sum n^{-2} = \pi^2/6$ and $\sum n^{-4} = \pi^4/90$, and then a formula for all the sums $\zeta(2k) = \sum_{n \geq 1} n^{-2k}$. Each of them is a rational multiple of $\pi^{2k}$, and the rational factor is a Bernoulli number. Section 2 proves the case $k = 1$ with an elementary argument. This section proves the formula for all $k$.

The method is Fourier analysis on the circle $\mathbb{R}/\mathbb{Z}$. The Bernoulli polynomial $B_k(x)$ on $[0, 1]$, extended with period $1$, is a function on the circle. Integration by parts gives its Fourier coefficients: they are $-k!/(2\pi i n)^k$. For $k \geq 2$ these coefficients are absolutely summable, so the Fourier series converges to the function at each point. The value at $x = 0$ is Euler's formula. The values at other points give the sums $\sum \cos(2\pi n x)/n^{2k}$ and $\sum \sin(2\pi n x)/n^{2k + 1}$.

The second half of the section goes to the negative integers. The functional equation of the Hurwitz zeta function, from Section 4, turns the values at $s = k + 1$ into the values at $s = -k$. The Fourier series of the first half then give $\zeta(-k, x) = -B_{k + 1}(x)/(k + 1)$, and at $x = 0$ the values $\zeta(-k)$.

### Definitions

The Bernoulli numbers $B_n$ in this section follow the convention `bernoulli` of Section 5, with $B_1 = -1/2$. The Bernoulli polynomials are
$$B_k(x) = \sum_{j = 0}^{k} \binom{k}{j} B_j\, x^{k - j},$$
which is `Polynomial.bernoulli k`. The first ones are $B_0(x) = 1$, $B_1(x) = x - \frac12$, $B_2(x) = x^2 - x + \frac16$ and $B_3(x) = x^3 - \frac32 x^2 + \frac12 x$.

**Definition (Bernoulli function).** For $k \in \mathbb{N}$, the Bernoulli function is the real function $x \mapsto B_k(x)$, `bernoulliFun k`. The periodic Bernoulli function $\tilde B_k$ is the function on $\mathbb{R}/\mathbb{Z}$ with $\tilde B_k(x) = B_k(x)$ for $0 \leq x < 1$, `periodizedBernoulli k`.

Four properties of the Bernoulli polynomials are necessary. Property 1 follows from the identity $\binom{k}{j}(k - j) = k\binom{k - 1}{j}$. Property 3 is the recursion of the Bernoulli numbers, and property 4 comes from the generating function of Section 5. Property 2 follows from properties 1 and 3, since $\int_0^1 B_k = (B_{k + 1}(1) - B_{k + 1}(0))/(k + 1)$.

1. $B_k'(x) = k B_{k - 1}(x)$ for $k \geq 1$. This is `hasDerivAt_bernoulliFun`.
2. $\int_0^1 B_k(x)\,dx = 0$ for $k \geq 1$. This is `integral_bernoulliFun_eq_zero`.
3. $B_k(1) = B_k(0) = B_k$ for $k \neq 1$, and $B_1(1) = B_1(0) + 1$. This is `bernoulliFun_eval_one`.
4. $B_k(1 - x) = (-1)^k B_k(x)$. This is `bernoulliFun_eval_one_sub`.

By property 3, the periodic function $\tilde B_k$ is continuous on the circle for $k \neq 1$, `periodizedBernoulli.continuous`. For $k = 1$ it has a jump of size $1$ at $0$.

For a function $f$ on $\mathbb{R}/\mathbb{Z}$, integrable on $[0, 1]$, the Fourier coefficients are
$$\hat f(n) = \int_0^1 f(x)\,e^{-2\pi i n x}\,dx, \qquad n \in \mathbb{Z},$$
`AddCircle.fourierCoeff f n`. The coefficients of the Bernoulli polynomial on $[0, 1]$ are `bernoulliFourierCoeff k n`.

### Theorems and proofs

**Lemma (Fourier coefficients of the Bernoulli polynomials).** Let $k \geq 1$. Then $\hat{\tilde B}_k(0) = 0$ and
$$\hat{\tilde B}_k(n) = -\frac{k!}{(2\pi i n)^k}, \qquad n \neq 0.$$

*Proof.* The coefficient at $n = 0$ is $\int_0^1 B_k = 0$, by property 2. Let $n \neq 0$ and write $c_k = \hat{\tilde B}_k(n)$. The function $v(x) = e^{-2\pi i n x}/(-2\pi i n)$ has derivative $e^{-2\pi i n x}$, and $v(1) = v(0)$. Integration by parts and property 1 give
$$c_k = \bigl[B_k(x)v(x)\bigr]_0^1 - k\int_0^1 B_{k - 1}(x)v(x)\,dx = \frac{B_k(1) - B_k(0)}{-2\pi i n} - \frac{k\,c_{k - 1}}{-2\pi i n}.$$
By property 3, $B_k(1) - B_k(0)$ is $1$ for $k = 1$ and $0$ for $k \geq 2$. Since $B_0 = 1$ and $n \neq 0$, $c_0 = \int_0^1 e^{-2\pi i n x}\,dx = 0$. So $c_1 = 1/(-2\pi i n) = -1!/(2\pi i n)$. For $k \geq 1$, the recursion gives
$$c_{k + 1} = \frac{(k + 1)c_k}{2\pi i n} = -\frac{(k + 1)\,k!}{(2\pi i n)^{k + 1}} = -\frac{(k + 1)!}{(2\pi i n)^{k + 1}},$$
which completes the induction. $\square$

::: mathlib
`bernoulliFourierCoeff_eq` · `Mathlib.NumberTheory.ZetaValues`

The statement is `bernoulliFourierCoeff k n = -k ! / (2 * π * I * n) ^ k` for `k ≠ 0` and all `n : ℤ`. At `n = 0` the right side is a division by zero, which is $0$ in Lean, and this agrees with the coefficient. The recursion of the proof is `bernoulliFourierCoeff_recurrence`, and the version for the function on the circle is `fourierCoeff_bernoulli_eq`.

<?decl bernoulliFourierCoeff_eq?>
:::

The next step needs one result of Fourier analysis on the circle, from Volume 19: if $f$ is continuous on $\mathbb{R}/\mathbb{Z}$ and $\sum_{n \in \mathbb{Z}}\lvert\hat f(n)\rvert < \infty$, then $f(x) = \sum_{n \in \mathbb{Z}}\hat f(n)e^{2\pi i n x}$ for each $x$. The reason is short. The series converges uniformly to a continuous function $g$, and $g$ has the same Fourier coefficients as $f$. A continuous function on the circle with all Fourier coefficients $0$ is $0$, since the trigonometric polynomials are dense in the continuous functions. So $f = g$. In Mathlib this is `AddCircle.hasSum_fourier_series_apply_of_summable`.

**Theorem (Fourier series of the Bernoulli polynomials).** Let $k \geq 2$ and $0 \leq x \leq 1$. Then
$$\sum_{n \in \mathbb{Z},\ n \neq 0} \frac{e^{2\pi i n x}}{n^k} = -\frac{(2\pi i)^k}{k!}\,B_k(x).$$

*Proof.* Since $k \neq 1$, $\tilde B_k$ is continuous on the circle. By the Lemma, $\lvert\hat{\tilde B}_k(n)\rvert = k!\,(2\pi)^{-k}\lvert n\rvert^{-k}$ for $n \neq 0$, and $\sum_{n \neq 0}\lvert n\rvert^{-k}$ converges for $k \geq 2$. So the result of Volume 19 applies, and for $0 \leq x < 1$
$$B_k(x) = \tilde B_k(x) = \sum_{n \neq 0} -\frac{k!}{(2\pi i n)^k}e^{2\pi i n x} = -\frac{k!}{(2\pi i)^k}\sum_{n \neq 0}\frac{e^{2\pi i n x}}{n^k}.$$
Multiply by $-(2\pi i)^k/k!$. At $x = 1$ both sides have the same value as at $x = 0$: the left side has period $1$, and $B_k(1) = B_k(0)$ by property 3. $\square$

::: mathlib
`hasSum_one_div_pow_mul_fourier_mul_bernoulliFun` · `Mathlib.NumberTheory.ZetaValues`

The statement is a `HasSum` over `n : ℤ` of `1 / n ^ k * fourier n x`, with sum `-(2 * π * I) ^ k / k ! * bernoulliFun k x`, for `2 ≤ k` and `x ∈ Icc 0 1`. The term at $n = 0$ is $1/0 = 0$ in Lean, so the sum over all of $\mathbb{Z}$ is the sum over $n \neq 0$. The form with the terms $n$ and $-n$ together, as a sum over `ℕ`, is `hasSum_one_div_nat_pow_mul_fourier`.

<?decl hasSum_one_div_pow_mul_fourier_mul_bernoulliFun?>
:::

Put the terms $n$ and $-n$ together. Since $(-n)^k = (-1)^k n^k$, the pair gives $n^{-k}\bigl(e^{2\pi i n x} + (-1)^k e^{-2\pi i n x}\bigr)$. For even $k$ this is $2n^{-k}\cos(2\pi n x)$, and for odd $k$ it is $2i\,n^{-k}\sin(2\pi n x)$. With $(2\pi i)^{2k} = (-1)^k(2\pi)^{2k}$ and $(2\pi i)^{2k + 1} = (-1)^k i\,(2\pi)^{2k + 1}$, the Theorem becomes two real formulas.

**Corollary (Cosine and sine series).** Let $k \geq 1$ and $0 \leq x \leq 1$. Then
$$\sum_{n \geq 1}\frac{\cos 2\pi n x}{n^{2k}} = \frac{(-1)^{k + 1}(2\pi)^{2k}}{2\,(2k)!}B_{2k}(x), \qquad \sum_{n \geq 1}\frac{\sin 2\pi n x}{n^{2k + 1}} = \frac{(-1)^{k + 1}(2\pi)^{2k + 1}}{2\,(2k + 1)!}B_{2k + 1}(x).$$

*Proof.* Apply the Theorem with $2k \geq 2$ and with $2k + 1 \geq 3$ in place of $k$, and divide by $2$ or by $2i$ as above. $\square$

::: mathlib
`hasSum_one_div_nat_pow_mul_cos` · `Mathlib.NumberTheory.ZetaValues`

The hypotheses are `k ≠ 0` and `x ∈ Set.Icc 0 1`. The sum is over `n : ℕ`, with the term at $n = 0$ equal to $0$, and the right side has the Bernoulli polynomial as `Polynomial.eval x (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * k)))`.

<?decl hasSum_one_div_nat_pow_mul_cos?>
:::

::: mathlib
`hasSum_one_div_nat_pow_mul_sin` · `Mathlib.NumberTheory.ZetaValues`

The odd companion, with the same hypotheses `k ≠ 0` and `x ∈ Set.Icc 0 1`, the exponent `2 * k + 1` and the polynomial `Polynomial.bernoulli (2 * k + 1)`.

<?decl hasSum_one_div_nat_pow_mul_sin?>
:::

**Theorem (Euler).** For each integer $k \geq 1$,
$$\zeta(2k) = \sum_{n \geq 1}\frac{1}{n^{2k}} = \frac{(-1)^{k + 1}\,2^{2k - 1}\,\pi^{2k}\,B_{2k}}{(2k)!}.$$

*Proof.* Put $x = 0$ in the cosine series. Then $\cos 0 = 1$ and $B_{2k}(0) = B_{2k}$, so
$$\sum_{n \geq 1}\frac{1}{n^{2k}} = \frac{(-1)^{k + 1}(2\pi)^{2k}}{2\,(2k)!}B_{2k} = \frac{(-1)^{k + 1}\,2^{2k - 1}\pi^{2k}B_{2k}}{(2k)!},$$
since $2^{2k}/2 = 2^{2k - 1}$. $\square$

::: mathlib
`hasSum_zeta_nat` · `Mathlib.NumberTheory.ZetaValues`

The statement is `HasSum (fun n : ℕ ↦ 1 / (n : ℝ) ^ (2 * k)) ((-1) ^ (k + 1) * 2 ^ (2 * k - 1) * π ^ (2 * k) * bernoulli (2 * k) / (2 * k)!)` for `k ≠ 0`. It is a statement about a real series, with the term `1 / 0 = 0` at $n = 0$. The form for the complex function `riemannZeta` is `riemannZeta_two_mul_nat` of Section 4, and `riemannZeta_two_mul_nat'` includes $k = 0$.

<?decl hasSum_zeta_nat?>
:::

**Corollary.** $\sum_{n \geq 1} n^{-4} = \pi^4/90$.

*Proof.* Put $k = 2$ in the Theorem, with $B_4 = -1/30$: the value is $(-1)^3\cdot 2^3\pi^4\cdot(-\frac{1}{30})/4! = 8\pi^4/720 = \pi^4/90$. $\square$

::: mathlib
`hasSum_zeta_four` · `Mathlib.NumberTheory.ZetaValues`

The statement is `HasSum (fun n : ℕ ↦ 1 / (n : ℝ) ^ 4) (π ^ 4 / 90)`. The value of `riemannZeta 4` is `riemannZeta_four`. The case $k = 1$ is `hasSum_zeta_two` of Section 2.

<?decl hasSum_zeta_four?>
:::

**Corollary (Sign and size of the Bernoulli numbers).** For $k \geq 1$, $(-1)^{k + 1}B_{2k} > 0$, and
$$\lvert B_{2k}\rvert = \frac{2\,(2k)!}{(2\pi)^{2k}}\zeta(2k), \qquad \frac{2\,(2k)!}{(2\pi)^{2k}} < \lvert B_{2k}\rvert \leq \frac{\pi^2}{3}\cdot\frac{(2k)!}{(2\pi)^{2k}}.$$

*Proof.* The sum $\zeta(2k)$ is positive, so the sign of $B_{2k}$ is $(-1)^{k + 1}$, and Euler's formula solved for $\lvert B_{2k}\rvert$ is the equation. The bounds follow from $1 < \zeta(2k) \leq \zeta(2) = \pi^2/6$. $\square$

The values at the negative integers come from the functional equation of the Hurwitz zeta function $\zeta(s, x)$ of Section 4. For $s \notin -\mathbb{N}$, and $x \neq 0$ in $\mathbb{R}/\mathbb{Z}$ or $s \neq 1$, it says
$$\zeta(1 - s, x) = (2\pi)^{-s}\,\Gamma(s)\left(e^{-\pi i s/2}F(x, s) + e^{\pi i s/2}F(-x, s)\right),$$
with $F(x, s) = \sum_{n \geq 1} e^{2\pi i n x}n^{-s}$ for $\operatorname{Re}s > 1$. This is `HurwitzZeta.hurwitzZeta_one_sub`, with $F$ = `HurwitzZeta.expZeta`.

**Proposition (Hurwitz zeta at the negative integers).** Let $k \geq 1$ and $0 \leq x \leq 1$. Then
$$\zeta(-k, x) = -\frac{B_{k + 1}(x)}{k + 1}.$$

*Proof.* Put $s = k + 1 \geq 2$ in the functional equation. Then $e^{-\pi i s/2} = (-i)^{k + 1}$ and $e^{\pi i s/2} = i^{k + 1} = (-1)^{k + 1}(-i)^{k + 1}$. Since $(-n)^{k + 1} = (-1)^{k + 1}n^{k + 1}$, the bracket is
$$(-i)^{k + 1}\sum_{n \neq 0}\frac{e^{2\pi i n x}}{n^{k + 1}} = (-i)^{k + 1}\cdot\left(-\frac{(2\pi i)^{k + 1}}{(k + 1)!}B_{k + 1}(x)\right) = -\frac{(2\pi)^{k + 1}}{(k + 1)!}B_{k + 1}(x),$$
by the Fourier series of $B_{k + 1}$ and $(-i)\cdot i = 1$. Multiply by $(2\pi)^{-k - 1}\Gamma(k + 1) = (2\pi)^{-k - 1}k!$. The result is $-k!\,B_{k + 1}(x)/(k + 1)! = -B_{k + 1}(x)/(k + 1)$. $\square$

::: mathlib
`HurwitzZeta.hurwitzZeta_neg_nat` · `Mathlib.NumberTheory.LSeries.HurwitzZetaValues`

The statement is `hurwitzZeta x (-k) = -1 / (k + 1) * ((Polynomial.bernoulli (k + 1)).map (algebraMap ℚ ℂ)).eval (x : ℂ)` for `k ≠ 0` and `x ∈ Icc (0 : ℝ) 1`, with `x` taken to `UnitAddCircle` on the left. Mathlib proves it separately for the even part and the odd part, with `HurwitzZeta.hurwitzZetaEven_one_sub_two_mul_nat` and `HurwitzZeta.hurwitzZetaOdd_neg_two_mul_nat`.

<?decl HurwitzZeta.hurwitzZeta_neg_nat?>
:::

**Corollary (Riemann zeta at the negative integers).** For each $k \in \mathbb{N}$,
$$\zeta(-k) = \frac{(-1)^k B_{k + 1}}{k + 1}.$$
In particular $\zeta(-k) = -B_{k + 1}/(k + 1)$ for odd $k$, and $\zeta(-k) = 0$ for even $k \geq 2$.

*Proof.* For $k = 0$ the value is $\zeta(0) = -\frac12 = B_1$. For $k \geq 1$, $\zeta(s) = \zeta(s, 0)$, and the Proposition at $x = 0$ gives $\zeta(-k) = -B_{k + 1}/(k + 1)$. For odd $k$ this is the formula. For even $k \geq 2$ the index $k + 1 \geq 3$ is odd, so $B_{k + 1} = 0$ and both sides are $0$. $\square$

::: mathlib
`riemannZeta_neg_nat_eq_bernoulli` · `Mathlib.NumberTheory.LSeries.HurwitzZetaValues`

The statement is `riemannZeta (-k) = (-1) ^ k * bernoulli (k + 1) / (k + 1)` for all `k : ℕ`. The case $k = 0$ uses `riemannZeta_zero`, and the identification $\zeta(s) = \zeta(s, 0)$ is `HurwitzZeta.hurwitzZeta_zero`. The form with the other convention for $B_1$ is `riemannZeta_neg_nat_eq_bernoulli'`, which is $-B'_{k + 1}/(k + 1)$.

<?decl riemannZeta_neg_nat_eq_bernoulli?>
:::

### Examples

**Example (The value $\zeta(6)$).** With $B_6 = \frac{1}{42}$, Euler's formula for $k = 3$ gives
$$\zeta(6) = \frac{2^5\pi^6}{42\cdot 720} = \frac{\pi^6}{945}.$$

**Example (An alternating sum).** Put $k = 1$ and $x = \frac12$ in the cosine series. Then $\cos\pi n = (-1)^n$ and $B_2(\frac12) = \frac14 - \frac12 + \frac16 = -\frac{1}{12}$, so
$$\sum_{n \geq 1}\frac{(-1)^n}{n^2} = \frac{(2\pi)^2}{4}\cdot\left(-\frac{1}{12}\right) = -\frac{\pi^2}{12}.$$
The same value follows from $\zeta(2)$: the alternating sum is $-(1 - 2^{1 - 2})\zeta(2) = -\frac12\cdot\frac{\pi^2}{6}$.

**Example (An L-value at $s = 3$).** Put $k = 1$ and $x = \frac14$ in the sine series. The factor $\sin(\pi n/2)$ is the nontrivial character $\chi_4$ modulo $4$, and $B_3(\frac14) = \frac{1}{64} - \frac{3}{32} + \frac18 = \frac{3}{64}$. So
$$L(\chi_4, 3) = \sum_{n \geq 1}\frac{\chi_4(n)}{n^3} = \frac{(2\pi)^3}{2\cdot 3!}\cdot\frac{3}{64} = \frac{\pi^3}{32}.$$
This is `hasSum_L_function_mod_four_eval_three`.

**Example (Values at negative integers).** The Corollary gives $\zeta(-1) = -B_2/2 = -\frac{1}{12}$, $\zeta(-3) = -B_4/4 = \frac{1}{120}$ and $\zeta(-5) = -B_6/6 = -\frac{1}{252}$. The last two are `riemannZeta_neg_three` and `riemannZeta_neg_five`. For the Hurwitz function, $\zeta(-1, \frac12) = -B_2(\frac12)/2 = \frac{1}{24}$. This agrees with the identity $\zeta(s, \frac12) = (2^s - 1)\zeta(s)$ at $s = -1$: $(\frac12 - 1)\cdot(-\frac{1}{12}) = \frac{1}{24}$.

**Example (The size of $B_{2k}$).** The Corollary on the sign and size gives $\lvert B_{20}\rvert > 2\cdot 20!/(2\pi)^{20} \approx 529.1237$. The true value is $B_{20} = -\frac{174611}{330} \approx -529.1242$, and its sign is $(-1)^{11} = -1$, as the Corollary says. So the Bernoulli numbers grow faster than each power of $k$, and the series $\sum B_{2k}t^{2k}/(2k)!$ has radius of convergence $2\pi$.

**Counterexample (The interval for $x$).** The hypothesis $0 \leq x \leq 1$ is necessary. The left side $\zeta(-1, x)$ depends only on $x$ modulo $1$, but the polynomial $B_2(x)$ is not periodic. At $x = 2$ the value is $\zeta(-1, 2) = \zeta(-1, 0) = -\frac{1}{12}$, but $-B_2(2)/2 = -(4 - 2 + \frac16)/2 = -\frac{13}{12}$.

**Counterexample (The odd values).** The method does not give $\zeta(3)$. At $x = 0$ each term of the sine series is $0$, and $B_3(0) = 0$. The value $\zeta(2k + 1)$ for $k \geq 1$ has no known closed form of this type.

### The library around it

The module `Mathlib.NumberTheory.ZetaValues` works with real series and the Fourier analysis of `Mathlib.Analysis.Fourier.AddCircle`. The module `Mathlib.NumberTheory.LSeries.HurwitzZetaValues` transfers the results to the functions `riemannZeta` and `HurwitzZeta.hurwitzZeta` on all of $\mathbb{C}$.

- `hasSum_zeta_nat`: Euler's formula for $\sum n^{-2k}$, $k \neq 0$, as a `HasSum` of a real series.
- `hasSum_one_div_nat_pow_mul_cos`: the sum $\sum \cos(2\pi n x)/n^{2k}$ is a multiple of $B_{2k}(x)$ for $x \in [0, 1]$.
- `hasSum_one_div_nat_pow_mul_sin`: the sum $\sum \sin(2\pi n x)/n^{2k + 1}$ is a multiple of $B_{2k + 1}(x)$ for $x \in [0, 1]$.
- `hasSum_zeta_four`: the sum $\sum n^{-4}$ is $\pi^4/90$.
- `HurwitzZeta.hurwitzZeta_neg_nat`: the value of $\zeta(-k, x)$ is $-B_{k + 1}(x)/(k + 1)$ for $k \neq 0$ and $x \in [0, 1]$.
- `riemannZeta_neg_nat_eq_bernoulli`: the value of $\zeta(-k)$ is $(-1)^kB_{k + 1}/(k + 1)$ for all $k \in \mathbb{N}$.

The Hurwitz results also give the values of the cosine and sine zeta functions of Section 4 at the positive integers, `HurwitzZeta.cosZeta_two_mul_nat` and `HurwitzZeta.sinZeta_two_mul_nat_add_one`. The Bernoulli function has the multiplication theorem `bernoulliFun_mul` and the value at $\frac12$, `bernoulliFun_eval_half`. The module docstring of `HurwitzZetaValues` notes that the formula for $\zeta(0, x)$ is also true, but the library does not prove it there: the Fourier series of $B_1$ converges only conditionally.

### Exercises

1. (A) Use Euler's formula with $B_8 = -\frac{1}{30}$ to show $\zeta(8) = \pi^8/9450$.
2. (A) Put $x = \frac12$ in the cosine series with $k = 2$, and compute $\sum_{n \geq 1}(-1)^{n + 1}n^{-4}$. Check the value against $(1 - 2^{-3})\zeta(4)$.
3. (A) Compute $\zeta(-7)$ from the Corollary with $B_8 = -\frac{1}{30}$.
4. (B) Show that $\sum_{n \geq 0}(2n + 1)^{-2k} = (1 - 2^{-2k})\zeta(2k)$, and compute the sum for $k = 1$ and $k = 2$.
5. (B) Prove the Lemma on the Fourier coefficients for $k = 2$ directly: compute $\int_0^1(x^2 - x + \frac16)e^{-2\pi i n x}\,dx$ with two integrations by parts.
6. (B) Use property 4 of the Bernoulli polynomials to show that the cosine series is symmetric under $x \mapsto 1 - x$ and that the sine series changes sign. Explain the result from the series directly.
7. (C) Combine the Proposition on $\zeta(-k, x)$ with the identity $\sum_{j = 1}^{m}\zeta(s, j/m) = m^s\zeta(s)$ for $\operatorname{Re}s > 1$ to prove the multiplication formula $\sum_{j = 0}^{m - 1}B_{k + 1}(j/m) = m^{-k}B_{k + 1}$ for $k \geq 1$.

### Notes and history

Euler computed $\zeta(2)$ with the product formula of the sine function, and later found the general formula with the Bernoulli numbers. The proof in this section by the Fourier series of the Bernoulli polynomials is the standard one of courses in analysis. The values at the negative integers appear in Riemann's memoir on the distribution of primes, as consequences of the functional equation. The rationality of $\zeta(1 - 2k)$ is the start of the theory of $p$-adic zeta functions: the Kummer congruences between the numbers $(1 - p^{2k - 1})\zeta(1 - 2k)$ make them $p$-adically continuous in $k$. Apéry proved that $\zeta(3)$ is irrational, but no closed form like Euler's is known for the odd values.

### Reference

<?reference?>
