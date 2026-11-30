---
title: The Riemann zeta function near s = 1 and at s = 0
kind: theory
modules:
  - Mathlib.NumberTheory.Harmonic.ZetaAsymp
  - Mathlib.NumberTheory.LSeries.ZetaZeros
explains:
  E3: [tendsto_riemannZeta_sub_one_div]
  E2: [riemannZeta₀, riemannZeta₁, riemannZeta_one_ne_zero, deriv_riemannZeta_zero, riemannZeta_conj, riemannZetaZeros]
  E1: auto
lower:
  riemannZeta₀: "the entire function that packages the expansion tendsto_riemannZeta_sub_one_div as zeta(s) = 1/(s - 1) + riemannZeta₀ s"
  riemannZeta₁: "the entire extension of (s - 1) zeta(s), built from riemannZeta₀ for the multiplicative form riemannZeta_eq_inv_sub_mul"
  riemannZeta_one_ne_zero: "a statement about the junk value riemannZeta_one of the definition at the pole, used for riemannZeta_eventually_ne_zero_nhds_one"
  deriv_riemannZeta_zero: "a special value that follows from riemannZeta_eq_mul_completedRiemannZeta₀ and the value riemannZeta_one by a computation of derivatives"
  riemannZeta_conj: "the reflection symmetry of zeta, a direct consequence of the real coefficients and the identity principle"
  riemannZetaZeros: "the name for the zero set riemannZeta ⁻¹' {0}, the subject of the theorems isClosed_riemannZetaZeros and isDiscrete_riemannZetaZeros"
families: []
requires: [V15, V19]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The Riemann zeta function near s = 1 and at s = 0

### Overview

The Riemann zeta function has a simple pole at $s = 1$ with residue $1$. So $\zeta(s) - \frac{1}{s - 1}$ stays bounded near $s = 1$. This section proves that the difference tends to the Euler-Mascheroni constant $\gamma$:
$$\zeta(s) = \frac{1}{s - 1} + \gamma + o(1) \quad (s \to 1).$$
This is the constant term of the Laurent expansion of $\zeta$ at its pole. Chapter 7 uses the pole in this form, through the logarithmic derivative $\zeta'/\zeta$.

The proof has two parts. The first part works on the real half line $s > 1$. There, the series $\sum n^{-s}$ is compared with the integral $\int_1^\infty x^{-s}\,dx = \frac{1}{s - 1}$, and the error is a series of small integrals that converges also at $s = 1$. At $s = 1$ the partial sums of the error series are $\log(N + 1) - H_{N+1} + 1$, so the definition of $\gamma$ gives the value. The second part goes from the real limit to the complex limit with the theorem on removable singularities.

The rest of the section uses the limit. It defines the entire functions $\zeta_0$ and $\zeta_1$ of Mathlib, it shows that the value that Mathlib gives to $\zeta(1)$ is not $0$, it states $\zeta'(0) = -\frac12\log 2\pi$, and it proves the symmetry $\zeta(\bar s) = \overline{\zeta(s)}$. The section needs the harmonic numbers and $\gamma$ of Section 6, and the analytic continuation of $\zeta$ in Section 4.

Notation: $H_n = 1 + \frac12 + \cdots + \frac1n$, and $\gamma = \lim_n(H_n - \log n)$. In Mathlib this limit is `Real.tendsto_harmonic_sub_log`. For $n \ge 1$ and real $s \ge 1$, let
$$t_n(s) = \int_n^{n+1}\frac{x - n}{x^{s+1}}\,dx \quad\text{and}\quad F(s) = \sum_{n \ge 1}t_n(s).$$

### Definitions

**Definition (The regular part of zeta).** The function $\zeta_0 : \mathbb{C} \to \mathbb{C}$ is $\zeta_0(s) = \zeta(s) - \frac{1}{s - 1}$ for $s \neq 1$, and $\zeta_0(1) = \gamma$. The function $\zeta_1$ is $\zeta_1(s) = 1 + (s - 1)\zeta_0(s)$.

The motivation is to remove the pole. For $s \neq 1$ the definitions give $\zeta(s) = \frac{1}{s - 1} + \zeta_0(s)$ and $\zeta(s) = \frac{\zeta_1(s)}{s - 1}$. By the main theorem below, $\zeta_0$ is continuous at $1$. It is complex differentiable at each $s \neq 1$, because $\zeta$ is. A function that is continuous at a point and holomorphic on a punctured disc around it is holomorphic on the disc, by the theorem on removable singularities. So $\zeta_0$ and $\zeta_1$ are entire, with $\zeta_0(1) = \gamma$, $\zeta_1(1) = 1$ and $\zeta_1'(1) = \gamma$.

::: mathlib
`riemannZeta₀` · `Mathlib.NumberTheory.Harmonic.ZetaAsymp`

`riemannZeta₀ s` is `if s = 1 then γ else riemannZeta s - (s - 1)⁻¹`, and `riemannZeta₁ s` is `1 + (s - 1) * riemannZeta₀ s`. They are entire by `differentiable_riemannZeta₀` and `differentiable_riemannZeta₁`. The two decompositions are `riemannZeta_eq_inv_sub_add` and `riemannZeta_eq_inv_sub_mul`, and the values at $1$ are `riemannZeta₀_one`, `riemannZeta₁_one` and `deriv_riemannZeta₁_one`.

<?decl riemannZeta₀?>
<?decl riemannZeta₁?>
:::

**Definition (Zeros of zeta).** The set of zeros of $\zeta$ is $Z = \{s \in \mathbb{C} : \zeta(s) = 0\}$.

The set $Z$ is the subject of the Riemann hypothesis. It contains the trivial zeros $-2, -4, -6, \dots$ by Section 4. It does not contain $1$, by the proposition on $\zeta(1)$ below. It is closed, because $\zeta$ is continuous on $\mathbb{C} \setminus \{1\}$ and has no zeros near $1$. It is discrete, because a nonzero holomorphic function has isolated zeros.

::: mathlib
`riemannZetaZeros` · `Mathlib.NumberTheory.LSeries.ZetaZeros`

The set is defined as the preimage `riemannZeta ⁻¹' {0}`. Because Mathlib gives $\zeta$ a finite value at $1$, the set needs the proposition `riemannZeta_one_ne_zero` to exclude $1$. The topological facts are `isClosed_riemannZetaZeros` and `isDiscrete_riemannZetaZeros`.

<?decl riemannZetaZeros?>
:::

### Theorems and proofs

#### The real part of the argument

**Lemma 1.** For real $s > 1$,
$$F(s) = \frac{1}{s - 1} - \frac{\zeta(s)}{s}.$$

*Proof.* For $x$ in $[n, n + 1]$, $\frac{x - n}{x^{s+1}} = x^{-s} - nx^{-s-1}$. Integration gives
$$t_n(s) = \frac{n^{1-s} - (n + 1)^{1-s}}{s - 1} - \frac{n}{s}\left(n^{-s} - (n + 1)^{-s}\right).$$
Sum over $1 \le n \le N$. The first part telescopes to $\frac{1 - (N + 1)^{1-s}}{s - 1}$. In the second part, $\sum_{n=1}^{N}n\left(n^{-s} - (n + 1)^{-s}\right) = \sum_{n=1}^{N}n^{-s} - N(N + 1)^{-s}$: the coefficient of $m^{-s}$ is $m - (m - 1) = 1$ for $2 \le m \le N$, it is $1$ for $m = 1$, and it is $-N$ for $m = N + 1$. So
$$\sum_{n=1}^{N}t_n(s) = \frac{1 - (N + 1)^{1-s}}{s - 1} - \frac1s\left(\sum_{n=1}^{N}n^{-s} - \frac{N}{(N + 1)^s}\right).$$
As $N \to \infty$, $(N + 1)^{1-s} \to 0$ and $N(N + 1)^{-s} \le (N + 1)^{1-s} \to 0$, because $s > 1$. The sum $\sum_{n \le N}n^{-s}$ tends to $\zeta(s)$. This gives the formula. $\square$

**Lemma 2.** $F(1) = 1 - \gamma$.

*Proof.* At $s = 1$, $t_n(1) = \int_n^{n+1}\left(\frac1x - \frac{n}{x^2}\right)dx = \log(n + 1) - \log n - n\left(\frac1n - \frac{1}{n + 1}\right) = \log(n + 1) - \log n - \frac{1}{n + 1}$. The sum over $1 \le n \le N$ telescopes:
$$\sum_{n=1}^{N}t_n(1) = \log(N + 1) - (H_{N+1} - 1) = 1 - \left(H_{N+1} - \log(N + 1)\right).$$
By the definition of $\gamma$, this tends to $1 - \gamma$. $\square$

**Lemma 3.** $F$ is continuous on $[1, \infty)$.

*Proof.* Each $t_n$ is continuous in $s$, because the integrand is a continuous function of $(x, s)$ on the compact set $[n, n + 1] \times [1, S]$ for each $S$. For $x \ge 1$ and $s \ge 1$, $0 \le \frac{x - n}{x^{s+1}} \le \frac{x - n}{x^2}$, so $0 \le t_n(s) \le t_n(1)$. The series $\sum_n t_n(1)$ converges by Lemma 2. By the Weierstrass M-test, the series $\sum_n t_n(s)$ converges uniformly on $[1, \infty)$, and a uniform limit of continuous functions is continuous. $\square$

**Corollary 4.** For real $s \to 1$ with $s > 1$, $\zeta(s) - \frac{1}{s - 1} \to \gamma$.

*Proof.* By Lemma 1, $\zeta(s) = \frac{s}{s - 1} - sF(s)$ for $s > 1$, so $\zeta(s) - \frac{1}{s - 1} = 1 - sF(s)$. By Lemma 3 and Lemma 2, $1 - sF(s) \to 1 - F(1) = \gamma$. $\square$

#### The limit at the pole

**Theorem (Constant term of zeta at its pole).** As $s \to 1$ in $\mathbb{C}$ with $s \neq 1$,
$$\zeta(s) - \frac{1}{s - 1} \to \gamma.$$

::: mathlib
`tendsto_riemannZeta_sub_one_div` · `Mathlib.NumberTheory.Harmonic.ZetaAsymp`

Mathlib states the limit along the filter `𝓝[≠] 1` of punctured neighbourhoods of $1$ in `ℂ`. The real part of the proof is in the namespace `ZetaAsymptotics`: `ZetaAsymptotics.term` is $t_n(s)$, `ZetaAsymptotics.termTSum` is $F$, and Lemmas 1 to 3 are `ZetaAsymptotics.termTSum_of_lt`, `ZetaAsymptotics.term_tsum_one` and `ZetaAsymptotics.continuousOn_termTSum`.

<?decl tendsto_riemannZeta_sub_one_div?>
:::

The idea of the proof: Corollary 4 gives the limit along the real half line. A holomorphic function with a removable singularity has one limit along all paths, so the real limit is the complex limit.

*Proof.* Let $f(s) = \zeta(s) - \frac{1}{s - 1}$ for $s \neq 1$.

Step 1. By Section 4, $\zeta$ is complex differentiable at each $s \neq 1$ (`differentiableAt_riemannZeta`). The function $\frac{1}{s - 1}$ is too. So $f$ is holomorphic on $\mathbb{C} \setminus \{1\}$.

Step 2. By Section 4, $(s - 1)\zeta(s) \to 1$ as $s \to 1$, $s \neq 1$. This is the case $a = 0$ of the theorem on the residue of the Hurwitz zeta function, and Mathlib has it as `riemannZeta_residue_one`. So $(s - 1)f(s) = (s - 1)\zeta(s) - 1 \to 0$.

Step 3. Riemann's theorem on removable singularities says: if $g$ is holomorphic on a punctured disc around $c$ and $(s - c)g(s) \to 0$ as $s \to c$, then $g$ has a limit at $c$, and $g$ extends to a holomorphic function on the full disc. This is a standard theorem of complex analysis, outside the subject of this volume. Volume 19, Chapter 3 treats it. With Steps 1 and 2, it gives a number $C$ with $f(s) \to C$ as $s \to 1$, $s \neq 1$.

Step 4. The real numbers $s > 1$ tend to $1$ in $\mathbb{C}$ and are not equal to $1$. So $f(s) \to C$ also along real $s \to 1^+$. By Corollary 4, the limit along this path is $\gamma$. A limit is unique, so $C = \gamma$. $\square$

Each hypothesis is needed. Without Step 2, a function that is holomorphic on a punctured disc can have an essential singularity, such as $e^{1/(s-1)}$, and then the real limit says nothing about the complex limit: $e^{1/(s-1)} \to 0$ as $s \to 1^-$ on the real line, but it has no limit at $1$.

#### Consequences at s = 1 and at s = 0

**Proposition.** The value that Mathlib gives to $\zeta$ at $1$ is not $0$.

*Proof.* Mathlib defines $\zeta$ from the Hurwitz zeta function of Section 4, and its value at $1$ is $\zeta(1) = \frac12(\gamma - \log 4\pi)$ (`riemannZeta_one`, Section 6). By Section 6, $\gamma < \frac23 < 1$. Since $4\pi > 8 > e$, $\log 4\pi > 1$. So $\gamma - \log 4\pi < 0$, and $\zeta(1) \neq 0$. $\square$

::: mathlib
`riemannZeta_one_ne_zero` · `Mathlib.NumberTheory.Harmonic.ZetaAsymp`

The value $\zeta(1)$ is a junk value of the definition, so this statement depends on the conventions of Mathlib. With the residue, it gives `riemannZeta_eventually_ne_zero_nhds_one`: $\zeta$ has no zero in a full neighbourhood of $1$, including $1$. The bound on $\gamma$ is `Real.eulerMascheroniConstant_lt_two_thirds`.

<?decl riemannZeta_one_ne_zero?>
:::

**Proposition.** $\zeta'(0) = -\frac12\log 2\pi$.

*Proof idea.* By Section 4, $\Lambda(s) = \pi^{-s/2}\Gamma(s/2)\zeta(s) = \Lambda_0(s) - \frac1s - \frac{1}{1 - s}$ with $\Lambda_0$ entire and $\Lambda_0(1 - s) = \Lambda_0(s)$. With $s\Gamma(s/2) = 2\Gamma(s/2 + 1)$ this gives, near $0$,
$$\zeta(s) = \frac{N(s)}{D(s)}, \quad N(s) = s\Lambda_0(s) - 1 - \frac{s}{1 - s}, \quad D(s) = 2\pi^{-s/2}\Gamma\left(\tfrac s2 + 1\right).$$
The value $\Lambda_0(0) = \Lambda_0(1) = \frac12(\gamma - \log 4\pi) + 1$ comes from $\zeta(1)$ as in the previous proposition. So $N(0) = -1$ and $N'(0) = \Lambda_0(0) - 1 = \frac12(\gamma - \log 4\pi)$. With $\Gamma'(1) = -\gamma$ from Section 6, $D(0) = 2$ and $D'(0) = -\log\pi - \gamma$. The quotient rule gives $\zeta'(0) = \frac{N'(0)D(0) - N(0)D'(0)}{D(0)^2} = \frac{\gamma - \log 4\pi - \log\pi - \gamma}{4} = -\frac{\log 4\pi^2}{4} = -\frac12\log 2\pi$. $\square$

::: mathlib
`deriv_riemannZeta_zero` · `Mathlib.NumberTheory.Harmonic.ZetaAsymp`

The statement is `deriv riemannZeta 0 = -log (2 * π) / 2` in `ℂ`. The proof uses the formula `riemannZeta_eq_mul_completedRiemannZeta₀`, the value `completedRiemannZeta₀_zero` and `Complex.hasDerivAt_Gamma_one`.

<?decl deriv_riemannZeta_zero?>
:::

**Proposition.** For each $s \in \mathbb{C}$, $\zeta(\bar s) = \overline{\zeta(s)}$.

*Proof.* For $\operatorname{Re} s > 1$, $\zeta(\bar s) = \sum_n n^{-\bar s} = \sum_n\overline{n^{-s}} = \overline{\zeta(s)}$, because $n^{-\bar s} = e^{-\bar s\log n}$ and $\log n$ is real. The function $g(s) = \overline{\zeta(\bar s)}$ is holomorphic on $\mathbb{C} \setminus \{1\}$, and it is equal to $\zeta$ on the open set $\operatorname{Re} s > 1$. The set $\mathbb{C} \setminus \{1\}$ is connected, so the identity principle gives $g = \zeta$ on it. At $s = 1$, the value $\zeta(1) = \frac12(\gamma - \log 4\pi)$ is real. $\square$

::: mathlib
`riemannZeta_conj` · `Mathlib.NumberTheory.Harmonic.ZetaAsymp`

Mathlib writes the conjugation as `starRingEnd ℂ`, with the notation `conj`. The identity principle is `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`. The same file proves the symmetry of the completed function, `completedRiemannZeta_conj`.

<?decl riemannZeta_conj?>
:::

By the proposition, the set of zeros of $\zeta$ is symmetric under $s \mapsto \bar s$, and $\zeta$ is real on the real axis.

### Examples

**Example (The error series at s = 1).** By the proof of Lemma 2, $t_1(1) = \log 2 - \frac12 = 0.1931\ldots$ and $t_2(1) = \log\frac32 - \frac13 = 0.0721\ldots$. The partial sum for $N = 2$ is $0.2653\ldots$, and the formula of Lemma 2 gives the same number: $1 - (H_3 - \log 3) = 1 - \frac{11}{6} + 1.0986\ldots = 0.2653\ldots$. The full sum is $F(1) = 1 - \gamma = 0.4227\ldots$, so the terms decrease slowly, like $\frac{1}{2n^2}$.

**Example (The real formula at s = 2).** By Section 2, $\zeta(2) = \frac{\pi^2}{6} = 1.6449\ldots$. Lemma 1 gives $F(2) = 1 - \frac{\zeta(2)}{2} = 0.1775\ldots$. The first term is $t_1(2) = \int_1^2(x^{-2} - x^{-3})\,dx = \frac12 - \frac38 = \frac18$, so the other terms give $0.0525\ldots$. The difference $\zeta(2) - \frac{1}{2 - 1} = 0.6449\ldots$ is $1 - 2F(2)$, as in the proof of Corollary 4.

**Example (A value close to the pole).** At $s = 1.01$ the theorem predicts $\zeta(1.01) \approx 100 + 0.5772 = 100.5772$. The true value is $\zeta(1.01) = 100.5779\ldots$. The next term of the Laurent expansion is of size $0.01 \cdot 0.0728$, which explains the error in the fourth decimal place.

**Example (The numbers at s = 1 and s = 0).** With $\gamma = 0.5772\ldots$ and $\log 4\pi = 2.5310\ldots$, the junk value is $\zeta(1) = \frac12(0.5772 - 2.5310) = -0.9769\ldots$. With $\log 2\pi = 1.8378\ldots$, $\zeta'(0) = -0.9189\ldots$. Together with $\zeta(0) = -\frac12$ from Section 4, the tangent line of $\zeta$ at $0$ is $-\frac12 - 0.9189\,s$.

**Counterexample.** The function `riemannZeta` is not continuous at $1$ in Mathlib. Its value there is the real number $-0.9769\ldots$, but $\lvert\zeta(s)\rvert \to \infty$ as $s \to 1$, by the theorem. So a statement such as "$\zeta$ is continuous on the closed half plane $\operatorname{Re} s \ge 1$" is false in Mathlib. The correct statements use the filter of punctured neighbourhoods, or the entire functions $\zeta_0$ and $\zeta_1$.

### The library around it

The module `Mathlib.NumberTheory.Harmonic.ZetaAsymp` also gives asymptotic forms that the proofs on primes use:

- `riemannZeta_eventually_ne_zero_nhds_one`: $\zeta$ has no zero near $1$.
- `deriv_riemannZeta_eq_neg_inv_sub_sq_add`: $\zeta'(s) = -\frac{1}{(s - 1)^2} + \zeta_0'(s)$ for $s \neq 1$.
- `log_deriv_riemannZeta_add_inv_sub_bounded`: $\frac{\zeta'(s)}{\zeta(s)} + \frac{1}{s - 1}$ is bounded near $1$. Chapter 7 uses this form of the pole.
- `inv_riemannZeta_eq_sub_mul_of_ne_one`: $\frac{1}{\zeta(s)} = \frac{s - 1}{\zeta_1(s)}$ for $s \neq 1$.

The module `Mathlib.NumberTheory.LSeries.ZetaZeros` has the topological facts about the zero set: `isClosed_riemannZetaZeros`, `isDiscrete_riemannZetaZeros` and `IsCompact.inter_riemannZetaZeros_finite`. Section 4 states them. The proposition `RiemannHypothesis` of Section 4 is a statement about this set.

### Exercises

1. (A) Compute $t_3(1)$ and check the formula of Lemma 2 for $N = 3$.
2. (A) Deduce from the theorem that $(s - 1)\zeta(s) \to 1$ as $s \to 1$. Explain why this is not a new proof of Step 2.
3. (A) Use the proposition on conjugation to show that $\zeta(\sigma)$ is real for each real $\sigma$, and that the zeros of $\zeta$ off the real axis come in pairs $s, \bar s$.
4. (B) For real $s > 1$, compare $\sum_{n \ge 1}n^{-s}$ with $\int_1^\infty x^{-s}\,dx$ to show that $\frac{1}{s - 1} \le \zeta(s) \le \frac{1}{s - 1} + 1$. Deduce $0 \le \gamma \le 1$ from the theorem.
5. (B) Show that $\zeta_1$ is entire, that $\zeta_1(1) = 1$ and that $\zeta_1'(1) = \gamma$.
6. (B) Show that $\frac{\zeta'(s)}{\zeta(s)} = -\frac{1}{s - 1} + \gamma + O(s - 1)$ near $s = 1$. Use $\zeta(s) = \frac{\zeta_1(s)}{s - 1}$.
7. (C) Carry out the computation of $\zeta'(0)$ in full: prove $s\Gamma(s/2) = 2\Gamma(s/2 + 1)$, the formula for $\zeta = N/D$ near $0$, and the values of $N$, $N'$, $D$ and $D'$ at $0$.

### Notes and history

The constant $\gamma$ in the expansion is the first of the Stieltjes constants $\gamma_n$, which are the coefficients of the full Laurent series $\zeta(s) = \frac{1}{s - 1} + \sum_{n \ge 0}\frac{(-1)^n}{n!}\gamma_n(s - 1)^n$, with $\gamma_0 = \gamma$. The comparison of a sum with an integral in Lemma 1 is the first step of the Euler-Maclaurin formula. Textbooks often prove the theorem with the formula $\zeta(s) = \frac{s}{s - 1} - s\int_1^\infty\{x\}x^{-s-1}\,dx$ for $\operatorname{Re} s > 0$, which gives the analytic continuation and the limit at the same time. The function $F(s)$ of this section is $\int_1^\infty\{x\}x^{-s-1}\,dx$ for real $s$. The value $\zeta'(0) = -\frac12\log 2\pi$ is the reason that $\prod_n n$ has the regularized value $\sqrt{2\pi}$. Apostol, *Introduction to Analytic Number Theory*, Chapter 12, and Titchmarsh, *The Theory of the Riemann Zeta-Function*, Chapter 2, give the classical proofs.

### Reference

<?reference?>
