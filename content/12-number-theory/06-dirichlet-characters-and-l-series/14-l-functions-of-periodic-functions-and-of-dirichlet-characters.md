---
title: L-functions of periodic functions and of Dirichlet characters
kind: theory
modules:
  - Mathlib.NumberTheory.LSeries.ZMod
  - Mathlib.NumberTheory.LSeries.DirichletContinuation
explains:
  E2: [ZMod.LFunction_eq_LSeries, ZMod.differentiableAt_LFunction, ZMod.differentiableAt_completedLFunction, ZMod.LFunction_eq_completed_div_gammaFactor_even, ZMod.LFunction_eq_completed_div_gammaFactor_odd, ZMod.LFunction_one_sub, ZMod.completedLFunction_one_sub_even, ZMod.completedLFunction_one_sub_odd, DirichletCharacter.rootNumber, DirichletCharacter.differentiable_LFunction, DirichletCharacter.differentiable_completedLFunction, DirichletCharacter.LFunction_eq_completed_div_gammaFactor]
  E1: auto
lower:
  ZMod.LFunction_eq_LSeries: "the agreement of the definition ZMod.LFunction with LSeries for Re s > 1, from the series of the Hurwitz zeta function"
  ZMod.differentiableAt_LFunction: "the holomorphy of ZMod.LFunction away from 1, from HurwitzZeta.differentiableAt_hurwitzZeta and the cancellation of the poles when the sum of the values is 0"
  ZMod.differentiableAt_completedLFunction: "the holomorphy of ZMod.completedLFunction away from its two possible poles, read off from the formula ZMod.completedLFunction_eq"
  ZMod.LFunction_eq_completed_div_gammaFactor_even: "the relation between ZMod.LFunction and ZMod.completedLFunction for an even function, a step from the completed to the plain functional equation"
  ZMod.LFunction_eq_completed_div_gammaFactor_odd: "the odd companion of ZMod.LFunction_eq_completed_div_gammaFactor_even, with the gamma factor at s + 1"
  ZMod.LFunction_one_sub: "the functional equation of ZMod.LFunction, a sum over the classes mod N of HurwitzZeta.hurwitzZeta_one_sub, through ZMod.LFunction_dft"
  ZMod.completedLFunction_one_sub_even: "the completed functional equation for an even function on ZMod N, the step from which DirichletCharacter.IsPrimitive.completedLFunction_one_sub follows for even characters"
  ZMod.completedLFunction_one_sub_odd: "the completed functional equation for an odd function on ZMod N, the step from which DirichletCharacter.IsPrimitive.completedLFunction_one_sub follows for odd characters"
  DirichletCharacter.rootNumber: "the constant of the functional equation DirichletCharacter.IsPrimitive.completedLFunction_one_sub, a normalized Gauss sum"
  DirichletCharacter.differentiable_LFunction: "the case of a nontrivial character of ZMod.differentiableAt_LFunction, through MulChar.sum_eq_zero_of_ne_one"
  DirichletCharacter.differentiable_completedLFunction: "the case of a nontrivial character of ZMod.differentiableAt_completedLFunction"
  DirichletCharacter.LFunction_eq_completed_div_gammaFactor: "the form for characters of ZMod.LFunction_eq_completed_div_gammaFactor_even and ZMod.LFunction_eq_completed_div_gammaFactor_odd, with DirichletCharacter.even_or_odd"
families: []
requires: [V12.C02, V15, V19]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## L-functions of periodic functions and of Dirichlet characters

### Overview

A Dirichlet character modulo $N$ is a function on $\mathbb{Z}/N$. Many properties of its L-function do not use the multiplicativity: they hold for each function $\Phi : \mathbb{Z}/N \to \mathbb{C}$, that is, for each periodic sequence $\Phi(n)$ with period $N$. Mathlib proves them in this generality, and then specializes them to characters. This section follows the same plan.

The L-function of $\Phi$ is a finite linear combination of Hurwitz zeta functions $\zeta(s, j/N)$, from Section 4. So it inherits their analytic continuation, with at most a simple pole at $s = 1$, and their functional equation. In the functional equation, the function $\Phi$ goes to its discrete Fourier transform $\hat\Phi$. The completed L-function multiplies by a gamma factor, which depends on the parity of $\Phi$.

For a primitive character $\chi$, the Fourier transform $\hat\chi$ is a Gauss sum times $\bar\chi$, by Section 1. Then the functional equation relates $\chi$ to $\bar\chi$, with a constant of absolute value $1$, the root number. Section 4 states this result, `DirichletCharacter.IsPrimitive.completedLFunction_one_sub`. This section gives the steps that lead to it.

### Definitions

Fix $N \geq 1$ and $\Phi : \mathbb{Z}/N \to \mathbb{C}$. The function $\Phi$ is *even* if $\Phi(-j) = \Phi(j)$ for all $j$, and *odd* if $\Phi(-j) = -\Phi(j)$ for all $j$. These are `Function.Even` and `Function.Odd`. Each $\Phi$ is the sum of an even function and an odd function.

**Definition (Discrete Fourier transform).** The discrete Fourier transform of $\Phi$ is
$$\hat\Phi(k) = \sum_{j \in \mathbb{Z}/N} e^{-2\pi i jk/N}\,\Phi(j), \qquad k \in \mathbb{Z}/N.$$
This is `ZMod.dft Φ`, with the notation `𝓕 Φ`, and `ZMod.dft_apply` gives the formula. The character $j \mapsto e^{2\pi i j/N}$ is `ZMod.stdAddChar`.

**Definition (L-function on $\mathbb{Z}/N$).** The L-function of $\Phi$ is
$$L(\Phi, s) = N^{-s}\sum_{j \in \mathbb{Z}/N}\Phi(j)\,\zeta(s, j/N),$$
`ZMod.LFunction Φ s` of Section 4, with the Hurwitz zeta function `HurwitzZeta.hurwitzZeta` at the point $j/N$ of $\mathbb{R}/\mathbb{Z}$.

**Definition (Completed L-function).** The completed L-function `ZMod.completedLFunction Φ s` is the same sum with $\zeta(s, j/N)$ replaced by the sum of the completed even and odd Hurwitz functions, `HurwitzZeta.completedHurwitzZetaEven` and `HurwitzZeta.completedHurwitzZetaOdd`. It is meaningful for even or odd $\Phi$. For even $\Phi$ the odd parts cancel, and for odd $\Phi$ the even parts cancel.

**Definition (Root number).** Let $\chi$ be a Dirichlet character modulo $N$, with $\delta = 0$ if $\chi$ is even and $\delta = 1$ if $\chi$ is odd. The gamma factor of $\chi$ is $\Gamma_{\mathbb{R}}(s + \delta)$, `DirichletCharacter.gammaFactor`, and the root number is
$$w(\chi) = \frac{g(\chi)}{i^{\delta}\sqrt N}, \qquad g(\chi) = \sum_{j \in \mathbb{Z}/N}\chi(j)e^{2\pi i j/N}.$$
This is `DirichletCharacter.rootNumber χ`. It is the constant in the functional equation of a primitive character, and the last Proposition below shows that it has absolute value $1$ for such $\chi$.

The L-function and the completed L-function of $\chi$ are `DirichletCharacter.LFunction χ` and `DirichletCharacter.completedLFunction χ`, the functions of $\Phi = \chi$.

### Theorems and proofs

Write $F(a, s)$ for `HurwitzZeta.expZeta a s`, which is $\sum_{n \geq 1}e^{2\pi i a n}n^{-s}$ for $\operatorname{Re}s > 1$, as in Section 4.

**Proposition (The L-series).** If $\operatorname{Re}s > 1$, then $L(\Phi, s) = \sum_{n \geq 1}\Phi(n)n^{-s}$.

*Proof.* Take the representatives $j = 0, 1, \dots, N - 1$. For $1 \leq j \leq N - 1$, the series of the Hurwitz function gives $N^{-s}\zeta(s, j/N) = \sum_{m \geq 0}(Nm + j)^{-s}$, the sum of $n^{-s}$ over the $n \geq 1$ with $n \equiv j \pmod N$. For $j = 0$, $\zeta(s, 0) = \zeta(s)$ and $N^{-s}\zeta(s) = \sum_{m \geq 1}(Nm)^{-s}$, the sum over the $n \geq 1$ with $n \equiv 0$. The series converge absolutely, so the sum over $j$ of $\Phi(j)$ times these series is $\sum_{n \geq 1}\Phi(n)n^{-s}$. $\square$

::: mathlib
`ZMod.LFunction_eq_LSeries` · `Mathlib.NumberTheory.LSeries.ZMod`

For `1 < re s`, `ZMod.LFunction Φ s` is `LSeries (fun n ↦ Φ n) s`. So `ZMod.LFunction` is the continuation of the L-series to all of $\mathbb{C}$.

<?decl ZMod.LFunction_eq_LSeries?>
:::

**Proposition (Holomorphy).** The function $L(\Phi, s)$ is holomorphic on $\mathbb{C} \setminus \{1\}$. If $\sum_j\Phi(j) = 0$, it is entire.

*Proof.* Each $\zeta(s, a)$ is holomorphic away from $s = 1$, by Section 4, and $N^{-s}$ is entire. So the finite sum is holomorphic away from $1$. If $\sum_j\Phi(j) = 0$, then $\sum_j\Phi(j)\zeta(s, 0) = 0$, so
$$L(\Phi, s) = N^{-s}\sum_j\Phi(j)\left(\zeta(s, j/N) - \zeta(s, 0)\right).$$
The difference of two Hurwitz functions is entire, because the poles at $s = 1$ have the same residue $1$. This is `HurwitzZeta.differentiable_hurwitzZeta_sub_hurwitzZeta`. $\square$

::: mathlib
`ZMod.differentiableAt_LFunction` · `Mathlib.NumberTheory.LSeries.ZMod`

`ZMod.LFunction Φ` is differentiable at `s` if `s ≠ 1 ∨ ∑ j, Φ j = 0`. The residue at $1$ is $\frac1N\sum_j\Phi(j)$, by `ZMod.LFunction_residue_one`.

<?decl ZMod.differentiableAt_LFunction?>
:::

**Lemma (Fourier transform and exponential zeta).** If $\Phi(0) = 0$ or $s \neq 1$, then
$$L(\hat\Phi, s) = \sum_{j \in \mathbb{Z}/N}\Phi(j)F(-j/N, s).$$

*Proof.* Both sides are holomorphic on the same connected set, so it is sufficient to prove the identity for $\operatorname{Re}s > 1$. There, by the last Proposition,
$$L(\hat\Phi, s) = \sum_{n \geq 1}\sum_j\Phi(j)e^{-2\pi i jn/N}n^{-s} = \sum_j\Phi(j)\sum_{n \geq 1}e^{2\pi i(-j/N)n}n^{-s},$$
and the inner sum is $F(-j/N, s)$. $\square$

This is `ZMod.LFunction_dft`. With it, the functional equation of $\zeta(s, a)$ becomes a functional equation of $L(\Phi, s)$.

**Theorem (Functional equation).** Let $s \notin \{0, -1, -2, \dots\}$, and let $\Phi(0) = 0$ or $s \neq 1$. Put $\Phi^-(j) = \Phi(-j)$. Then
$$L(\Phi, 1 - s) = N^{s - 1}(2\pi)^{-s}\Gamma(s)\left(e^{\pi i s/2}L(\hat\Phi, s) + e^{-\pi i s/2}L(\widehat{\Phi^-}, s)\right).$$

*Proof.* By definition, $L(\Phi, 1 - s) = N^{s - 1}\sum_j\Phi(j)\zeta(1 - s, j/N)$. The Theorem of Section 4 on the Hurwitz function gives
$$\zeta(1 - s, a) = (2\pi)^{-s}\Gamma(s)\left(e^{-\pi i s/2}F(a, s) + e^{\pi i s/2}F(-a, s)\right)$$
for $a = j/N$. For $j = 0$ this needs $s \neq 1$; if $s = 1$, then $\Phi(0) = 0$ and the term $j = 0$ is $0$ on both sides. Multiply by $\Phi(j)$ and add. The terms with $F(-j/N, s)$ give $L(\hat\Phi, s)$ by the Lemma. In the terms with $F(j/N, s)$, replace $j$ by $-j$: they give $\sum_j\Phi^-(j)F(-j/N, s) = L(\widehat{\Phi^-}, s)$. Note that $\Phi^-(0) = \Phi(0)$, so the Lemma applies to $\Phi^-$. $\square$

::: mathlib
`ZMod.LFunction_one_sub` · `Mathlib.NumberTheory.LSeries.ZMod`

The hypotheses are `hs : ∀ n : ℕ, s ≠ -n` and `hs' : Φ 0 = 0 ∨ s ≠ 1`. The transform of $\Phi^-$ is written `𝓕 fun x ↦ Φ (-x)`.

<?decl ZMod.LFunction_one_sub?>
:::

For even or odd $\Phi$ the two terms combine, and the completed L-function gives a cleaner form. First the relation between the plain and the completed functions.

**Proposition (Gamma factors).** If $\Phi$ is even, then $L(\Phi, s) = \Lambda(\Phi, s)/\Gamma_{\mathbb{R}}(s)$ for $s \neq 0$, and also at $s = 0$ if $\Phi(0) = 0$. If $\Phi$ is odd, then $L(\Phi, s) = \Lambda(\Phi, s)/\Gamma_{\mathbb{R}}(s + 1)$ for all $s$.

*Proof.* The odd Hurwitz function satisfies $\zeta_{\mathrm{odd}}(s, -a) = -\zeta_{\mathrm{odd}}(s, a)$, by `HurwitzZeta.hurwitzZetaOdd_neg`. For even $\Phi$, replace $j$ by $-j$ in $\sum_j\Phi(j)\zeta_{\mathrm{odd}}(s, j/N)$: the sum is equal to its negative, so it is $0$. So $L(\Phi, s) = N^{-s}\sum_j\Phi(j)\zeta_{\mathrm{even}}(s, j/N)$, and in the same way $\Lambda(\Phi, s)$ keeps only the even completed terms. Now $\zeta_{\mathrm{even}}(s, a) = \Lambda_{\mathrm{even}}(s, a)/\Gamma_{\mathbb{R}}(s)$ if $a \neq 0$ or $s \neq 0$, by `HurwitzZeta.hurwitzZetaEven_def_of_ne_or_ne`. The single exception $a = 0$, $s = 0$ has the weight $\Phi(0)$. The odd case is the same, with the relation $\zeta_{\mathrm{odd}}(s, a) = \Lambda_{\mathrm{odd}}(s, a)/\Gamma_{\mathbb{R}}(s + 1)$, which is the definition of `HurwitzZeta.hurwitzZetaOdd` and has no exception. $\square$

::: mathlib
`ZMod.LFunction_eq_completed_div_gammaFactor_even` · `Mathlib.NumberTheory.LSeries.ZMod`

The hypotheses are `Φ.Even` and `s ≠ 0 ∨ Φ 0 = 0`. The odd form `ZMod.LFunction_eq_completed_div_gammaFactor_odd` needs only `Φ.Odd`.

<?decl ZMod.LFunction_eq_completed_div_gammaFactor_even?>
:::

**Proposition (Poles of the completed function).** There is an entire function $\Lambda_0(\Phi, s)$ with
$$\Lambda(\Phi, s) = \Lambda_0(\Phi, s) - \frac{N^{-s}\Phi(0)}{s} - \frac{N^{-s}\sum_j\Phi(j)}{1 - s}.$$
So $\Lambda(\Phi, s)$ is holomorphic at $s$ if ($s \neq 0$ or $\Phi(0) = 0$) and ($s \neq 1$ or $\sum_j\Phi(j) = 0$).

*Proof.* Each $\Lambda_{\mathrm{odd}}(s, a)$ is entire, by `HurwitzZeta.differentiable_completedHurwitzZetaOdd`. By `HurwitzZeta.completedHurwitzZetaEven_eq`, $\Lambda_{\mathrm{even}}(s, a)$ is an entire function minus $1/(1 - s)$, and minus $1/s$ also if $a = 0$. Multiply by $N^{-s}\Phi(j)$ and add over $j$. The terms $1/(1 - s)$ come with the total weight $\sum_j\Phi(j)$, and the term $1/s$ comes only from $j = 0$, with the weight $\Phi(0)$. Let $\Lambda_0(\Phi, s)$ be the sum of the entire parts. $\square$

::: mathlib
`ZMod.differentiableAt_completedLFunction` · `Mathlib.NumberTheory.LSeries.ZMod`

The hypotheses are `hs₀ : s ≠ 0 ∨ Φ 0 = 0` and `hs₁ : s ≠ 1 ∨ ∑ j, Φ j = 0`. The formula of the Proposition is `ZMod.completedLFunction_eq`, with $\Lambda_0$ = `ZMod.completedLFunction₀`.

<?decl ZMod.differentiableAt_completedLFunction?>
:::

An odd $\Phi$ has $\Phi(0) = -\Phi(0)$, so $\Phi(0) = 0$, and $\sum_j\Phi(j) = 0$ because the terms of $j$ and $-j$ cancel. So $\Lambda(\Phi, s)$ is entire for odd $\Phi$.

The transform keeps the parity: $\widehat{\Phi^-} = (\hat\Phi)^-$, so $\hat\Phi$ is even if $\Phi$ is even and odd if $\Phi$ is odd. Also $\hat\Phi(0) = \sum_j\Phi(j)$ and $\sum_k\hat\Phi(k) = N\Phi(0)$. So the two conditions at $0$ and $1$ change places under the transform.

**Theorem (Completed functional equation).** Let $\Phi$ be even, with $s \neq 0$ or $\sum_j\Phi(j) = 0$, and with $s \neq 1$ or $\Phi(0) = 0$. Then
$$\Lambda(\Phi, 1 - s) = N^{s - 1}\Lambda(\hat\Phi, s).$$
Let $\Phi$ be odd. Then $\Lambda(\Phi, 1 - s) = N^{s - 1}\,i\,\Lambda(\hat\Phi, s)$ for all $s$.

*Proof.* Let $\Phi$ be even, and first let $\operatorname{Re}s > 1$. The functional equation of the even Hurwitz function is $\Lambda_{\mathrm{even}}(1 - s, a) = \Gamma_{\mathbb{R}}(s)C(a, s)$, with $C(a, s) = \sum_{n \geq 1}\cos(2\pi a n)n^{-s} = \frac12(F(a, s) + F(-a, s))$. This is `HurwitzZeta.completedHurwitzZetaEven_one_sub`, with the completed cosine function. So
$$\Lambda(\Phi, 1 - s) = N^{s - 1}\Gamma_{\mathbb{R}}(s)\cdot\frac12\sum_j\Phi(j)\left(F(j/N, s) + F(-j/N, s)\right).$$
Since $\Phi$ is even, the replacement of $j$ by $-j$ shows that the two halves are equal, and the Lemma gives $\sum_j\Phi(j)F(-j/N, s) = L(\hat\Phi, s)$. So the right side is $N^{s - 1}\Gamma_{\mathbb{R}}(s)L(\hat\Phi, s) = N^{s - 1}\Lambda(\hat\Phi, s)$, by the Proposition on gamma factors for the even function $\hat\Phi$.

Both sides are holomorphic on the set $U$ of the $s$ that satisfy the two hypotheses, by the Proposition on poles and the remarks after it. The set $U$ is $\mathbb{C}$ minus at most two points, so it is open and connected. The two sides agree on the open set $\operatorname{Re}s > 1$, so they agree on $U$ by the identity theorem.

For odd $\Phi$ the same steps use $\Lambda_{\mathrm{odd}}(1 - s, a) = \Gamma_{\mathbb{R}}(s + 1)S(a, s)$, from `HurwitzZeta.completedHurwitzZetaOdd_one_sub`, with $S(a, s) = \sum_{n \geq 1}\sin(2\pi a n)n^{-s} = \frac{1}{2i}(F(a, s) - F(-a, s))$. Now the replacement of $j$ by $-j$ changes the sign, so
$$\sum_j\Phi(j)S(j/N, s) = \frac{1}{2i}\left(-L(\hat\Phi, s) - L(\hat\Phi, s)\right) = -\frac1i L(\hat\Phi, s) = i\,L(\hat\Phi, s).$$
Both sides are entire, so the identity holds for all $s$. $\square$

::: mathlib
`ZMod.completedLFunction_one_sub_even` · `Mathlib.NumberTheory.LSeries.ZMod`

The hypotheses are `Φ.Even`, `hs₀ : s ≠ 0 ∨ ∑ j, Φ j = 0` and `hs₁ : s ≠ 1 ∨ Φ 0 = 0`. The Lean proof applies `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq` on the set $U$ of the proof.

<?decl ZMod.completedLFunction_one_sub_even?>
:::

::: mathlib
`ZMod.completedLFunction_one_sub_odd` · `Mathlib.NumberTheory.LSeries.ZMod`

For odd `Φ` the statement `completedLFunction Φ (1 - s) = N ^ (s - 1) * I * completedLFunction (𝓕 Φ) s` holds with no condition on `s`.

<?decl ZMod.completedLFunction_one_sub_odd?>
:::

#### Dirichlet characters

Now let $\chi$ be a Dirichlet character modulo $N$. Then $\chi(-1) = \pm 1$, so $\chi$ is even or odd, by `DirichletCharacter.even_or_odd`. If $\chi \neq 1$, then $N \neq 1$, because there is only one character modulo $1$. Then $0$ is not a unit of $\mathbb{Z}/N$, so $\chi(0) = 0$, and $\sum_j\chi(j) = 0$ by `MulChar.sum_eq_zero_of_ne_one` of Section 1.

**Corollary (Holomorphy for characters).** If $\chi \neq 1$, then $L(\chi, s)$ and $\Lambda(\chi, s)$ are entire functions.

*Proof.* Take $\Phi = \chi$ in the Propositions on holomorphy and on poles. The conditions $\sum_j\chi(j) = 0$ and $\chi(0) = 0$ hold by the remarks above. $\square$

::: mathlib
`DirichletCharacter.differentiable_LFunction` · `Mathlib.NumberTheory.LSeries.DirichletContinuation`

The hypothesis is `χ ≠ 1`. The pointwise form `DirichletCharacter.differentiableAt_LFunction` needs `s ≠ 1 ∨ χ ≠ 1`.

<?decl DirichletCharacter.differentiable_LFunction?>
:::

::: mathlib
`DirichletCharacter.differentiable_completedLFunction` · `Mathlib.NumberTheory.LSeries.DirichletContinuation`

The hypothesis is `χ ≠ 1`. The pointwise form `DirichletCharacter.differentiableAt_completedLFunction` needs `s ≠ 0 ∨ N ≠ 1` and `s ≠ 1 ∨ χ ≠ 1`.

<?decl DirichletCharacter.differentiable_completedLFunction?>
:::

**Corollary (Gamma factor of a character).** If $s \neq 0$ or $N \neq 1$, then $L(\chi, s) = \Lambda(\chi, s)/\Gamma_{\mathbb{R}}(s + \delta)$.

*Proof.* If $\chi$ is odd, this is the odd case of the Proposition on gamma factors. If $\chi$ is even, the even case needs $s \neq 0$ or $\chi(0) = 0$, and $\chi(0) = 0$ holds for $N \neq 1$. $\square$

::: mathlib
`DirichletCharacter.LFunction_eq_completed_div_gammaFactor` · `Mathlib.NumberTheory.LSeries.DirichletContinuation`

The statement is `LFunction χ s = completedLFunction χ s / gammaFactor χ s` under `s ≠ 0 ∨ N ≠ 1`.

<?decl DirichletCharacter.LFunction_eq_completed_div_gammaFactor?>
:::

**Theorem (Functional equation of a primitive character).** Let $\chi$ be primitive modulo $N$. Then for all $s$,
$$\Lambda(\chi, 1 - s) = N^{s - 1/2}w(\chi)\Lambda(\bar\chi, s).$$

*Proof.* For $N = 1$, $\chi = 1$, $\Lambda(\chi, s)$ is the completed Riemann zeta function, $w(\chi) = 1$, and this is the functional equation of Section 11. Let $N > 1$. Then $\chi \neq 1$, so $\sum_j\chi(j) = 0$ and $\chi(0) = 0$, and the Theorem on the completed functional equation applies for all $s$. It gives $\Lambda(\chi, 1 - s) = N^{s - 1}i^{\delta}\Lambda(\hat\chi, s)$. For primitive $\chi$, `DirichletCharacter.IsPrimitive.fourierTransform_eq_inv_mul_gaussSum` gives $\hat\chi(k) = \bar\chi(-k)g(\chi) = \chi(-1)g(\chi)\bar\chi(k)$. The completed L-function is linear in $\Phi$, so
$$\Lambda(\chi, 1 - s) = N^{s - 1}i^{\delta}\chi(-1)g(\chi)\Lambda(\bar\chi, s).$$
Now $\chi(-1) = (-1)^{\delta}$, and $i^{\delta}(-1)^{\delta} = i^{-\delta}$ for $\delta = 0, 1$. So the constant is $N^{s - 1}g(\chi)/i^{\delta} = N^{s - 1/2}w(\chi)$. $\square$

This is `DirichletCharacter.IsPrimitive.completedLFunction_one_sub`, stated in Section 4.

::: mathlib
`DirichletCharacter.rootNumber` · `Mathlib.NumberTheory.LSeries.DirichletContinuation`

The definition is `gaussSum χ stdAddChar / I ^ (if χ.Even then 0 else 1) / N ^ (1 / 2 : ℂ)`. For $N = 1$ it is $1$, by `DirichletCharacter.rootNumber_modOne`.

<?decl DirichletCharacter.rootNumber?>
:::

**Proposition (Size of the root number).** If $\chi$ is primitive, then $w(\chi)w(\bar\chi) = 1$ and $\lvert w(\chi)\rvert = 1$.

*Proof.* The character $\bar\chi$ is primitive too, and $\bar{\bar\chi} = \chi$. The Theorem at $s = -1$ for $\chi$, and at $s = 2$ for $\bar\chi$, gives
$$\Lambda(\chi, 2) = N^{-3/2}w(\chi)\Lambda(\bar\chi, -1), \qquad \Lambda(\bar\chi, -1) = N^{3/2}w(\bar\chi)\Lambda(\chi, 2).$$
So $\Lambda(\chi, 2) = w(\chi)w(\bar\chi)\Lambda(\chi, 2)$. Here $\Lambda(\chi, 2) = \Gamma_{\mathbb{R}}(2 + \delta)L(\chi, 2)$, and $\Gamma_{\mathbb{R}}(2) = 1/\pi$, $\Gamma_{\mathbb{R}}(3) = 1/(2\pi)$ are not $0$. Also $\lvert L(\chi, 2)\rvert \geq 1 - \sum_{n \geq 2}n^{-2} = 2 - \pi^2/6 > 0$. So $w(\chi)w(\bar\chi) = 1$. Next, $g(\bar\chi) = \sum_j\overline{\chi(j)}e^{2\pi i j/N}$ is the complex conjugate of $\sum_j\chi(j)e^{-2\pi i j/N} = \chi(-1)g(\chi)$, so $\lvert g(\bar\chi)\rvert = \lvert g(\chi)\rvert$. The characters $\chi$ and $\bar\chi$ have the same parity, so $\lvert w(\bar\chi)\rvert = \lvert w(\chi)\rvert$, and $\lvert w(\chi)\rvert^2 = 1$. $\square$

The Lean names are `DirichletCharacter.rootNumber_mul_rootNumber_inv` and `DirichletCharacter.norm_rootNumber`, in `Mathlib.NumberTheory.LSeries.Nonvanishing`. The consequence $\lvert g(\chi)\rvert = \sqrt N$ is `DirichletCharacter.norm_gaussSum_stdAddChar`.

### Examples

**Example (Modulus 1).** Let $N = 1$ and $\Phi = 1$. Then $\hat\Phi = 1$, $\Phi^- = \Phi$, and $L(\Phi, s) = \zeta(s)$. The Theorem on the functional equation gives $\zeta(1 - s) = (2\pi)^{-s}\Gamma(s)(e^{\pi i s/2} + e^{-\pi i s/2})\zeta(s) = 2(2\pi)^{-s}\Gamma(s)\cos(\pi s/2)\zeta(s)$, the form of Section 4. The completed form gives $\Lambda(1 - s) = \Lambda(s)$, the Theorem of Section 11.

**Example (The character modulo 4).** Let $\chi_4$ be the odd character modulo $4$, with $\chi_4(1) = 1$ and $\chi_4(3) = -1$. It is primitive and real, so $\bar\chi_4 = \chi_4$. Its Gauss sum is $g(\chi_4) = i - i^3 = 2i$, so $w(\chi_4) = 2i/(i\cdot 2) = 1$ and
$$\Lambda(\chi_4, 1 - s) = 4^{s - 1/2}\Lambda(\chi_4, s), \qquad \Lambda(\chi_4, s) = \Gamma_{\mathbb{R}}(s + 1)L(\chi_4, s).$$
Check this at $s = 3$. Section 12 gives $L(\chi_4, 3) = \pi^3/32$, and $\Gamma_{\mathbb{R}}(4) = \pi^{-2}$, so the right side is $32\cdot\pi/32 = \pi$. On the left, $L(\chi_4, s) = 4^{-s}(\zeta(s, \frac14) - \zeta(s, \frac34))$, and the values $\zeta(-2, x) = -B_3(x)/3$ of Section 12, with $B_3(\frac14) = \frac{3}{64} = -B_3(\frac34)$, give $L(\chi_4, -2) = 16\cdot(-\frac13)\cdot\frac{3}{32} = -\frac12$. With $\Gamma_{\mathbb{R}}(-1) = \pi^{1/2}\Gamma(-\frac12) = -2\pi$, the left side is $(-2\pi)(-\frac12) = \pi$.

**Counterexample (The series is not the function).** At $s = -2$ the series $\sum_n\chi_4(n)n^{2}$ does not converge, so `LSeries (fun n ↦ χ₄ n) (-2)` is the junk value $0$ of `tsum`. The continuation `DirichletCharacter.LFunction χ₄ (-2)` is $-\frac12$. The Proposition on the L-series holds only for $\operatorname{Re}s > 1$.

**Counterexample (The condition at $s = 0$).** For $N = 1$ the relation $L = \Lambda/\Gamma_{\mathbb{R}}$ fails at $s = 0$. In Lean, `Gammaℝ 0` is $\pi^0\Gamma(0) = 0$, because `Complex.Gamma_zero` sets $\Gamma(0) = 0$, so the quotient is $0$, while $\zeta(0) = -\frac12$. This is the reason for the hypothesis `s ≠ 0 ∨ N ≠ 1`. For $N \neq 1$ and even $\chi$ the quotient is $0$, and $L(\chi, 0) = -\chi(0)/2 = 0$ by `ZMod.LFunction_apply_zero_of_even`, so the relation holds.

### The library around it

- `ZMod.LFunction_eq_LSeries`: the L-function is the L-series for $\operatorname{Re}s > 1$.
- `ZMod.differentiableAt_LFunction`: holomorphy away from $1$, or everywhere if $\sum_j\Phi(j) = 0$; `ZMod.differentiable_LFunction_of_sum_zero` is the global form.
- `ZMod.LFunction_dft`: the L-function of $\hat\Phi$ as a sum of exponential zeta functions.
- `ZMod.LFunction_one_sub`: the functional equation of $L(\Phi, s)$.
- `ZMod.LFunction_eq_completed_div_gammaFactor_odd`: $L = \Lambda/\Gamma_{\mathbb{R}}(s + 1)$ for odd $\Phi$.
- `ZMod.completedLFunction_one_sub_even`, `ZMod.completedLFunction_one_sub_odd`: the completed functional equations.
- `ZMod.LFunction_neg_two_mul_nat_add_one`, `ZMod.LFunction_neg_two_mul_nat_sub_one`: the trivial zeros of even and odd $\Phi$.
- `DirichletCharacter.LFunction_modOne_eq`, `DirichletCharacter.completedLFunction_modOne_eq`: modulus $1$ gives the Riemann zeta function.

### Exercises

1. (A) Let $\Phi = 1$ on $\mathbb{Z}/N$. Show that $\hat\Phi = N\delta_0$ and $L(\delta_0, s) = N^{-s}\zeta(s)$, and check that the Theorem on the functional equation for $\Phi$ is the one for $\zeta$.
2. (A) Show that $\hat{\hat\Phi}(j) = N\Phi(-j)$. Deduce $\sum_k\hat\Phi(k) = N\Phi(0)$.
3. (A) Let $\Phi$ be odd. Use the Proposition on gamma factors to show $L(\Phi, -2n - 1) = 0$ for $n \geq 0$.
4. (B) Let $\chi_5$ be the quadratic character modulo $5$. Show that it is even and primitive, that $g(\chi_5) = \sqrt5$, and that $w(\chi_5) = 1$. Write out its functional equation.
5. (B) Show that $\widehat{\Phi^-} = (\hat\Phi)^-$. Deduce that for even $\Phi$ the Theorem on the functional equation reads $L(\Phi, 1 - s) = 2N^{s - 1}(2\pi)^{-s}\Gamma(s)\cos(\pi s/2)L(\hat\Phi, s)$.
6. (C) Let $\chi$ be a real primitive character. Show that $w(\chi) = \pm 1$, and that $w(\chi) = -1$ would force $L(\chi, \frac12) = 0$.

### Notes and history

The functional equation of Dirichlet L-functions goes back to Riemann's method for $\zeta$ and to Hurwitz's work on $\zeta(s, a)$. The route through functions on $\mathbb{Z}/N$, the discrete Fourier transform and the even and odd Hurwitz functions is the one of the Mathlib modules. It treats all characters, primitive or not, and all $s$, with explicit conditions at $s = 0$ and $s = 1$ in place of a division into cases. For a real primitive character, Gauss's determination of the sign of the quadratic Gauss sum gives $g(\chi) = \sqrt N$ for even $\chi$ and $g(\chi) = i\sqrt N$ for odd $\chi$, so $w(\chi) = 1$. The Proposition on the size of the root number uses the nonvanishing of $L(\chi, 2)$, and the module `Mathlib.NumberTheory.LSeries.Nonvanishing` proves it with the same argument.

### Reference

<?reference?>
