---
title: The Riemann zeta function and its functional equation
kind: theory
modules:
  - Mathlib.NumberTheory.LSeries.RiemannZeta
explains:
  E3: [riemannZeta, completedRiemannZeta_one_sub]
  E2: [completedRiemannZeta, completedRiemannZeta₀, completedRiemannZeta₀_one_sub, differentiable_completedZeta₀, differentiableAt_completedZeta, differentiableAt_riemannZeta, zeta_eq_tsum_one_div_nat_add_one_cpow]
  E1: auto
lower:
  completedRiemannZeta: "the auxiliary function Lambda(s) of the proof of completedRiemannZeta_one_sub, the product of riemannZeta and the gamma factor Complex.Gammaℝ"
  completedRiemannZeta₀: "the entire part of completedRiemannZeta after the removal of its two poles, a tool for differentiableAt_riemannZeta"
  completedRiemannZeta₀_one_sub: "the functional equation for the entire part, the step from which completedRiemannZeta_one_sub follows"
  differentiable_completedZeta₀: "a step of the analytic continuation of riemannZeta: the Mellin integral of the theta function over [1, infinity) is entire"
  differentiableAt_completedZeta: "the holomorphy of completedRiemannZeta away from its poles, a direct consequence of differentiable_completedZeta₀"
  differentiableAt_riemannZeta: "the statement that the definition riemannZeta gives a holomorphic function on the complement of 1, part of the first properties of the definition"
  zeta_eq_tsum_one_div_nat_add_one_cpow: "the agreement of riemannZeta with the Dirichlet series for Re s > 1, a form of zeta_eq_tsum_one_div_nat_cpow with the sum shifted by 1"
families: []
requires: [V12.C02, V15, V18, V19]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The Riemann zeta function and its functional equation

### Overview

The series $\sum_{n \ge 1}n^{-s}$ converges only for $\operatorname{Re}s > 1$. Section 4 describes how Mathlib extends it and all the Hurwitz zeta functions to the whole plane. This section gives the definition of the Riemann zeta function $\zeta$ on all of $\mathbb{C}$ and the full proof of its functional equation, by the method of Riemann.

The idea is to write $\zeta(s)$, multiplied by a gamma factor, as a Mellin transform of the theta function $\theta(t) = \sum_{n \in \mathbb{Z}}e^{-\pi n^2t}$. The theta function satisfies $\theta(1/t) = \sqrt t\,\theta(t)$. After a split of the integral at $t = 1$, this identity moves the part on $(0, 1)$ to $(1, \infty)$. The result is a formula for the completed zeta function $\Lambda(s) = \pi^{-s/2}\Gamma(s/2)\zeta(s)$ as an entire function minus two simple fractions. The formula makes sense for each $s \ne 0, 1$, and it does not change under $s \mapsto 1 - s$. So it gives both the continuation and the functional equation $\Lambda(1 - s) = \Lambda(s)$.

Mathlib follows the same route, in a general form: the abstract functional equations `WeakFEPair` of Section 4, applied to the even Hurwitz zeta function at the parameter $0$. The definitions in Mathlib are `completedRiemannZeta₀` for the entire part, `completedRiemannZeta` for $\Lambda$ and `riemannZeta` for $\zeta$.

### Definitions

**Definition (Gamma factor and theta function).** For $s \in \mathbb{C}$ put $\Gamma_{\mathbb{R}}(s) = \pi^{-s/2}\Gamma(s/2)$. For real $t > 0$ put $\theta(t) = \sum_{n \in \mathbb{Z}}e^{-\pi n^2t}$ and $\psi(t) = \sum_{n \ge 1}e^{-\pi n^2t} = (\theta(t) - 1)/2$.

The function $\Gamma_{\mathbb{R}}$ is `Complex.Gammaℝ`. It is meromorphic, it has no zeros, and its poles are the simple poles at $s = 0, -2, -4, \dots$, those of $\Gamma(s/2)$. So $1/\Gamma_{\mathbb{R}}$ is entire, with simple zeros at $0, -2, -4, \dots$. For $t \ge 1$, $\psi(t) \le \sum_{n \ge 1}e^{-\pi nt} = e^{-\pi t}/(1 - e^{-\pi t}) \le 2e^{-\pi t}$, since $n^2 \ge n$ and $e^{-\pi} < 1/2$. So $\psi$ decays exponentially at $\infty$.

**Definition (Completed zeta function).** For $s \in \mathbb{C}$ put
$$\Lambda_0(s) = \int_1^\infty \psi(t)\left(t^{s/2} + t^{(1 - s)/2}\right)\frac{dt}{t}, \qquad \Lambda(s) = \Lambda_0(s) - \frac1s - \frac1{1 - s} \quad (s \ne 0, 1).$$

The integral converges for each $s$, by the exponential decay of $\psi$. The function $\Lambda_0$ is the entire part, and $\Lambda$ has simple poles at $s = 1$ with residue $1$ and at $s = 0$ with residue $-1$. The Theorem below shows that $\Lambda(s) = \Gamma_{\mathbb{R}}(s)\sum_n n^{-s}$ for $\operatorname{Re}s > 1$, which explains the name.

::: mathlib
`completedRiemannZeta` · `Mathlib.NumberTheory.LSeries.RiemannZeta`

`completedRiemannZeta` and `completedRiemannZeta₀` are `HurwitzZeta.completedHurwitzZetaEven 0` and its entire part. The relation of the definition is `completedRiemannZeta_eq`, which holds for all `s` because Lean has `1 / 0 = 0`. So $\Lambda(0)$ and $\Lambda(1)$ are junk values.

<?decl completedRiemannZeta?>
:::

**Definition (Riemann zeta function).** For $s \ne 0$, $\zeta(s) = \Lambda(s)/\Gamma_{\mathbb{R}}(s)$, and $\zeta(0) = -1/2$.

The definition removes the gamma factor from $\Lambda$. The value at $0$ is the limit of $\Lambda(s)/\Gamma_{\mathbb{R}}(s)$ as $s \to 0$: near $0$, $\Gamma_{\mathbb{R}}(s) = \pi^{-s/2}\Gamma(s/2 + 1)\cdot 2/s$, and $s\Lambda(s) \to -1$, so the quotient tends to $-1/2$. The first properties follow from the Theorem below.

1. For $\operatorname{Re}s > 1$, $\zeta(s) = \sum_{n \ge 1}n^{-s}$.
2. $\zeta$ is holomorphic on $\mathbb{C} \setminus \{1\}$, with a simple pole of residue $1$ at $s = 1$.
3. $\zeta(-2n) = 0$ for each integer $n \ge 1$. These are the trivial zeros. At $s = -2n$ the function $\Lambda$ is finite and $1/\Gamma_{\mathbb{R}}$ has a zero.

For property 2 at $s \ne 0, 1$, $\Lambda$ and $1/\Gamma_{\mathbb{R}}$ are holomorphic. At $s = 0$ write $\zeta(s) = \left(s\Lambda_0(s) - 1 - s/(1 - s)\right)/\left(2\pi^{-s/2}\Gamma(s/2 + 1)\right)$, a quotient of holomorphic functions near $0$ with a nonzero denominator. At $s = 1$, $\Gamma_{\mathbb{R}}(1) = 1$ and $(s - 1)\Lambda(s) \to 1$.

::: mathlib
`riemannZeta` · `Mathlib.NumberTheory.LSeries.RiemannZeta`

`riemannZeta : ℂ → ℂ` is `HurwitzZeta.hurwitzZetaEven 0`. The quotient form is `riemannZeta_def_of_ne_zero`, the value at $0$ is `riemannZeta_zero`, and the form near $0$ is `riemannZeta_eq_mul_completedRiemannZeta₀`. At $s = 1$ the function has a junk value, not a pole: `riemannZeta 1` is a complex number. The residue is `riemannZeta_residue_one`, and the trivial zeros are `riemannZeta_neg_two_mul_nat_add_one`.

<?decl riemannZeta?>
:::

### Theorems and proofs

The proofs use one result from Fourier analysis, which is outside the subject of this volume: the Poisson summation formula $\sum_{n \in \mathbb{Z}}f(n) = \sum_{n \in \mathbb{Z}}\hat f(n)$ for a rapidly decreasing smooth function $f$, with $\hat f(\xi) = \int_{\mathbb{R}}f(x)e^{-2\pi ix\xi}\,dx$. It also uses the standard fact that the Fourier transform of $e^{-\pi x^2}$ is $e^{-\pi\xi^2}$.

**Lemma (Theta transformation).** For real $t > 0$, $\theta(1/t) = \sqrt t\,\theta(t)$.

*Proof.* Let $f(x) = e^{-\pi tx^2}$. The substitution $x = y/\sqrt t$ in the Fourier integral gives $\hat f(\xi) = t^{-1/2}e^{-\pi\xi^2/t}$. Poisson summation gives $\theta(t) = \sum_n f(n) = t^{-1/2}\sum_n e^{-\pi n^2/t} = t^{-1/2}\theta(1/t)$. $\square$

In Mathlib this is `Real.tsum_exp_neg_mul_int_sq`.

**Proposition.** The function $\Lambda_0$ is entire.

*Proof.* Let $K \subset \mathbb{C}$ be compact, and $c$ the maximum of $\lvert\operatorname{Re}s\rvert/2 + 1/2$ on $K$. For $s \in K$ and $t \ge 1$ the integrand is bounded by $2e^{-\pi t} \cdot 2t^{c - 1}$, which is integrable on $[1, \infty)$. The integrand is holomorphic in $s$ for each $t$. An integral of holomorphic functions with an integrable bound that is uniform on compact sets is holomorphic, by the theorem of Morera and the theorem of Fubini. $\square$

::: mathlib
`differentiable_completedZeta₀` · `Mathlib.NumberTheory.LSeries.RiemannZeta`

`Differentiable ℂ completedRiemannZeta₀`. It comes from `WeakFEPair.differentiable_Λ₀` of Section 4.

<?decl differentiable_completedZeta₀?>
:::

**Proposition.** For each $s \in \mathbb{C}$, $\Lambda_0(1 - s) = \Lambda_0(s)$.

*Proof.* Under $s \mapsto 1 - s$ the two powers $t^{s/2}$ and $t^{(1 - s)/2}$ change places, so the integrand does not change. $\square$

**Corollary.** $\Lambda$ is holomorphic on $\mathbb{C} \setminus \{0, 1\}$.

*Proof.* $\Lambda_0$ is entire, and $1/s$ and $1/(1 - s)$ are holomorphic away from $0$ and $1$. $\square$

The next Theorem is the main computation. It shows that the function $\Lambda$ of the Definition is the completed Dirichlet series.

**Theorem (Mellin transform of theta).** For $\operatorname{Re}s > 1$,
$$\Lambda(s) = \Gamma_{\mathbb{R}}(s)\sum_{n \ge 1}n^{-s}.$$
So $\zeta(s) = \sum_{n \ge 1}n^{-s} = \sum_{n \ge 0}(n + 1)^{-s}$ for $\operatorname{Re}s > 1$.

*Proof.* Let $\sigma = \operatorname{Re}s > 1$. Step 1: the substitution $u = \pi n^2t$ gives
$$\int_0^\infty e^{-\pi n^2t}t^{s/2}\frac{dt}{t} = (\pi n^2)^{-s/2}\Gamma(s/2) = \Gamma_{\mathbb{R}}(s)n^{-s}.$$
The same integrals with $\sigma$ in place of $s$ are positive and have the finite sum $\Gamma_{\mathbb{R}}(\sigma)\sum_n n^{-\sigma}$. So the theorem of Fubini lets the sum over $n \ge 1$ and the integral change places:
$$\int_0^\infty\psi(t)t^{s/2}\frac{dt}{t} = \Gamma_{\mathbb{R}}(s)\sum_{n \ge 1}n^{-s}.$$
Step 2: split the integral at $t = 1$. On $(0, 1)$ substitute $t = 1/u$. This part becomes $\int_1^\infty\psi(1/u)u^{-s/2}\,du/u$. The Lemma gives $\psi(1/u) = (\sqrt u\,\theta(u) - 1)/2 = \sqrt u\,\psi(u) + (\sqrt u - 1)/2$. So the part on $(0, 1)$ is
$$\int_1^\infty\psi(u)u^{(1 - s)/2}\frac{du}{u} + \frac12\int_1^\infty\left(u^{(1 - s)/2} - u^{-s/2}\right)\frac{du}{u}.$$
Step 3: for $\sigma > 1$ the last integral is $\frac{2}{s - 1} - \frac{2}{s}$, so the second term is $\frac{1}{s - 1} - \frac1s = -\frac{1}{1 - s} - \frac1s$. Add the part on $(1, \infty)$. The total is $\Lambda_0(s) - 1/s - 1/(1 - s) = \Lambda(s)$. Divide by $\Gamma_{\mathbb{R}}(s) \ne 0$ for the form with $\zeta$, and shift the index for the last form. $\square$

::: mathlib
`zeta_eq_tsum_one_div_nat_add_one_cpow` · `Mathlib.NumberTheory.LSeries.RiemannZeta`

For `1 < re s`, `riemannZeta s = ∑' n : ℕ, 1 / (n + 1) ^ s`. The form `zeta_eq_tsum_one_div_nat_cpow` sums over all `n : ℕ`, with the term `1 / 0 ^ s = 0` at `n = 0`. The completed form is `completedZeta_eq_tsum_of_one_lt_re`.

<?decl zeta_eq_tsum_one_div_nat_add_one_cpow?>
:::

**Theorem (Functional equation of Riemann).** For each $s \in \mathbb{C} \setminus \{0, 1\}$, $\Lambda(1 - s) = \Lambda(s)$, that is,
$$\pi^{-(1 - s)/2}\Gamma\left(\frac{1 - s}{2}\right)\zeta(1 - s) = \pi^{-s/2}\Gamma\left(\frac s2\right)\zeta(s)$$
wherever both gamma factors are finite.

*Proof.* By the Definition and the second Proposition,
$$\Lambda(1 - s) = \Lambda_0(1 - s) - \frac{1}{1 - s} - \frac{1}{s} = \Lambda_0(s) - \frac1s - \frac{1}{1 - s} = \Lambda(s).$$
The Theorem on the Mellin transform shows that this $\Lambda$ is $\Gamma_{\mathbb{R}}(s)\zeta(s)$ for $\operatorname{Re}s > 1$, and the Definition of $\zeta$ gives $\Lambda = \Gamma_{\mathbb{R}}\zeta$ for all $s \ne 0$. This gives the second form. $\square$

The proof is short because the work is in the formula for $\Lambda$. The symmetry of that formula comes from the theta transformation: without it, the part of the Mellin integral on $(0, 1)$ would not converge for $\operatorname{Re}s \le 1$.

::: mathlib
`completedRiemannZeta_one_sub` · `Mathlib.NumberTheory.LSeries.RiemannZeta`

`completedRiemannZeta (1 - s) = completedRiemannZeta s` for all `s : ℂ`, without hypotheses: at $s = 0$ and $s = 1$ both sides are the same junk value. The form for the entire part is `completedRiemannZeta₀_one_sub`. Section 4 derives from it the asymmetric form `riemannZeta_one_sub`, with $\Gamma(s)\cos(\pi s/2)$.

<?decl completedRiemannZeta_one_sub?>
:::

**Corollary.** $\zeta$ is holomorphic on $\mathbb{C} \setminus \{1\}$.

*Proof.* This is property 2 of the Definition of $\zeta$: for $s \ne 0, 1$ use $\zeta = \Lambda \cdot (1/\Gamma_{\mathbb{R}})$ and the Corollary on $\Lambda$; at $s = 0$ use the quotient form there. $\square$

### Examples

**Example (Values from the definition).** At $s = 0$ the definition gives $\zeta(0) = -1/2$. At $s = 2$ the Theorem on the Mellin transform gives $\zeta(2) = \sum n^{-2} = \pi^2/6$, by Section 2. At $s = -2$, $\Gamma(s/2) = \Gamma(-1)$ is a pole, and $\Lambda(-2) = \Lambda_0(-2) + \frac12 - \frac13$ is finite, so $\zeta(-2) = \Lambda(-2)/\Gamma_{\mathbb{R}}(-2) = 0$. These values do not come from the series $\sum n^{-s}$, which diverges at $s = 0$ and $s = -2$.

**Example (The value $\zeta(-1)$).** Section 4 states the asymmetric form $\zeta(1 - s) = 2(2\pi)^{-s}\Gamma(s)\cos(\pi s/2)\zeta(s)$. At $s = 2$ it gives
$$\zeta(-1) = 2(2\pi)^{-2}\,\Gamma(2)\cos(\pi)\,\zeta(2) = \frac{2}{4\pi^2}\cdot 1\cdot(-1)\cdot\frac{\pi^2}{6} = -\frac{1}{12}.$$
This agrees with the formula $\zeta(-k) = (-1)^kB_{k + 1}/(k + 1)$ of Section 4 for $k = 1$: $B_2 = 1/6$, so $\zeta(-1) = -1/12$.

**Example (The pole and the residue).** As $s \to 1$, $(s - 1)\Lambda(s) = (s - 1)\Lambda_0(s) - (s - 1)/s + 1 \to 1$. Since $\Gamma_{\mathbb{R}}(1) = \pi^{-1/2}\Gamma(1/2) = 1$, also $(s - 1)\zeta(s) \to 1$. This agrees with Section 10, where the mean value $1$ of the constant function $1$ gives the same limit from the real axis. At $s = 0$ the residue of $\Lambda$ is $-1$, and this pole cancels with the pole of $\Gamma_{\mathbb{R}}$, so $\zeta$ has no pole at $0$.

**Example (The theta transformation at $t = 1$).** At $t = 1$ the Lemma is trivial. Differentiate $\theta(1/t) = \sqrt t\,\theta(t)$ at $t = 1$: $-\theta'(1) = \frac12\theta(1) + \theta'(1)$. So $\theta'(1)/\theta(1) = -1/4$, that is, $\sum_n \pi n^2e^{-\pi n^2} = \frac14\sum_n e^{-\pi n^2}$. A check with the first terms: the left side is about $2\pi e^{-\pi} \approx 0.2715$ and the right side is about $\frac14(1 + 2e^{-\pi}) \approx 0.2716$.

**Counterexample (A symmetric formula needs the theta transformation).** The Mellin integral $\int_0^\infty\psi(t)t^{s/2}\,dt/t$ diverges for each $s$ with $\operatorname{Re}s \le 1$: near $t = 0$, $\psi(t)$ is about $\frac{1}{2\sqrt t}$, by the Lemma, so the integrand is about $\frac12 t^{(s - 1)/2 - 1}$. The continuation needs the identity of the Lemma; a bound on $\psi$ alone is not enough.

### The library around it

The module `Mathlib.NumberTheory.LSeries.RiemannZeta` takes the definitions from the even Hurwitz zeta function: `riemannZeta` is `HurwitzZeta.hurwitzZetaEven 0`, and `completedRiemannZeta` is `HurwitzZeta.completedHurwitzZetaEven 0`. These come from the pair `HurwitzZeta.hurwitzEvenFEPair 0`, a `WeakFEPair` with weight $1/2$, whose functions are theta functions. The results of this section are:

- `completedRiemannZeta₀`: the entire function $\Lambda_0$, with $\Lambda(s) = \Lambda_0(s) - 1/s - 1/(1 - s)$ by `completedRiemannZeta_eq`.
- `completedRiemannZeta₀_one_sub`: $\Lambda_0(1 - s) = \Lambda_0(s)$ for all $s$.
- `differentiableAt_completedZeta`: $\Lambda$ is differentiable at each $s \ne 0, 1$.
- `differentiableAt_riemannZeta`: $\zeta$ is differentiable at each $s \ne 1$.

Further results of the module: `riemannZeta_one_sub` is the asymmetric functional equation, `riemannZeta_residue_one` the residue, `riemannZeta_neg_two_mul_nat_add_one` the trivial zeros, and `RiemannHypothesis` the statement of the Riemann hypothesis. The values at the positive even integers and at the negative integers are in `Mathlib.NumberTheory.LSeries.HurwitzZetaValues`, and Section 12 of this chapter proves them. The theta transformation in the complex upper half plane is `jacobiTheta_S_smul`.

### Exercises

1. (A) Show that $\Gamma_{\mathbb{R}}(1) = 1$ and $\Gamma_{\mathbb{R}}(2) = 1/\pi$, and compute $\Lambda(2)$.
2. (A) Use the Definition of $\zeta$ to prove that $\zeta(-4) = 0$, and say which part of the definition gives the zero.
3. (A) Check the value $\zeta(-3) = 1/120$ with the asymmetric functional equation at $s = 4$ and $\zeta(4) = \pi^4/90$.
4. (B) Prove that $\psi(t) \le 2e^{-\pi t}$ for $t \ge 1$, and that $\psi(t) \sim \frac{1}{2\sqrt t}$ as $t \to 0^+$.
5. (B) Prove that $\Lambda(s)$ is real for real $s \ne 0, 1$, and that $\Lambda(\frac12 + it)$ is real for real $t$. Use the functional equation and the formula for $\Lambda_0$.
6. (B) Show that $\zeta$ has no zeros in the half plane $\operatorname{Re}s < 0$ other than the trivial zeros. Use the functional equation and the Euler product of Section 2 for $\operatorname{Re}s > 1$.
7. (C) Let $\chi$ be an even primitive character modulo $N$. Write $\theta_\chi(t) = \sum_{n \in \mathbb{Z}}\chi(n)e^{-\pi n^2t/N}$, and use Poisson summation to express $\theta_\chi(1/t)$ through $\theta_{\bar\chi}(t)$ and the Gauss sum of $\chi$. Deduce a functional equation for $L(\chi, s)$ in the form of the Theorem.

### Notes and history

The proof by the theta function is the second of the two proofs in Riemann's memoir on the number of primes below a given bound, and it is the proof in most textbooks: Edwards, *Riemann's Zeta Function*, Chapter 1, Titchmarsh, *The Theory of the Riemann Zeta-Function*, Chapter 2, and Neukirch, *Algebraic Number Theory*, Chapter VII. The method extends to the Dedekind zeta functions of number fields and to the L-functions of Hecke characters, with theta functions of lattices. The formalization in Mathlib follows this route with an abstract version of the Mellin argument, so that the same proof gives the Hurwitz zeta functions and the Dirichlet L-functions.

### Reference

<?reference?>
