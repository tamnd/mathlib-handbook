---
title: Analytic generating functions and sub-Gaussian kernels
kind: theory
modules:
  - Mathlib.Probability.Moments.ComplexMGF
  - Mathlib.Probability.Moments.MGFAnalytic
  - Mathlib.Probability.Moments.SubGaussian
explains:
  E3: []
  E2: [ProbabilityTheory.hasDerivAt_complexMGF, ProbabilityTheory.differentiableOn_complexMGF, ProbabilityTheory.analyticOn_complexMGF, ProbabilityTheory.complexMGF_ofReal, ProbabilityTheory.analyticOn_cgf, ProbabilityTheory.eqOn_complexMGF_of_mgf, ProbabilityTheory.Kernel.HasSubgaussianMGF, ProbabilityTheory.HasSubgaussianMGF_iff_kernel, ProbabilityTheory.HasCondSubgaussianMGF]
  E1: auto
lower:
  ProbabilityTheory.hasDerivAt_complexMGF: "the derivative of complexMGF on its strip, the first step to analyticOn_complexMGF"
  ProbabilityTheory.differentiableOn_complexMGF: "the complex differentiability of complexMGF on the strip, a direct consequence of hasDerivAt_complexMGF"
  ProbabilityTheory.analyticOn_complexMGF: "the complex form of analyticOn_mgf, used only as the analytic step of eqOn_complexMGF_of_mgf"
  ProbabilityTheory.complexMGF_ofReal: "the statement that complexMGF agrees with mgf on the real axis, junk values included"
  ProbabilityTheory.analyticOn_cgf: "the analyticity of cgf, the composition of analyticOn_mgf with the logarithm"
  ProbabilityTheory.eqOn_complexMGF_of_mgf: "the identity theorem step that reduces the real form of uniqueness to ext_of_complexMGF_eq"
  ProbabilityTheory.Kernel.HasSubgaussianMGF: "the kernel form of HasSubgaussianMGF, which Mathlib uses to prove the measure and the conditional forms once"
  ProbabilityTheory.HasSubgaussianMGF_iff_kernel: "the bridge that reads HasSubgaussianMGF as Kernel.HasSubgaussianMGF for a constant kernel"
  ProbabilityTheory.HasCondSubgaussianMGF: "the conditional form of HasSubgaussianMGF, a special case of Kernel.HasSubgaussianMGF for the kernel condExpKernel"
families: []
requires: [V03, V13, V15, V18, V20.C01, V20.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Analytic generating functions and sub-Gaussian kernels

### Overview

Section 3 defined the complex generating function $z \mapsto E[e^{zX}]$ and proved that it determines the law of $X$. That proof used only the imaginary axis. This section gives the second half of the theory: on the vertical strip over the interior of $D_X$, the complex generating function is analytic, so its values on a real interval fix it on the whole strip. The result is the classical form of uniqueness: two real generating functions that are finite and equal near $0$ give the same law.

The second subject is the form of the sub-Gaussian property that Mathlib uses as its base. Mathlib states the bound $E[e^{tX}] \le e^{ct^2/2}$ for a family of laws that depends on a parameter, a kernel. The case of one measure is the case of a constant kernel. The conditional case, with the conditional law given a σ-algebra, gives the Azuma-Hoeffding inequality for sums of dependent variables. The text states the conditional case with only the facts about conditional expectations that Chapter 6 proves later, and it marks the place where it uses them.

### Definitions

Recall from Section 3 that $D_X = \{t \in \mathbb{R} : E[e^{tX}] < \infty\}$ is an interval that contains $0$. Let $S_X = \{z \in \mathbb{C} : \operatorname{Re} z \in \operatorname{int} D_X\}$, the open strip over the interior of $D_X$. It is convex, so it is connected. It is empty when $\operatorname{int} D_X$ is empty.

A *Markov kernel* $\kappa$ from $\Omega'$ to $\Omega$ is a family $(\kappa(\omega'))_{\omega' \in \Omega'}$ of probability measures on $\Omega$, such that $\omega' \mapsto \kappa(\omega')(A)$ is measurable for each measurable $A$. Chapter 8 studies kernels. For a measure $\nu$ on $\Omega'$, the *mixture* $\kappa \circ \nu$ is the measure $A \mapsto \int \kappa(\omega')(A)\, d\nu(\omega')$ on $\Omega$.

**Definition (Sub-Gaussian kernel).** Let $\kappa$ be a kernel from $\Omega'$ to $\Omega$, $\nu$ a measure on $\Omega'$, $X$ a real function on $\Omega$ and $c \ge 0$. Then $X$ is *sub-Gaussian with parameter $c$ for $\kappa$ and $\nu$* if:

1. $e^{tX}$ is integrable for $\kappa \circ \nu$, for each real $t$;
2. for $\nu$-almost every $\omega'$, $\int e^{tX}\, d\kappa(\omega') \le e^{ct^2/2}$ for all real $t$.

::: mathlib
`ProbabilityTheory.Kernel.HasSubgaussianMGF` · `Mathlib.Probability.Moments.SubGaussian`

`Kernel.HasSubgaussianMGF X c κ ν` is a structure with the two fields `integrable_exp_mul` and `mgf_le`. Condition 2 is `∀ᵐ ω' ∂ν, ∀ t, mgf X (κ ω') t ≤ exp (c * t ^ 2 / 2)`. The tail bound for each `κ ω'` is `Kernel.HasSubgaussianMGF.measure_ge_le`, and the bound on the cumulant is `Kernel.HasSubgaussianMGF.cgf_le`.

<?decl ProbabilityTheory.Kernel.HasSubgaussianMGF?>
:::

Let $\Omega$ be a standard Borel space, $\mu$ a finite measure on $\Omega$ and $\mathcal{G}$ a sub-σ-algebra. The *conditional law given $\mathcal{G}$* is a kernel $\kappa_{\mathcal{G}}$ from $(\Omega, \mathcal{G})$ to $\Omega$ with $\int f\, d\kappa_{\mathcal{G}}(\omega) = E[f \mid \mathcal{G}](\omega)$ for almost every $\omega$, for each integrable $f$. Chapter 8 constructs it with the disintegration theorem.

**Definition (Conditionally sub-Gaussian variable).** In this frame, $X$ is *conditionally sub-Gaussian given $\mathcal{G}$ with parameter $c$* if $X$ is sub-Gaussian with parameter $c$ for the kernel $\kappa_{\mathcal{G}}$ and the restriction of $\mu$ to $\mathcal{G}$. In terms of conditional expectations, this gives $E[e^{tX} \mid \mathcal{G}] \le e^{ct^2/2}$ almost surely, for each $t$.

::: mathlib
`ProbabilityTheory.HasCondSubgaussianMGF` · `Mathlib.Probability.Moments.SubGaussian`

`HasCondSubgaussianMGF m hm X c μ` is `Kernel.HasSubgaussianMGF X c (condExpKernel μ m) (μ.trim hm)`, for `hm : m ≤ mΩ`, `[StandardBorelSpace Ω]` and `[IsFiniteMeasure μ]`. The bound with the conditional expectation is `HasCondSubgaussianMGF.ae_condExp_le`, and the bound for each conditional law is `HasCondSubgaussianMGF.mgf_le`.

<?decl ProbabilityTheory.HasCondSubgaussianMGF?>
:::

### Theorems and proofs

**Proposition (The derivative on the strip).** Let $z \in S_X$. Write $M_X(z) = E[e^{zX}]$ also for complex $z$. Then $M_X$ has the complex derivative $M_X'(z) = E[Xe^{zX}]$ at $z$. So $M_X$ is holomorphic, and hence analytic, on $S_X$.

*Proof.* Put $x = \operatorname{Re} z$ and take $\delta > 0$ with $x \pm 2\delta \in D_X$. For $|w - z| < \delta$, the derivative $Xe^{wX}$ of $w \mapsto e^{wX}$ has modulus at most $|X|e^{(x + \delta)X} + |X|e^{(x - \delta)X}$, and $|X| \le \delta^{-1}(e^{\delta X} + e^{-\delta X})$ makes this bound integrable. The theorem on differentiation under the integral sign of Volume 18 gives $M_X'(z) = E[Xe^{zX}]$. A holomorphic function on an open set of $\mathbb{C}$ is analytic, by the Cauchy integral formula. $\square$

These are `hasDerivAt_complexMGF`, `differentiableOn_complexMGF` and `analyticOn_complexMGF`. The higher derivatives are `iteratedDeriv_complexMGF`: $M_X^{(n)}(z) = E[X^n e^{zX}]$.

**Proposition (The real axis).** For real $t$, the complex generating function at $t$ is the real number $M_X(t)$. If $\operatorname{int} D_X$ is not empty, then the cumulant generating function $K_X = \log M_X$ is analytic on $\operatorname{int} D_X$.

*Proof.* For real $t$ the variable $e^{tX}$ is real, and the integral of a real variable seen as a complex variable is the real integral. If $e^{tX}$ is not integrable, both values are the junk value $0$. For the second claim, $M_X$ is analytic on $\operatorname{int} D_X$ by the corollary of Section 3, and $M_X > 0$ there. The logarithm is analytic on $(0, \infty)$, and a composition of analytic functions is analytic. $\square$

These are `complexMGF_ofReal` and `analyticOn_cgf`. The form with the real part is `re_complexMGF_ofReal`, and the bound $|E[e^{zX}]| \le M_X(\operatorname{Re} z)$ is `norm_complexMGF_le_mgf`.

**Proposition (From the real axis to the strip).** Let $X$ and $Y$ be real variables on two probability spaces, and let $I$ be an open interval in $\operatorname{int} D_X \cap \operatorname{int} D_Y$ with $M_X = M_Y$ on $I$. Then $E[e^{zX}] = E[e^{zY}]$ for all $z$ with $\operatorname{Re} z \in I$.

*Proof.* The strip $\{\operatorname{Re} z \in I\}$ is open and connected, and it lies in $S_X \cap S_Y$. On it, both complex generating functions are analytic by the first proposition. They agree on the real points of the strip, by the second proposition, and the set $I$ has accumulation points in the strip. The identity theorem of complex analysis gives equality on the whole strip. $\square$

In Mathlib the hypothesis is the equality of the real functions on all of `ℝ`: `eqOn_complexMGF_of_mgf` says `mgf X μ = mgf Y μ' → EqOn (complexMGF X μ) (complexMGF Y μ') {z | z.re ∈ interior (integrableExpSet X μ)}`, for a probability measure `μ`. With the junk value `0`, the equality on `ℝ` also gives $D_X = D_Y$, which is `integrableExpSet_eq_of_mgf`.

**Corollary (The real generating function determines the law).** If $M_X$ and $M_Y$ are finite and equal on an open interval $I$ that contains $0$, then $X$ and $Y$ have the same law.

*Proof.* The proposition gives $E[e^{isX}] = E[e^{isY}]$ for all real $s$, since $\operatorname{Re}(is) = 0 \in I$. The proof of the theorem of Section 3 uses only these values. $\square$

**Proposition (The kernel form contains the measure form).** Let $\kappa$ be the constant kernel from a one-point space $\{\ast\}$ to $\Omega$ with value $\mu$, and let $\nu = \delta_\ast$. Then $X$ is sub-Gaussian with parameter $c$ for $\mu$ if and only if it is sub-Gaussian with parameter $c$ for $\kappa$ and $\nu$.

*Proof.* The mixture $\kappa \circ \delta_\ast$ is $\mu$, so condition 1 is the integrability of $e^{tX}$ for $\mu$. A property holds $\delta_\ast$-almost everywhere if and only if it holds at $\ast$, so condition 2 is the bound $M_X(t) \le e^{ct^2/2}$ for $\mu$. $\square$

This is `HasSubgaussianMGF_iff_kernel`. Mathlib proves the rules once for kernels and transfers them to measures with it.

**Proposition (Adding a conditionally sub-Gaussian variable).** Let $X$ be $\mathcal{G}$-measurable and sub-Gaussian with parameter $c_X$, and let $Y$ be conditionally sub-Gaussian given $\mathcal{G}$ with parameter $c_Y$. Then $X + Y$ is sub-Gaussian with parameter $c_X + c_Y$.

*Proof idea.* $e^{tX}$ is $\mathcal{G}$-measurable, so the tower property of Chapter 6 gives $E[e^{t(X + Y)}] = E[e^{tX} E[e^{tY} \mid \mathcal{G}]] \le e^{c_Y t^2/2} E[e^{tX}] \le e^{(c_X + c_Y)t^2/2}$. $\square$

This is `HasSubgaussianMGF.add_of_hasCondSubgaussianMGF`. By induction along a filtration it gives the *Azuma-Hoeffding inequality* `measure_sum_ge_le_of_hasCondSubgaussianMGF`: if $Y_0$ is sub-Gaussian with parameter $c_0$, the process $(Y_i)$ is adapted to $(\mathcal{F}_i)$, and $Y_{i+1}$ is conditionally sub-Gaussian given $\mathcal{F}_i$ with parameter $c_{i+1}$, then
$$P(Y_0 + \cdots + Y_{n-1} \ge \varepsilon) \le \exp\Big(-\frac{\varepsilon^2}{2(c_0 + \cdots + c_{n-1})}\Big) \qquad (\varepsilon \ge 0).$$
For independent $Y_i$ the conditional law is the law, and the inequality is Hoeffding's inequality of Section 3.

### Examples

**Example (Sums of Poisson variables).** Let $X$ be Poisson with parameter $\lambda$, as in Exercise 3 of Section 3: $M_X(t) = \exp(\lambda(e^t - 1))$ for all real $t$. Let $Y$ be Poisson with parameter $\lambda'$ and independent of $X$. The theorem on sums of Section 3 gives $M_{X + Y}(t) = \exp((\lambda + \lambda')(e^t - 1))$, the generating function of the Poisson law with parameter $\lambda + \lambda'$. Both functions are finite on $\mathbb{R}$, so the corollary shows that $X + Y$ is Poisson with parameter $\lambda + \lambda'$.

**Example (The exponential law).** Let $X$ have the density $e^{-x}$ on $[0, \infty)$. Then $D_X = (-\infty, 1)$ and $M_X(t) = 1/(1 - t)$ there. The function $z \mapsto 1/(1 - z)$ is analytic on the half plane $\operatorname{Re} z < 1$, which is the strip $S_X$, and it agrees with $M_X$ on the real points. By the identity theorem $M_X(z) = 1/(1 - z)$ on $S_X$, and in particular the characteristic function is $E[e^{isX}] = 1/(1 - is)$. The strip method computes a characteristic function without a complex integral.

**Example (An empty strip).** For the Cauchy law $D_X = \{0\}$, as in Exercise 5 of Section 3. Then $\operatorname{int} D_X$ is empty and $S_X$ is empty. The propositions of this section say nothing, and the complex generating function is the characteristic function on the imaginary axis and the junk value $0$ elsewhere. The theorem of Section 3 still applies, with the hypothesis on all of $\mathbb{C}$.

**Example (A walk with steps that depend on the past).** Let $\varepsilon_1, \varepsilon_2, \ldots$ be independent signs with $P(\varepsilon_i = 1) = P(\varepsilon_i = -1) = 1/2$, and let $\mathcal{F}_i$ be the σ-algebra of $\varepsilon_1, \ldots, \varepsilon_i$. Let $a_i$ be an $\mathcal{F}_{i-1}$-measurable variable with $|a_i| \le 1$, for example $a_i = 1$ if $\varepsilon_{i-1} = 1$ and $a_i = 1/2$ otherwise. Put $Y_i = a_i \varepsilon_i$. Given $\mathcal{F}_{i-1}$, the variable $Y_i$ takes the values $\pm a_i$ with probability $1/2$ each, so $E[e^{tY_i} \mid \mathcal{F}_{i-1}] = \cosh(ta_i) \le e^{t^2/2}$ by the Rademacher example of Section 3. The $Y_i$ are not independent, but the Azuma-Hoeffding inequality gives $P(Y_1 + \cdots + Y_n \ge \varepsilon) \le e^{-\varepsilon^2/(2n)}$.

### The library around it

`Mathlib.Probability.Moments.ComplexMGF` proves the analyticity on the strip in the form `analyticOnNhd_complexMGF`, the derivatives `iteratedDeriv_complexMGF`, the junk value `complexMGF_undef` and the uniqueness theorems `Measure.ext_of_complexMGF_eq` and `Measure.ext_of_complexMGF_id_eq`, the second for measures on `ℝ` and the identity. `Mathlib.Probability.Moments.MGFAnalytic` has the real analyticity, the derivatives of the cumulant `deriv_cgf` and `iteratedDeriv_two_cgf`, and the Taylor step of Hoeffding's lemma. `Mathlib.Probability.Moments.SubGaussian` has the sums `Kernel.HasSubgaussianMGF.add`, with parameter $(\sqrt{c_X} + \sqrt{c_Y})^2$ and no independence, and `HasSubgaussianMGF.add_of_indepFun`, with parameter $c_X + c_Y$.

The names of this section at the second depth:

- `hasDerivAt_complexMGF`: at `z` with `z.re ∈ interior (integrableExpSet X μ)`, the derivative of `complexMGF X μ` is `μ[X * cexp (z * X)]`.
- `differentiableOn_complexMGF`: `complexMGF X μ` is complex differentiable on the strip.
- `analyticOn_complexMGF`: `complexMGF X μ` is analytic on the strip.
- `complexMGF_ofReal`: `complexMGF X μ x = mgf X μ x` for real `x`.
- `analyticOn_cgf`: `cgf X μ` is analytic on `interior (integrableExpSet X μ)`.
- `eqOn_complexMGF_of_mgf`: equal real generating functions give equal complex ones on the strip.
- `HasSubgaussianMGF_iff_kernel`: `HasSubgaussianMGF X c μ` is `Kernel.HasSubgaussianMGF X c (Kernel.const Unit μ) (dirac ())`.

Common errors of a learner:

- The strip is built from `interior (integrableExpSet X μ)`, not from `integrableExpSet X μ`. At a boundary point of $D_X$ the function can be finite without a derivative.
- `HasCondSubgaussianMGF` needs `StandardBorelSpace Ω`, because the conditional law `condExpKernel` exists only there. For a variable with values in `ℝ` this is not a restriction, since the law can be moved to `ℝ`.
- `Kernel.HasSubgaussianMGF.add` needs no independence and pays with a larger parameter. For independent or conditionally sub-Gaussian summands use `HasSubgaussianMGF.add_of_indepFun` or `HasSubgaussianMGF.add_of_hasCondSubgaussianMGF`.

### Exercises

1. (A) Let $X$ be uniform on $[0, 1]$. Compute $M_X(z) = E[e^{zX}]$ for $z \in \mathbb{C}$ and check that $M_X'(0) = 1/2$.
2. (A) Show that $D_X = \mathbb{R}$ for a bounded variable $X$, so $S_X = \mathbb{C}$ and $z \mapsto E[e^{zX}]$ is an entire function.
3. (B) Let $X$ be standard Gaussian. Use $M_X(t) = e^{t^2/2}$ and the identity theorem to compute the characteristic function $E[e^{isX}] = e^{-s^2/2}$.
4. (B) Let $X$ and $Y$ be independent, with gamma laws of parameters $(a, 1)$ and $(b, 1)$. Use generating functions to show that $X + Y$ has the gamma law with parameters $(a + b, 1)$.
5. (B) Show that $K_X$ is convex on $\operatorname{int} D_X$ with the lemma on the tilted law of Section 3.
6. (B) Let $X$ and $Y$ be sub-Gaussian with parameters $c_X$ and $c_Y$, with no independence. Show with Hölder's inequality that $X + Y$ is sub-Gaussian with parameter $(\sqrt{c_X} + \sqrt{c_Y})^2$.
7. (C) Let $(M_n)$ be a martingale (Chapter 7) with $M_0 = 0$ and $|M_{i+1} - M_i| \le d_i$. Show that $P(M_n \ge \varepsilon) \le \exp(-\varepsilon^2/(2\sum_{i < n} d_i^2))$, with Hoeffding's lemma applied to the conditional law.
8. (C) Find two different laws with $M_X = M_Y$ on $(-\infty, 0]$, or show that none exist.

### Notes and history

The method of the strip is the method of analytic characteristic functions: a law whose generating function is finite near $0$ has a characteristic function that extends to an analytic function on a strip, and the identity theorem then works on the real axis. The inequality for sums of bounded martingale differences carries the names of Azuma and Hoeffding. Its proof is the proof of Hoeffding's inequality with the conditional law in place of the law, and the kernel form of Mathlib makes the two proofs one.

### Reference

<?reference?>
