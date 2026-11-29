---
title: Disintegration and conditional distributions
kind: theory
modules:
  - Mathlib.Probability.Kernel.Disintegration.Basic
  - Mathlib.Probability.Kernel.Disintegration.CondCDF
  - Mathlib.Probability.Kernel.Disintegration.StandardBorel
  - Mathlib.Probability.Kernel.Disintegration.Unique
  - Mathlib.Probability.Kernel.Disintegration.Integral
  - Mathlib.Probability.Kernel.CondDistrib
  - Mathlib.Probability.HasCondDistrib
  - Mathlib.Probability.Kernel.Posterior
explains:
  E3: [MeasureTheory.Measure.condKernel, MeasureTheory.Measure.IsCondKernel, ProbabilityTheory.condCDF, ProbabilityTheory.condDistrib, ProbabilityTheory.HasCondDistrib, ProbabilityTheory.posterior, ProbabilityTheory.posterior_eq_withDensity]
  E2: [MeasureTheory.Measure.disintegrate, MeasureTheory.Measure.integral_condKernel, MeasureTheory.Measure.instIsMarkovKernelCondKernel, ProbabilityTheory.condKernel_compProd, ProbabilityTheory.Kernel.condKernel, ProbabilityTheory.measure_condCDF_Iic, ProbabilityTheory.condCDF_ae_eq, ProbabilityTheory.instIsMarkovKernelCondDistrib, ProbabilityTheory.compProd_map_condDistrib, ProbabilityTheory.condDistrib_comp_map, ProbabilityTheory.condDistrib_ae_eq_condExp, ProbabilityTheory.setLIntegral_preimage_condDistrib, ProbabilityTheory.condDistrib_const, ProbabilityTheory.HasLaw.prodMk_of_hasCondDistrib, ProbabilityTheory.HasCondDistrib.hasLaw_of_const, ProbabilityTheory.HasCondDistrib.comp_left, ProbabilityTheory.HasCondDistrib.of_compProd, ProbabilityTheory.instIsMarkovKernelPosterior, ProbabilityTheory.swap_compProd_posterior, ProbabilityTheory.posterior_posterior, ProbabilityTheory.Kernel.boolKernel, ProbabilityTheory.posterior_boolKernel_apply_true, ProbabilityTheory.compProd_posterior_eq_map_swap, ProbabilityTheory.ae_eq_posterior_of_compProd_eq, ProbabilityTheory.posterior_comp_self, ProbabilityTheory.posterior_comp, ProbabilityTheory.Kernel.condKernel_apply_eq_condKernel, MeasureTheory.Measure.setIntegral_condKernel, ProbabilityTheory.setIntegral_condKernel]
  E1: auto
lower:
  ProbabilityTheory.Kernel.condKernel: "The parametric form of the conditional kernel, with the same idea as the measure form at E3."
  ProbabilityTheory.posterior_posterior: "A short consequence of the defining equation and the uniqueness of the posterior."
  ProbabilityTheory.compProd_posterior_eq_map_swap: "The defining equation of the posterior, a direct consequence of the construction."
  ProbabilityTheory.ae_eq_posterior_of_compProd_eq: "The uniqueness of the posterior, the same argument as the uniqueness of the conditional kernel."
  ProbabilityTheory.posterior_comp_self: "The second marginal of the defining equation, a one line proof."
  ProbabilityTheory.posterior_comp: "A rule for the posterior of a composition, a computation with the defining equation."
  ProbabilityTheory.Kernel.condKernel_apply_eq_condKernel: "The uniqueness of the conditional kernel at each parameter."
  MeasureTheory.Measure.setIntegral_condKernel: "The iterated integral formula on a rectangle."
  ProbabilityTheory.setIntegral_condKernel: "The parametric form of the formula on a rectangle."
families: []
requires: [V03, V13, V15, V20.C01, V20.C02, V20.C03, V20.C04, V20.C05, V20.C06, V20.C07]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Disintegration and conditional distributions

### Overview

Section 1 builds a joint law $\mu \otimes \kappa$ on $X \times Y$ from a law $\mu$ and a kernel $\kappa$. This section goes in the other direction. A finite measure $\rho$ on $X \times Y$ is a *disintegration* problem: find a kernel $\kappa$ with $\rho = \rho_X \otimes \kappa$, where $\rho_X$ is the first marginal. The kernel $\kappa(x)$ is the conditional law of the second coordinate given that the first is $x$. If $Y$ is a standard Borel space, such a kernel exists and is unique $\rho_X$-a.e. The conditional distribution of a variable given another variable and the posterior of Bayesian statistics are applications of this result.

### Definitions

**Definition (Conditional kernel).** Let $\rho$ be a finite measure on $X \times Y$ with first marginal $\rho_X$. A *conditional kernel* for $\rho$ is a Markov kernel $\kappa$ from $X$ to $Y$ with $\rho_X \otimes \kappa = \rho$, that is,
$$\rho(A \times B) = \int_A \kappa(x)(B)\, \rho_X(dx) \quad \text{for all measurable } A, B.$$

::: mathlib
`MeasureTheory.Measure.IsCondKernel` · `Mathlib.Probability.Kernel.Disintegration.Basic`

`ρ.IsCondKernel ρCond` is a class that says `ρ.fst ⊗ₘ ρCond = ρ`. `Measure.disintegrate` extracts the equation. The class lets the library state results for each conditional kernel, and the canonical one below is an instance.

<?decl MeasureTheory.Measure.IsCondKernel?>
:::

::: mathlib
`MeasureTheory.Measure.condKernel` · `Mathlib.Probability.Kernel.Disintegration.StandardBorel`

`ρ.condKernel : Kernel α Ω` is a conditional kernel for a finite measure `ρ` on `α × Ω`, for a standard Borel `Ω` and any measurable space `α`. It is a Markov kernel (`Measure.instIsMarkovKernelCondKernel`). `Measure.integral_condKernel` is the iterated integral $\int_X \int_Y f(x, y)\, \kappa(x)(dy)\, \rho_X(dx) = \int f\, d\rho$. `condKernel_compProd` is the uniqueness: the conditional kernel of `μ ⊗ₘ κ` is `κ`, `μ`-a.e. `Kernel.condKernel` is the form for a kernel to a product space, with parameters.

<?decl MeasureTheory.Measure.condKernel?>
:::

**Definition (Conditional kernel of a kernel).** Let $\kappa$ be a finite kernel from $A$ to $X \times Y$, with $Y$ standard Borel. A *conditional kernel* of $\kappa$ is a kernel $\eta$ from $A \times X$ to $Y$ with $\kappa = \operatorname{fst}(\kappa) \otimes \eta$. For each $a$, the kernel $x \mapsto \eta(a, x)$ is a conditional kernel of $\kappa(a)$, and it depends on $a$ in a measurable way. This is `Kernel.condKernel`. Section 6 of this chapter describes the main steps of its construction.

**Definition (Conditional distribution function).** For a finite measure $\rho$ on $X \times \mathbb{R}$, a *conditional distribution function* is a map $F : X \times \mathbb{R} \to [0, 1]$ such that $F(x, \cdot)$ is a distribution function for each $x$, $F(\cdot, t)$ is measurable for each $t$, and $\rho(A \times (-\infty, t]) = \int_A F(x, t)\, \rho_X(dx)$.

::: mathlib
`ProbabilityTheory.condCDF` · `Mathlib.Probability.Kernel.Disintegration.CondCDF`

`condCDF ρ a` is a Stieltjes function, the conditional distribution function at `a`. Its measure is a probability measure with `measure_condCDF_Iic`. It is built from the Radon-Nikodym derivatives `preCDF ρ r` of the measures $A \mapsto \rho(A \times (-\infty, r])$ with respect to $\rho_X$, for rational $r$. `condCDF_ae_eq` says that `condCDF` agrees with these derivatives a.e.

<?decl ProbabilityTheory.condCDF?>
:::

**Definition (Conditional distribution).** Let $X : \Omega \to E$ and $Y : \Omega \to F$ be measurable, with $F$ standard Borel. The *conditional distribution* of $Y$ given $X$ is a Markov kernel $\kappa$ from $E$ to $F$ such that the law of $(X, Y)$ is $\mathcal{L}(X) \otimes \kappa$. It is the conditional kernel of the law of $(X, Y)$.

::: mathlib
`ProbabilityTheory.condDistrib` · `Mathlib.Probability.Kernel.CondDistrib`

`condDistrib Y X μ : Kernel β Ω` is `(μ.map (fun a ↦ (X a, Y a))).condKernel`. It is a Markov kernel (`instIsMarkovKernelCondDistrib`). `compProd_map_condDistrib` is the defining property `μ.map X ⊗ₘ condDistrib Y X μ = μ.map (X, Y)`, and `condDistrib_comp_map` gives the law of `Y` back. `condDistrib_ae_eq_condExp` connects it with Chapter 6: `condDistrib Y X μ (X a) s` is a.e. the conditional probability $P(Y \in s \mid X)$. `setLIntegral_preimage_condDistrib` is $\int_{\{X \in t\}} \kappa(X)(s)\, dP = P(X \in t, Y \in s)$.

<?decl ProbabilityTheory.condDistrib?>
:::

::: mathlib
`ProbabilityTheory.HasCondDistrib` · `Mathlib.Probability.HasCondDistrib`

`HasCondDistrib Y X κ P` says that `κ` is the conditional distribution of `Y` given `X` under `P`, in the a.e. sense. It is the analogue of `HasLaw` from Chapter 1, and it does not need a standard Borel space. `HasLaw.prodMk_of_hasCondDistrib` gives the law `Q ⊗ₘ κ` of `(X, Y)` from the law `Q` of `X`. `HasCondDistrib.hasLaw_of_const` says that a constant conditional distribution is the law of `Y`. `HasCondDistrib.comp_left` and `HasCondDistrib.of_compProd` are the rules for a function of `Y` and for the chain rule of conditional laws.

<?decl ProbabilityTheory.HasCondDistrib?>
:::

**Definition (Posterior).** Let $\mu$ be a prior law on a parameter space $\Theta$ and let $\kappa$ be a kernel from $\Theta$ to a sample space $X$: the law of the data given the parameter. The *posterior* is a kernel $\kappa^\dagger$ from $X$ to $\Theta$ with
$$(\kappa \circ \mu) \otimes \kappa^\dagger = \operatorname{swap}_*(\mu \otimes \kappa).$$
It is the conditional law of the parameter given the data.

::: mathlib
`ProbabilityTheory.posterior` · `Mathlib.Probability.Kernel.Posterior`

`posterior κ μ`, with the notation `κ†μ`, is defined for a standard Borel parameter space `Ω`, through `condKernel`. It is a Markov kernel (`instIsMarkovKernelPosterior`). `swap_compProd_posterior` is the defining equation, and `posterior_posterior` says that the posterior of the posterior is `κ`, a.e. For the kernel `Kernel.boolKernel μ ν` from `Bool`, `posterior_boolKernel_apply_true` is Bayes' formula with Radon-Nikodym derivatives.

<?decl ProbabilityTheory.posterior?>
:::

### Theorems and proofs

**Theorem (Disintegration on the real line).** Let $\rho$ be a finite measure on $X \times \mathbb{R}$. Then $\rho$ has a conditional kernel.

*Proof sketch.* For rational $r$, the measure $A \mapsto \rho(A \times (-\infty, r])$ is below $\rho_X$, so it has a Radon-Nikodym derivative $G_r$ with $0 \le G_r \le 1$ a.e. (Volume 18). For $r < s$, $G_r \le G_s$ a.e., and $G_r \to 0$ as $r \to -\infty$ and $G_r \to 1$ as $r \to \infty$ a.e., by the monotone convergence theorem. There are countably many rationals, so off one null set $N$ all these properties hold. For $x \notin N$, let $F(x, t) = \inf_{r > t,\, r \in \mathbb{Q}} G_r(x)$: it is a distribution function. For $x \in N$, let $F(x, \cdot)$ be a fixed distribution function. Then $\kappa(x)$, the measure of $F(x, \cdot)$, is a Markov kernel, and $\rho(A \times (-\infty, t]) = \int_A F(x, t)\, \rho_X(dx)$ for all $t$. The sets $A \times (-\infty, t]$ form a $\pi$-system that generates the product $\sigma$-algebra, so $\rho = \rho_X \otimes \kappa$. $\square$

**Theorem (Disintegration on a standard Borel space).** If $Y$ is standard Borel, then each finite measure on $X \times Y$ has a conditional kernel, and it is unique $\rho_X$-a.e.

*Proof.* A standard Borel space has a measurable embedding $\iota : Y \to \mathbb{R}$ with a measurable image. Disintegrate the image measure of $\rho$ on $X \times \mathbb{R}$. The kernel gives full measure to $\iota(Y)$ for $\rho_X$-a.e. $x$, so it pulls back to $Y$, after a change on a null set. For the uniqueness, two conditional kernels $\kappa$ and $\kappa'$ give $\int_A \kappa(x)(B)\, d\rho_X = \int_A \kappa'(x)(B)\, d\rho_X$ for all $A$, so $\kappa(x)(B) = \kappa'(x)(B)$ a.e. for each $B$. Use a countable $\pi$-system that generates the $\sigma$-algebra of $Y$. $\square$

Mathlib follows these steps: `condCDF` for the real case, and `Measure.condKernel` through the embedding.

**Proposition.** Let $\kappa$ be a finite kernel from $A$ to $X \times Y$, with $Y$ standard Borel, and let $\eta$ be its conditional kernel. For each $a$, $\eta(a, x)$ is the conditional kernel of the measure $\kappa(a)$ at $x$, for $\operatorname{fst}(\kappa)(a)$-a.e. $x$.

*Proof.* At a fixed $a$, the equation $\kappa = \operatorname{fst}(\kappa) \otimes \eta$ says that $x \mapsto \eta(a, x)$ is a conditional kernel of $\kappa(a)$. The uniqueness part of the theorem above gives the claim. $\square$

**Proposition.** Let $\rho$ be a finite measure on $X \times Y$, with $Y$ standard Borel and conditional kernel $\kappa$. Let $S \subseteq X$ and $T \subseteq Y$ be measurable, and let $f$ be integrable on $S \times T$. Then
$$\int_S \int_T f(x, y)\, \kappa(x)(dy)\, \rho_X(dx) = \int_{S \times T} f\, d\rho.$$

*Proof.* The function $f \mathbf{1}_{S \times T}$ is integrable, and its inner integral at $x$ is $\mathbf{1}_S(x) \int_T f(x, y)\, \kappa(x)(dy)$. Apply the iterated integral formula of Section 1 to it, with the equation $\rho = \rho_X \otimes \kappa$. $\square$

**Proposition.** Let $\kappa$ be a finite kernel from $A$ to $X \times Y$, with $Y$ standard Borel and conditional kernel $\eta$. For each $a$, measurable $S$ and $T$, and $f$ integrable on $S \times T$ for $\kappa(a)$,
$$\int_S \int_T f(x, y)\, \eta(a, x)(dy)\, \operatorname{fst}(\kappa)(a)(dx) = \int_{S \times T} f\, d\kappa(a).$$

*Proof.* Use the proof above with $\kappa(a) = \operatorname{fst}(\kappa)(a) \otimes \eta(a, \cdot)$. $\square$

**Theorem (Conditional expectation as an integral).** If $Y$ is real and integrable and $\kappa$ is the conditional distribution of $Y$ given $X$, then $E[Y \mid X] = \int y\, \kappa(X)(dy)$ a.s. More generally, $E[g(X, Y) \mid X] = \int g(X, y)\, \kappa(X)(dy)$ for an integrable $g(X, Y)$.

*Proof.* The right side is $\sigma(X)$-measurable. For a set $\{X \in A\}$, the iterated integral formula for $\mathcal{L}(X) \otimes \kappa$ gives $E[g(X, Y) \mathbf{1}_A(X)] = \int_A \int g(x, y)\, \kappa(x)(dy)\, \mathcal{L}(X)(dx)$. $\square$

The rest of this part is about the posterior. Fix a finite measure $\mu$ on a standard Borel space $\Theta$ and a finite kernel $\kappa$ from $\Theta$ to $X$, and let $\nu = \kappa \circ \mu$, the law of the data.

**Proposition.** $\nu \otimes \kappa^\dagger = \operatorname{swap}_*(\mu \otimes \kappa)$.

*Proof.* The first marginal of $\operatorname{swap}_*(\mu \otimes \kappa)$ is the second marginal of $\mu \otimes \kappa$, which is $\nu$. The posterior is the conditional kernel of $\operatorname{swap}_*(\mu \otimes \kappa)$, so the equation is the defining property of a conditional kernel. $\square$

**Proposition.** Let $\eta$ be a kernel from $X$ to $\Theta$ with $\nu \otimes \eta = \operatorname{swap}_*(\mu \otimes \kappa)$. Then $\eta(x) = \kappa^\dagger(x)$ for $\nu$-a.e. $x$.

*Proof.* By the proposition above, $\nu \otimes \eta = \nu \otimes \kappa^\dagger$. For measurable $A \subseteq \Theta$ and $B \subseteq X$, this gives $\int_B \eta(x)(A)\, \nu(dx) = \int_B \kappa^\dagger(x)(A)\, \nu(dx)$, and for $B = X$ both integrals are $(\mu \otimes \kappa)(A \times X) < \infty$. So $\eta(x)(A) = \kappa^\dagger(x)(A)$ for $\nu$-a.e. $x$. A standard Borel space has a countable $\pi$-system $\mathcal{P}$ that generates its $\sigma$-algebra and contains $\Theta$. Off one $\nu$-null set, $\eta(x)$ and the probability measure $\kappa^\dagger(x)$ agree on $\mathcal{P}$, so they are equal by the uniqueness of measures (Volume 18). $\square$

**Proposition.** If $\kappa$ is a Markov kernel, then $\kappa^\dagger \circ \nu = \mu$.

*Proof.* Take the second marginal of both sides of the defining equation. On the left it is $\kappa^\dagger \circ \nu$. On the right it is the first marginal of $\mu \otimes \kappa$, which is $\mu$ because each $\kappa(\theta)$ is a probability measure. $\square$

**Proposition.** If $\kappa$ is a Markov kernel and $X$ is standard Borel, then $(\kappa^\dagger)^\dagger = \kappa$ $\mu$-a.e., where the second posterior is taken for the prior $\nu$.

*Proof.* By the proposition above, $\kappa^\dagger \circ \nu = \mu$. Apply $\operatorname{swap}_*$ to the defining equation: $\mu \otimes \kappa = \operatorname{swap}_*(\nu \otimes \kappa^\dagger)$. This is the equation of the uniqueness proposition for $(\kappa^\dagger)^\dagger$, with $\eta = \kappa$, so the uniqueness gives the claim. $\square$

**Proposition.** Let $X$ be standard Borel and let $\eta$ be a finite kernel from $X$ to $Y$. Then $(\eta \circ \kappa)^\dagger = \kappa^\dagger \circ \eta^\dagger$, a.e. for the law $\eta \circ \nu$, where $\eta^\dagger$ is the posterior of $\eta$ for the prior $\nu$.

*Proof.* Let $\xi = \kappa^\dagger \circ \eta^\dagger$, and fix measurable $C \subseteq Y$ and $A \subseteq \Theta$. The defining equation of $\eta^\dagger$ and then that of $\kappa^\dagger$ give
$$\int_C \xi(y)(A)\, (\eta \circ \nu)(dy) = \int_X \eta(x)(C)\, \kappa^\dagger(x)(A)\, \nu(dx) = \int_A (\eta \circ \kappa)(\theta)(C)\, \mu(d\theta).$$
So $(\eta \circ \nu) \otimes \xi$ and $\operatorname{swap}_*(\mu \otimes (\eta \circ \kappa))$ are finite measures that agree on rectangles, and they are equal. The uniqueness gives the claim. $\square$

The main theorem on the posterior is Bayes' formula. It needs a density of $\kappa(\theta)$ with respect to $\nu$ that is measurable in the pair $(\theta, x)$. Section 5 of this chapter gives such a density, the Radon-Nikodym derivative of $\kappa$ with respect to the constant kernel with value $\nu$.

**Theorem (Bayes' formula).** Assume that $\kappa(\theta) \ll \nu$ for $\mu$-a.e. $\theta$, and let $p : \Theta \times X \to [0, \infty]$ be measurable with $\kappa(\theta) = p(\theta, \cdot)\, \nu$ for $\mu$-a.e. $\theta$. Then for $\nu$-a.e. $x$,
$$\kappa^\dagger(x)(A) = \int_A p(\theta, x)\, \mu(d\theta) \quad \text{for all measurable } A \subseteq \Theta.$$

*Proof.* Let $\eta(x)(A) = \int_A p(\theta, x)\, \mu(d\theta)$. For each $x$ this is a measure on $\Theta$, and $x \mapsto \eta(x)(A)$ is measurable by Tonelli's theorem, because $p$ is jointly measurable. So $\eta$ is a kernel from $X$ to $\Theta$. For measurable $A \subseteq \Theta$ and $B \subseteq X$, Tonelli's theorem and the density of $\kappa(\theta)$ give
$$(\nu \otimes \eta)(B \times A) = \int_B \int_A p(\theta, x)\, \mu(d\theta)\, \nu(dx) = \int_A \int_B p(\theta, x)\, \nu(dx)\, \mu(d\theta) = \int_A \kappa(\theta)(B)\, \mu(d\theta).$$
The right side is $(\mu \otimes \kappa)(A \times B) = \operatorname{swap}_*(\mu \otimes \kappa)(B \times A)$. With $B = X$ and $A = \Theta$, the total mass is $\int \kappa(\theta)(X)\, \mu(d\theta) < \infty$, so both measures are finite. The rectangles $B \times A$ form a $\pi$-system that generates the product $\sigma$-algebra and contains $X \times \Theta$, so $\nu \otimes \eta = \operatorname{swap}_*(\mu \otimes \kappa)$. The uniqueness proposition gives $\eta(x) = \kappa^\dagger(x)$ for $\nu$-a.e. $x$. $\square$

The posterior is the prior times the likelihood $p(\theta, x)$, and the formula has no normalizing constant, because $p$ is the density with respect to the law $\nu$ of the data. For a countable $\Theta$, the hypothesis $\kappa(\theta) \ll \nu$ holds for each $\theta$ with $\mu(\{\theta\}) > 0$, so it holds $\mu$-a.e.

::: mathlib
`ProbabilityTheory.posterior_eq_withDensity` · `Mathlib.Probability.Kernel.Posterior`

The hypothesis is `∀ᵐ ω ∂μ, κ ω ≪ κ ∘ₘ μ`, and the conclusion is `(κ†μ) x = μ.withDensity (fun ω ↦ κ.rnDeriv (Kernel.const _ (κ ∘ₘ μ)) ω x)` for a.e. `x`. The class `CountableOrCountablyGenerated Ω 𝓧` makes `Kernel.rnDeriv` jointly measurable. `posterior_eq_withDensity_of_countable` is the case of a countable `Ω`, with `(κ ω).rnDeriv (κ ∘ₘ μ) x`.

<?decl ProbabilityTheory.posterior_eq_withDensity?>
:::

### Examples

**Example (The Gaussian pair).** Let $(X, Y)$ be a centred Gaussian vector with unit variances and correlation $r \in (-1, 1)$. Then $Y = rX + \sqrt{1 - r^2}\, Z$ with $Z$ standard Gaussian and independent of $X$. So the conditional distribution of $Y$ given $X = x$ is $\mathcal{N}(rx, 1 - r^2)$, and $\kappa(x) = \mathcal{N}(rx, 1 - r^2)$ is a conditional kernel. It agrees with the regression of Chapter 6: $E[Y \mid X] = rX$.

**Example (Bayes for a diagnostic test).** A disease has the prior probability $0.01$. A test is positive with probability $0.99$ for an ill person and $0.05$ for a healthy person. With $\Theta = \{\text{ill}, \text{healthy}\}$ and $X = \{+, -\}$, the posterior is
$$\kappa^\dagger(+)(\{\text{ill}\}) = \frac{0.01 \cdot 0.99}{0.01 \cdot 0.99 + 0.99 \cdot 0.05} = \frac{0.0099}{0.0594} = \frac{1}{6} \approx 0.167.$$
A positive result raises the probability from $1\%$ to about $17\%$ only.

**Example (A normal prior and a normal likelihood).** Let $\Theta = X = \mathbb{R}$, $\mu = \mathcal{N}(0, 1)$ and $\kappa(\theta) = \mathcal{N}(\theta, 1)$. Then $\nu = \mathcal{N}(0, 2)$, the law of the sum of two independent standard normal variables. Let $\phi_s$ be the density of $\mathcal{N}(0, s)$. The density of $\kappa(\theta)$ with respect to $\nu$ is $p(\theta, x) = \phi_1(x - \theta) / \phi_2(x)$, so Bayes' formula gives the density $\theta \mapsto \phi_1(x - \theta)\phi_1(\theta)/\phi_2(x)$ of $\kappa^\dagger(x)$ with respect to the Lebesgue measure. Since $-\frac12 (x - \theta)^2 - \frac12 \theta^2 = -(\theta - \frac{x}{2})^2 - \frac{x^2}{4}$,
$$\frac{\phi_1(x - \theta)\phi_1(\theta)}{\phi_2(x)} = \frac{(2\pi)^{-1} e^{-(\theta - x/2)^2 - x^2/4}}{(4\pi)^{-1/2} e^{-x^2/4}} = \frac{1}{\sqrt{\pi}}\, e^{-(\theta - x/2)^2}.$$
So $\kappa^\dagger(x) = \mathcal{N}(x/2, 1/2)$. After the observation $x = 3$, the best guess for $\theta$ is $1.5$, half way between the prior mean and the data.

**Counterexample (Bayes' formula needs absolute continuity).** Let $\mu$ be the uniform law on $[0, 1]$ and $\kappa(\theta) = \delta_\theta$, an observation without noise. Then $\nu = \mu$, and $\kappa^\dagger(x) = \delta_x$ for $\nu$-a.e. $x$, since $\operatorname{swap}_*(\mu \otimes \kappa)$ is the law of $(U, U)$. But $\delta_\theta$ and $\nu$ are mutually singular, so the density of the absolutely continuous part of $\kappa(\theta)$ is $0$, and the right side of Bayes' formula is the zero measure. The hypothesis fails for every $\theta$.

**Counterexample (The Borel-Kolmogorov paradox).** Let a point be uniform on the sphere $S^2$. Given that it is on the equator, its longitude is uniform. Given that it is on the meridian of longitude $0$ and its antipode, its latitude $\theta$ is not uniform: it has the density $\frac{1}{2}\cos\theta$ on $[-\pi/2, \pi/2]$, from the conditional distribution of the latitude given the longitude. The equator and a full meridian are congruent great circles, so the two answers show that a conditional law on one null event has no meaning. A conditional distribution is a kernel, defined a.e. for a given variable, and its value at one point depends on the variable.

### The library around it

The directory `Mathlib/Probability/Kernel/Disintegration/` has the construction. `CondCDF.lean` does the real case for measures, `StandardBorel.lean` extends it to standard Borel spaces and to kernels, `Unique.lean` proves the uniqueness, and `Integral.lean` has the integral formulas. `Kernel.condKernel` needs either a countable source or a countably generated $\sigma$-algebra, which is the `CountableOrCountablyGenerated` class.

The results of this section without a box:

- `ProbabilityTheory.compProd_posterior_eq_map_swap`: the equation `(κ ∘ₘ μ) ⊗ₘ κ†μ = (μ ⊗ₘ κ).map Prod.swap`.
- `ProbabilityTheory.ae_eq_posterior_of_compProd_eq`: a finite kernel that satisfies this equation is a.e. equal to `κ†μ`.
- `ProbabilityTheory.posterior_comp_self`: for a Markov kernel, `κ†μ ∘ₘ (κ ∘ₘ μ) = μ`.
- `ProbabilityTheory.posterior_comp`: the posterior of `η ∘ₖ κ` is `κ†μ ∘ₖ η†(κ ∘ₘ μ)`, a.e.
- `ProbabilityTheory.Kernel.condKernel_apply_eq_condKernel`: `(fun b ↦ κ.condKernel (a, b)) =ᵐ[κ.fst a] (κ a).condKernel`.
- `MeasureTheory.Measure.setIntegral_condKernel`: the iterated integral over `s ×ˢ t` against `ρ.condKernel` and `ρ.fst`, for `f` integrable on `s ×ˢ t`.
- `ProbabilityTheory.setIntegral_condKernel`: the same formula at `a`, with `κ.condKernel (a, b)` and `κ.fst a`.

Chapter 6 uses `condDistrib` to build `condExpKernel`, and the distribution function `ProbabilityTheory.cdf` of Chapter 4 is built from `condCDF` with the measure on `Unit × ℝ`.

### Exercises

1. (A) Let $\rho = \mu \times \nu$ be a product of probability measures. Prove that the constant kernel $\kappa(x) = \nu$ is a conditional kernel for $\rho$.
2. (A) For a finite set $X \times Y$ with $\rho(\{(x, y)\}) = p_{xy}$, compute the conditional kernel and explain the choice at points $x$ with $\sum_y p_{xy} = 0$.
3. (A) In the Bayes example, compute the posterior probability of illness after two independent positive tests.
4. (B) Prove that $Y$ and $X$ are independent if and only if the conditional distribution of $Y$ given $X$ is a.e. constant.
5. (B) Let $\Theta$ have the uniform law on $[0, 1]$, and given $\Theta = \theta$ let $X$ be the number of successes in $n$ Bernoulli trials with parameter $\theta$. Prove that the posterior given $X = k$ is the Beta law with parameters $k + 1$ and $n - k + 1$.
6. (B) Let $(X, Y)$ have the density $f$ on $\mathbb{R}^2$. Prove that $\kappa(x)(dy) = f(x, y) / f_X(x)\, dy$ is a conditional kernel where $f_X(x) > 0$.
7. (B) Let $\mu = \mathcal{N}(0, s)$ and $\kappa(\theta) = \mathcal{N}(\theta, 1)$. Use Bayes' formula to prove $\kappa^\dagger(x) = \mathcal{N}\big(\frac{s x}{1 + s}, \frac{s}{1 + s}\big)$.
8. (C) Compute the density of the latitude in the Borel-Kolmogorov paradox, with the change of variables to longitude and latitude.

### Notes and history

Kolmogorov discussed the paradox of the sphere in his *Grundbegriffe* of 1933, and used it to explain that conditional probability with respect to a null event depends on the $\sigma$-algebra. The existence of regular conditional probabilities on Polish spaces is a classical result of measure theory. Bayes' paper on inverse probability was published in 1763, after his death.

### Reference

<?reference?>
