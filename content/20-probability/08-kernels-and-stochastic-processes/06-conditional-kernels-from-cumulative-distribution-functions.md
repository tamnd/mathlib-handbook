---
title: Conditional kernels from cumulative distribution functions
kind: api
modules:
  - Mathlib.Probability.Kernel.Disintegration.MeasurableStieltjes
  - Mathlib.Probability.Kernel.Disintegration.CDFToKernel
  - Mathlib.Probability.Kernel.Disintegration.Density
  - Mathlib.Probability.Kernel.Disintegration.Basic
  - Mathlib.Probability.Kernel.Disintegration.CondCDF
explains:
  E2: [ProbabilityTheory.IsRatStieltjesPoint, ProbabilityTheory.IsMeasurableRatCDF, ProbabilityTheory.stieltjesOfMeasurableRat, ProbabilityTheory.IsCondKernelCDF, ProbabilityTheory.IsCondKernelCDF.toKernel, ProbabilityTheory.compProd_toKernel, ProbabilityTheory.IsRatCondKernelCDF, ProbabilityTheory.Kernel.density, ProbabilityTheory.Kernel.setIntegral_density, ProbabilityTheory.Kernel.martingale_densityProcess, ProbabilityTheory.Kernel.measurable_density, ProbabilityTheory.setLIntegral_condCDF, ProbabilityTheory.Kernel.condKernelCountable]
  E1: auto
lower:
  ProbabilityTheory.Kernel.density: "A measurable choice of densities, a construction for the disintegration and the derivatives of kernels."
  ProbabilityTheory.Kernel.setIntegral_density: "The defining property of Kernel.density, a technical step of the construction."
  ProbabilityTheory.stieltjesOfMeasurableRat: "A repair step that turns a measurable rational family into Stieltjes functions, a technical tool."
  ProbabilityTheory.Kernel.measurable_density: "The joint measurability of Kernel.density, a limit superior of measurable functions."
  ProbabilityTheory.setLIntegral_condCDF: "The defining equation of condCDF, a step of the disintegration on the real line."
  ProbabilityTheory.Kernel.condKernelCountable: "An auxiliary construction for the countable case of Kernel.condKernel."
families: []
requires: [V18, V20.C01, V20.C07]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Conditional kernels from cumulative distribution functions

### Overview

Section 2 stated the disintegration theorem. For a kernel $\kappa$ from $\alpha$ to $\beta \times \Omega$, with $\Omega$ a standard Borel space, there is a kernel $\eta$ from $\alpha \times \beta$ to $\Omega$ such that $\kappa = \kappa_1 \otimes \eta$, where $\kappa_1$ is the first marginal. This section describes the three modules that do the main work of the proof, and two results of the modules for the real case and for a countable parameter space. They are technical, but they contain constructions that are useful on their own.

The proof reduces to the case $\Omega = \mathbb{R}$, and on $\mathbb{R}$ a probability measure is given by its cumulative distribution function. So the task is to build a function $F(a, b, x)$ such that, for each $(a, b)$, the function $x \mapsto F(a, b, x)$ is a distribution function, and the joint law satisfies
$$\int_{s} F(a, b, x) \, d\kappa_1(a)(b) = \kappa(a)(s \times (-\infty, x]).$$
The difficulty is measurability. The equation for a fixed $x$ determines $F(a, \cdot, x)$ only up to a null set, and the null set depends on $x$. There are uncountably many values of $x$, so the union of the null sets can be large.

The solution has two steps. First, work with rational $x$ only. A countable union of null sets is null, so the properties of a distribution function hold for all rational $x$ at once, outside one null set. Second, extend from $\mathbb{Q}$ to $\mathbb{R}$ by right limits, and replace the function by a default distribution function on the exceptional set. The module `Mathlib.Probability.Kernel.Disintegration.MeasurableStieltjes` does the second step in a measurable way. The module `Mathlib.Probability.Kernel.Disintegration.CDFToKernel` turns the result into a kernel. The module `Mathlib.Probability.Kernel.Disintegration.Density` gives the first step on a general space, with a martingale.

### The library around it

#### Measurable families of distribution functions on the rationals

A point $a$ is a Stieltjes point of $f : \alpha \to \mathbb{Q} \to \mathbb{R}$ when $f(a)$ is monotone, tends to $0$ at $-\infty$ and to $1$ at $+\infty$, and is right continuous in the rational sense: $\inf_{r > t} f(a, r) = f(a, t)$ for each rational $t$. The structure `ProbabilityTheory.IsRatStieltjesPoint` records these four properties. The set of Stieltjes points of a measurable $f$ is measurable, by `ProbabilityTheory.measurableSet_isRatStieltjesPoint`.

The structure `ProbabilityTheory.IsMeasurableRatCDF` $f$ asks that each point is a Stieltjes point and that $f$ is measurable. For such an $f$, the definition `ProbabilityTheory.IsMeasurableRatCDF.stieltjesFunction` extends $f(a)$ to a `StieltjesFunction` on $\mathbb{R}$ by $F(a, x) = \inf_{r > x} f(a, r)$. The theorem `ProbabilityTheory.IsMeasurableRatCDF.stieltjesFunction_eq` says that the extension agrees with $f$ on $\mathbb{Q}$, and `ProbabilityTheory.IsMeasurableRatCDF.measurable_stieltjesFunction` says that $a \mapsto F(a, x)$ is measurable for each real $x$.

A general measurable $f$ has Stieltjes points and other points. The function `ProbabilityTheory.defaultRatCDF` is the distribution function of the Dirac mass at $0$, restricted to $\mathbb{Q}$. The function `ProbabilityTheory.toRatCDF` $f$ replaces $f(a)$ by this default at each point $a$ that is not a Stieltjes point, and `ProbabilityTheory.isMeasurableRatCDF_toRatCDF` shows that the result has the property `ProbabilityTheory.IsMeasurableRatCDF`. The composite of the two steps is `ProbabilityTheory.stieltjesOfMeasurableRat` $f$, a function $\alpha \to$ `StieltjesFunction` that is defined for each measurable $f$. Its measurability is `ProbabilityTheory.measurable_stieltjesOfMeasurableRat`.

**Definition (Stieltjes repair of a rational family).** Let $f : \alpha \to \mathbb{Q} \to \mathbb{R}$ be measurable. For a Stieltjes point $a$, let $F(a, x) = \inf_{r > x,\, r \in \mathbb{Q}} f(a, r)$, and for the other points let $F(a, \cdot)$ be the distribution function of $\delta_0$. Then each $F(a, \cdot)$ is a distribution function, and $a \mapsto F(a, x)$ is measurable, because the set of Stieltjes points is measurable.

- `ProbabilityTheory.stieltjesOfMeasurableRat`: the family $F$ of the definition, as a map to `StieltjesFunction`. The theorem `ProbabilityTheory.measure_stieltjesOfMeasurableRat_Iic` says that the measure of the Stieltjes function gives the half line $(-\infty, x]$ the mass $F(a, x)$, and `ProbabilityTheory.measure_stieltjesOfMeasurableRat_univ` says that the measure is a probability measure.

#### From a conditional distribution function to a kernel

Let $\kappa$ be a finite kernel from $\alpha$ to $\beta \times \mathbb{R}$ and $\nu$ a kernel from $\alpha$ to $\beta$. The structure `ProbabilityTheory.IsCondKernelCDF` $f$ $\kappa$ $\nu$ says that $f : \alpha \times \beta \to$ `StieltjesFunction` is measurable, tends to $0$ and $1$ at the two ends, is integrable in $b$, and satisfies
$$\int_{s} f(a, b)(x) \, d\nu(a)(b) = \kappa(a)(s \times (-\infty, x])$$
for each measurable set $s$ and each real $x$. From such an $f$, the definition `ProbabilityTheory.IsCondKernelCDF.toKernel` builds a Markov kernel from $\alpha \times \beta$ to $\mathbb{R}$. Its value at $p$ is the measure of the Stieltjes function $f(p)$, so `ProbabilityTheory.IsCondKernelCDF.toKernel_Iic` gives the mass $f(p)(x)$ to the half line $(-\infty, x]$. The main theorem is `ProbabilityTheory.compProd_toKernel`: $\nu \otimes \mathrm{toKernel}(f) = \kappa$. Its proof extends the equation from the rectangles $s \times (-\infty, x]$ to all measurable sets with the $\pi$-$\lambda$ theorem.

The conditional distribution function of Section 2 is the first example. For a finite measure $\rho$ on $\alpha \times \mathbb{R}$, let $F(a, x)$ be the value of `ProbabilityTheory.condCDF` $\rho$ $a$ at $x$.

**Proposition.** For each real $x$ and each measurable $A \subseteq \alpha$, $\int_A F(a, x)\, \rho_\alpha(da) = \rho(A \times (-\infty, x])$, where $\rho_\alpha$ is the first marginal of $\rho$.

*Proof.* For rational $r$, $F(\cdot, r)$ is a.e. equal to the Radon-Nikodym derivative of $A \mapsto \rho(A \times (-\infty, r])$ with respect to $\rho_\alpha$, so the equation holds at $r$. Take rationals $r_n > x$ that decrease to $x$. Then $F(a, r_n)$ decreases to $F(a, x)$ by the right continuity, and $0 \le F \le 1$ with $\rho_\alpha$ finite. The dominated convergence theorem and the continuity from above of $\rho$ give the equation at $x$. $\square$

- `ProbabilityTheory.setLIntegral_condCDF`: the equation of the proposition, as `∫⁻ a in s, ENNReal.ofReal (condCDF ρ a x) ∂ρ.fst = ρ (s ×ˢ Iic x)`.

The structure `ProbabilityTheory.IsRatCondKernelCDF` is the rational version. It asks the integral equation only for rational $x$, and the Stieltjes properties only for $\nu(a)$-almost every $b$. These are the hypotheses that a construction with null sets can check. The theorem `ProbabilityTheory.isCondKernelCDF_stieltjesOfMeasurableRat` closes the gap: if $f$ has the rational property, then `ProbabilityTheory.stieltjesOfMeasurableRat` $f$ has the real property. The chain from a rational family to a kernel is thus complete.

#### The density of a kernel

The module `Mathlib.Probability.Kernel.Disintegration.Density` builds the rational family. Let $\kappa$ be a finite kernel from $\alpha$ to $\gamma \times \beta$ and $\nu$ a finite kernel from $\alpha$ to $\gamma$ with $\kappa_1 \le \nu$, where the $\sigma$-algebra of $\gamma$ is countably generated. **Definition (Density of a kernel).** Let $(\mathcal{P}_n)$ be the finite partitions of $\gamma$ below, and let $P_n(x)$ be the cell of $\mathcal{P}_n$ that contains $x$. The *density* of $\kappa$ with respect to $\nu$ is
$$\mathrm{density}(\kappa, \nu)(a, x, s) = \limsup_{n \to \infty} \frac{\kappa(a)(P_n(x) \times s)}{\nu(a)(P_n(x))},$$
with the value $0$ for a quotient with $\nu(a)(P_n(x)) = 0$.

**Proposition.** If $\kappa_1 \le \nu$, then $\int_A \mathrm{density}(\kappa, \nu)(a, x, s)\, \nu(a)(dx) = \kappa(a)(A \times s)$ for all measurable $A$ and $s$.

*Proof idea.* For fixed $a$ and $s$, the quotients form a martingale for $\nu(a)$, with values in $[0, 1]$, so they converge a.s. and in $L^1$ by Chapter 7, and the limit superior is the limit a.s. For a cell $A$ of $\mathcal{P}_m$ and $n \ge m$, the integral of the quotient at level $n$ over $A$ is $\kappa(a)(A \times s)$, and the $L^1$ convergence passes this to the limit. The cells of all $\mathcal{P}_m$ form a $\pi$-system that generates the $\sigma$-algebra of $\gamma$, so the $\pi$-$\lambda$ theorem gives all $A$. $\square$

- `ProbabilityTheory.Kernel.density`: the density of the definition.
- `ProbabilityTheory.Kernel.setIntegral_density`: the integral formula of the proposition.

**Proposition.** For each measurable $s \subseteq \beta$, the map $(a, x) \mapsto \mathrm{density}(\kappa, \nu)(a, x, s)$ is measurable on $\alpha \times \gamma$.

*Proof.* At level $n$, the quotient is a finite sum over the cells $P$ of $\mathcal{P}_n$ of the function $\mathbf{1}_P(x)\, \kappa(a)(P \times s) / \nu(a)(P)$. Each term is measurable in $(a, x)$, because $a \mapsto \kappa(a)(P \times s)$ and $a \mapsto \nu(a)(P)$ are measurable. A limit superior of a sequence of measurable functions is measurable. $\square$

- `ProbabilityTheory.Kernel.measurable_density`: the joint measurability of the proposition, for a countably generated $\gamma$.

The function `ProbabilityTheory.Kernel.density` $\kappa$ $\nu$ $a$ $x$ $s$ is a real number in $[0, 1]$, by `ProbabilityTheory.Kernel.density_nonneg` and `ProbabilityTheory.Kernel.density_le_one`. The main theorem is `ProbabilityTheory.Kernel.setIntegral_density`:
$$\int_{A} \mathrm{density}(\kappa, \nu)(a, x, s) \, d\nu(a)(x) = \kappa(a)(A \times s)$$
for measurable sets $A$ and $s$. The function is measurable in the pair $(a, x)$, by `ProbabilityTheory.Kernel.measurable_density`. This joint measurability is the point of the construction: the Radon-Nikodym theorem for one measure gives the density for each $a$, but with no control in $a$.

The construction uses a filtration from Section 1 of Chapter 7. Since $\gamma$ is countably generated, there is a sequence of finite partitions of $\gamma$, each finer than the one before, that generates the $\sigma$-algebra. The function `ProbabilityTheory.Kernel.densityProcess` at level $n$ is the ratio $\kappa(a)(P \times s) / \nu(a)(P)$, where $P$ is the cell of the $n$-th partition that contains $x$. It is a simple function of $x$, and it is clearly measurable in $(a, x)$. The theorem `ProbabilityTheory.Kernel.martingale_densityProcess` says that it is a martingale for $\nu(a)$ and this filtration. It is bounded by $1$, so the martingale convergence theorem of Chapter 7 gives a limit, by `ProbabilityTheory.Kernel.tendsto_densityProcess_limitProcess`. The density is this limit, and `ProbabilityTheory.Kernel.density_ae_eq_limitProcess` connects the two.

The density has two applications. With $\beta = \mathbb{R}$ and the sets $s = (-\infty, q]$ for rational $q$, it gives a family that has the property `ProbabilityTheory.IsRatCondKernelCDF`, and the disintegration of Section 2 follows. With $\beta$ a point, it gives a jointly measurable density of $\kappa$ with respect to $\nu$, and Section 5 uses it to build the Radon-Nikodym derivative of kernels.

#### The countable case

If the parameter space is countable, the disintegration of a kernel needs no density. Let $\alpha$ be countable, let $\kappa$ be a finite kernel from $\alpha$ to $\beta \times \Omega$, and let $\eta_a$ be a conditional kernel of the measure $\kappa(a)$ for each $a$.

**Definition (Conditional kernel for a countable parameter space).** Assume that $\eta_a = \eta_b$ when $a$ is in the measurable atom of $b$, the intersection of the measurable sets that contain $b$. The kernel from $\alpha \times \beta$ to $\Omega$ is $(a, b) \mapsto \eta_a(b)$. It is measurable, because in a countable space each measurable atom is a measurable set, and the map is constant in $a$ on each atom. It is a conditional kernel of $\kappa$, because the equation $\kappa(a) = \kappa_1(a) \otimes \eta_a$ holds at each $a$.

- `ProbabilityTheory.Kernel.condKernelCountable`: the kernel of the definition, from a family `κCond : α → Kernel β Ω` and a proof that it is constant on the measurable atoms. For a countable source, `ProbabilityTheory.Kernel.condKernel` is this kernel with the family `fun a ↦ (κ a).condKernel`.

#### Common errors

1. A `ProbabilityTheory.IsRatStieltjesPoint` asks for right continuity on $\mathbb{Q}$ in the form $\inf_{r > t} f(a, r) = f(a, t)$. Monotonicity and the limits at the two ends are not enough, and a proof that omits this field fails.
2. The function `ProbabilityTheory.stieltjesOfMeasurableRat` $f$ is equal to $f$ only at the Stieltjes points. At the other points it is the default function, so a lemma that evaluates it needs the hypothesis that the point is a Stieltjes point, or an almost everywhere statement.
3. The density `ProbabilityTheory.Kernel.density` needs the hypothesis $\kappa_1 \le \nu$ for most of its lemmas. Without it the values need not lie in $[0, 1]$ and the integral formula fails. The kernel $\nu = \kappa_1$ always satisfies it.

### Exercises

1. (A) Show that `ProbabilityTheory.defaultRatCDF` is monotone, tends to $0$ at $-\infty$ and to $1$ at $+\infty$, and satisfies the rational right continuity.
2. (A) Let $f : \mathbb{Q} \to \mathbb{R}$ be monotone and $F(x) = \inf_{r > x} f(r)$. Show that $F$ is monotone and right continuous on $\mathbb{R}$.
3. (B) Show that the set of Stieltjes points of a measurable $f : \alpha \to \mathbb{Q} \to \mathbb{R}$ is measurable. Use only countable operations on the values $f(a, q)$.
4. (B) Let $\gamma = [0, 1)$ with the dyadic partitions. Compute the density process of $\kappa$ with respect to $\nu$ when $\kappa(a) = \nu(a) \otimes \mu$ for a fixed probability measure $\mu$, and show that the density is $\mu(s)$.
5. (B) Prove that the density process is a martingale: the integral of the level $n + 1$ function over a cell of level $n$ is the integral of the level $n$ function.
6. (C) Let $\kappa$ be a Markov kernel from $\alpha$ to $\beta \times \mathbb{R}$. Combine the density with $s = (-\infty, q]$ and the theorem `ProbabilityTheory.isCondKernelCDF_stieltjesOfMeasurableRat` to build a kernel $\eta$ with $\kappa = \kappa_1 \otimes \eta$. Find the place where the countable generation of $\beta$ is used.

### Reference

<?reference?>
