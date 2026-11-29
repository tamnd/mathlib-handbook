---
title: Kernels with density and Radon-Nikodym derivatives of kernels
kind: api
modules:
  - Mathlib.Probability.Kernel.WithDensity
  - Mathlib.Probability.Kernel.Composition.WithDensity
  - Mathlib.Probability.Kernel.RadonNikodym
  - Mathlib.Probability.Kernel.Composition.RadonNikodym
  - Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
explains:
  E2: [ProbabilityTheory.Kernel.withDensity, ProbabilityTheory.Kernel.withDensity_apply, ProbabilityTheory.Kernel.rnDeriv, ProbabilityTheory.Kernel.singularPart, ProbabilityTheory.Kernel.rnDeriv_add_singularPart, ProbabilityTheory.Kernel.mutuallySingular_singularPart, ProbabilityTheory.Kernel.singularPart_eq_zero_iff_absolutelyContinuous, ProbabilityTheory.rnDeriv_measure_compProd, MeasureTheory.Measure.absolutelyContinuous_compProd_iff', ProbabilityTheory.Kernel.measurableSet_absolutelyContinuous, ProbabilityTheory.Kernel.measurableSet_mutuallySingular, ProbabilityTheory.rnDeriv_measure_compProd_left, ProbabilityTheory.rnDeriv_measure_compProd_right, ProbabilityTheory.rnDeriv_compProd]
  E1: auto
lower:
  ProbabilityTheory.Kernel.rnDeriv: "The measurable choice of the Radon-Nikodym derivatives of the measures of a kernel, a construction for the proofs of the library."
  ProbabilityTheory.Kernel.singularPart: "The singular part that goes with Kernel.rnDeriv, a companion of the construction."
  ProbabilityTheory.Kernel.rnDeriv_add_singularPart: "The Lebesgue decomposition for each point of the source, with a short proof from the construction."
  ProbabilityTheory.Kernel.mutuallySingular_singularPart: "The singular part is singular, a direct consequence of the construction."
  ProbabilityTheory.rnDeriv_measure_compProd: "The chain rule for derivatives of composition-products, a tool for the chain rule of divergences."
  ProbabilityTheory.Kernel.measurableSet_absolutelyContinuous: "A measurability fact with a short proof from the singular part."
  ProbabilityTheory.Kernel.measurableSet_mutuallySingular: "A measurability fact with a short proof from the absolutely continuous part."
  ProbabilityTheory.rnDeriv_measure_compProd_left: "The case of the chain rule where only the measure changes, a tool for divergences."
  ProbabilityTheory.rnDeriv_measure_compProd_right: "The case of the chain rule where only the kernel changes, a tool for divergences."
  ProbabilityTheory.rnDeriv_compProd: "A variant of the chain rule that factors through the measure with the same first marginal."
families: []
requires: [V18, V20.C01, V20.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Kernels with density and Radon-Nikodym derivatives of kernels

### Overview

A measure $\mu$ with a density $f$ is the measure $f \cdot \mu$ with $(f \cdot \mu)(B) = \int_B f \, d\mu$. The theorem of Radon and Nikodym goes in the other direction. Each $\sigma$-finite measure $\mu$ splits as $\mu = f \cdot \nu + \mu_s$, where $f$ is the Radon-Nikodym derivative $d\mu / d\nu$ and $\mu_s$ is singular with respect to $\nu$. This section describes the same two constructions for kernels.

For kernels, the density is a function $f(a, b)$ of two variables. The kernel $f \cdot \kappa$ sends $a$ to the measure $f(a, \cdot) \cdot \kappa(a)$. The construction is direct, and the only work is to show that the result is again a kernel, that is, measurable in $a$.

The Radon-Nikodym derivative of a kernel is harder. For each $a$, the measure $\kappa(a)$ has a derivative $d\kappa(a)/d\eta(a)$, but the theorem for measures gives this function only up to a null set, and with no control in $a$. A choice for each $a$ separately need not be measurable in the pair $(a, b)$. Mathlib solves this with a martingale argument. It builds a jointly measurable function $\mathrm{rnDeriv}(\kappa, \eta)$ such that, for each $a$,
$$\kappa(a) = \mathrm{rnDeriv}(\kappa, \eta)(a, \cdot) \cdot \eta(a) + \mathrm{singularPart}(\kappa, \eta)(a),$$
and the second term is singular with respect to $\eta(a)$. The construction needs a countability hypothesis: the space $\alpha$ is countable, or the $\sigma$-algebra of the target $\gamma$ is countably generated.

The last two modules connect these objects with the composition-product of Section 1. The derivative of $\mu \otimes \kappa$ with respect to $\nu \otimes \eta$ is the product of the derivative of $\mu$ with respect to $\nu$ and the derivative of $\kappa$ with respect to $\eta$. This chain rule is the basis of the chain rule for the Kullback-Leibler divergence and for other $f$-divergences.

### The library around it

#### Kernels with density

The kernel `ProbabilityTheory.Kernel.withDensity` $\kappa$ $f$ takes a kernel $\kappa$ from $\alpha$ to $\beta$ and a function $f : \alpha \to \beta \to [0, \infty]$. It is defined when $\kappa$ is s-finite and $f$ is measurable as a function of the pair, and it is $0$ otherwise. The theorem `ProbabilityTheory.Kernel.withDensity_apply` computes its value: $(f \cdot \kappa)(a)$ is the measure `MeasureTheory.Measure.withDensity` of $\kappa(a)$ and $f(a, \cdot)$. The theorems `ProbabilityTheory.Kernel.lintegral_withDensity` and `ProbabilityTheory.Kernel.integral_withDensity` give the integrals: $\int g \, d(f \cdot \kappa)(a) = \int f(a, b) g(b) \, d\kappa(a)(b)$.

The result is finite when the density is bounded, by `ProbabilityTheory.Kernel.isFiniteKernel_withDensity_of_bounded`. A kernel with an unbounded density can fail to be finite even when $\kappa$ is a Markov kernel. The result is s-finite when the density takes only finite values, by `ProbabilityTheory.Kernel.IsSFiniteKernel.withDensity`, and an instance covers densities with values in $[0, \infty)$. The proof writes the density as a countable sum of bounded functions and uses `ProbabilityTheory.Kernel.withDensity_tsum`, which says that the construction commutes with countable sums. The construction is also additive in the density, by `ProbabilityTheory.Kernel.withDensity_add_left`, and `ProbabilityTheory.Kernel.withDensity_one` gives $1 \cdot \kappa = \kappa$.

The module `Mathlib.Probability.Kernel.Composition.WithDensity` relates the density with the composition-product. The theorems `ProbabilityTheory.Kernel.compProd_withDensity` and `MeasureTheory.Measure.compProd_withDensity` say that a density on the second kernel becomes a density on the product: $\mu \otimes (f \cdot \kappa) = f \cdot (\mu \otimes \kappa)$. The theorems `MeasureTheory.Measure.withDensity_comp` and `ProbabilityTheory.Kernel.withDensity_comp_left` treat the composition in the same way.

#### The Radon-Nikodym derivative of a kernel

The module `Mathlib.Probability.Kernel.RadonNikodym` defines `ProbabilityTheory.Kernel.rnDeriv` $\kappa$ $\eta$ and `ProbabilityTheory.Kernel.singularPart` $\kappa$ $\eta$ for two finite kernels from $\alpha$ to $\gamma$. The hypothesis is `MeasurableSpace.CountableOrCountablyGenerated` $\alpha$ $\gamma$, which holds when $\alpha$ is countable or when the $\sigma$-algebra of $\gamma$ is countably generated, for example on a standard Borel space.

**Definition (Radon-Nikodym derivative of a kernel).** Let $\kappa$ and $\eta$ be finite kernels from $\alpha$ to $\gamma$, and let $g : \alpha \times \gamma \to [0, 1]$ be measurable with $\kappa(a) = g(a, \cdot)\, (\kappa + \eta)(a)$ for each $a$. Let $S_a = \{x : g(a, x) \ge 1\}$. The *Radon-Nikodym derivative* of $\kappa$ with respect to $\eta$ is $\mathrm{rnDeriv}(\kappa, \eta) = g / (1 - g)$, with the value $\infty$ where $g = 1$, and the *singular part* is the kernel $\mathrm{singularPart}(\kappa, \eta)(a)(B) = \kappa(a)(B \cap S_a)$.

The construction uses the density of Section 6 with respect to the sum $\kappa + \eta$. The density $g$ of $\kappa$ with respect to $\kappa + \eta$ takes values in $[0, 1]$. Then $\mathrm{rnDeriv}(\kappa, \eta) = g / (1 - g)$, and the singular part is the part of $\kappa$ that lives on the set where $g = 1$. The function is measurable in the pair by `ProbabilityTheory.Kernel.measurable_rnDeriv`.

The main theorem is the decomposition `ProbabilityTheory.Kernel.rnDeriv_add_singularPart`:
$$\eta.\mathrm{withDensity}(\mathrm{rnDeriv}(\kappa, \eta)) + \mathrm{singularPart}(\kappa, \eta) = \kappa.$$
The theorem `ProbabilityTheory.Kernel.mutuallySingular_singularPart` says that $\mathrm{singularPart}(\kappa, \eta)(a)$ and $\eta(a)$ are mutually singular for each $a$. So the decomposition is the Lebesgue decomposition of each measure $\kappa(a)$, but with a choice that is measurable in $a$.

**Theorem (Lebesgue decomposition of kernels).** In the definition above, $\kappa = \mathrm{rnDeriv}(\kappa, \eta) \cdot \eta + \mathrm{singularPart}(\kappa, \eta)$, and $\mathrm{singularPart}(\kappa, \eta)(a)$ and $\eta(a)$ are mutually singular for each $a$.

*Proof.* Fix $a$ and write $S = S_a$. Since $g \le 1$, $g = 1$ on $S$, and $\kappa(a)(S) = \int_S g\, d(\kappa + \eta)(a) = \kappa(a)(S) + \eta(a)(S)$, so $\eta(a)(S) = 0$. The singular part lives on $S$, so it is singular with respect to $\eta(a)$, and the measure $\mathrm{rnDeriv}(\kappa, \eta)(a, \cdot)\, \eta(a)$ gives $S$ the value $0$. On $S^c$, the equation $\kappa(a) = g\, (\kappa(a) + \eta(a))$ gives $(1 - g)\, \kappa(a) = g\, \eta(a)$, and $1 - g > 0$, so $\kappa(a)$ is $\frac{g}{1 - g}\, \eta(a)$ on $S^c$. Add the parts on $S$ and on $S^c$. $\square$

- `ProbabilityTheory.Kernel.rnDeriv`: the function $g / (1 - g)$, jointly measurable.
- `ProbabilityTheory.Kernel.singularPart`: the kernel of the singular parts.
- `ProbabilityTheory.Kernel.rnDeriv_add_singularPart`: the decomposition of the theorem.
- `ProbabilityTheory.Kernel.mutuallySingular_singularPart`: the singular part at $a$ is singular with respect to $\eta(a)$. The theorem `ProbabilityTheory.Kernel.rnDeriv_eq_rnDeriv_measure` says that $\mathrm{rnDeriv}(\kappa, \eta)(a, \cdot)$ is equal $\eta(a)$-almost everywhere to the derivative `MeasureTheory.Measure.rnDeriv` of the two measures. So each lemma about the derivative of measures transfers to kernels, one point $a$ at a time.

Two theorems characterize the extreme cases. The theorem `ProbabilityTheory.Kernel.singularPart_eq_zero_iff_absolutelyContinuous` says that the singular part at $a$ is $0$ if and only if $\kappa(a) \ll \eta(a)$. The theorem `ProbabilityTheory.Kernel.withDensity_rnDeriv_eq_zero_iff_mutuallySingular` says that the absolutely continuous part at $a$ is $0$ if and only if $\kappa(a)$ and $\eta(a)$ are mutually singular. The sets of $a$ where these properties hold are measurable. This is not obvious, and it needs the joint measurability of the derivative.

**Proposition.** Under the countability hypothesis, the set $\{a : \kappa(a) \ll \eta(a)\}$ is measurable.

*Proof.* A finite measure is $0$ if and only if its total mass is $0$. So $\kappa(a) \ll \eta(a)$ if and only if $\mathrm{singularPart}(\kappa, \eta)(a)(\gamma) = 0$. The singular part is a kernel, so $a \mapsto \mathrm{singularPart}(\kappa, \eta)(a)(\gamma)$ is measurable. $\square$

**Proposition.** Under the countability hypothesis, the set of the points $a$ such that $\kappa(a)$ and $\eta(a)$ are mutually singular is measurable.

*Proof.* The two measures are mutually singular if and only if $\int \mathrm{rnDeriv}(\kappa, \eta)(a, x)\, \eta(a)(dx) = 0$. The derivative is jointly measurable, so this integral is a measurable function of $a$ (Section 4). $\square$

- `ProbabilityTheory.Kernel.measurableSet_absolutelyContinuous`: the set `{a | κ a ≪ η a}` is measurable.
- `ProbabilityTheory.Kernel.measurableSet_mutuallySingular`: the set `{a | (κ a).MutuallySingular (η a)}` is measurable.

#### Derivatives of composition-products

The module `Mathlib.Probability.Kernel.Composition.RadonNikodym` proves the chain rule.

**Proposition (Chain rule).** Let $\mu$ and $\nu$ be finite measures on $\alpha$ and let $\kappa$ and $\eta$ be finite kernels from $\alpha$ to $\beta$, with the countability hypothesis above. Then
$$\frac{d(\mu \otimes \kappa)}{d(\nu \otimes \eta)}(a, b) = \frac{d\mu}{d\nu}(a) \, \frac{d\kappa}{d\eta}(a, b)$$
for $(\nu \otimes \eta)$-almost every $(a, b)$.

*Proof idea.* Decompose $\mu$ with respect to $\nu$ and $\kappa$ with respect to $\eta$, and expand $\mu \otimes \kappa$. The term $\frac{d\mu}{d\nu} \frac{d\kappa}{d\eta} \cdot (\nu \otimes \eta)$ is absolutely continuous. The other terms live on $A \times \beta$ with $\nu(A) = 0$ or on $\{(a, b) : b \in S_a\}$, a $(\nu \otimes \eta)$-null set, so they are singular. The uniqueness of the Lebesgue decomposition (Volume 18) gives the claim. $\square$

- `ProbabilityTheory.rnDeriv_measure_compProd`: the chain rule above, a.e. for $\nu \otimes \eta$.

Three special cases have short proofs.

**Proposition.** Let $\mu$ and $\nu$ be finite measures on $\alpha$ and $\kappa$ a finite kernel. Then $\frac{d(\mu \otimes \kappa)}{d(\nu \otimes \kappa)}(a, b) = \frac{d\mu}{d\nu}(a)$ for $(\nu \otimes \kappa)$-almost every $(a, b)$.

*Proof.* Write $\mu = f \cdot \nu + \mu_s$ with $\mu_s$ concentrated on a set $A$ with $\nu(A) = 0$. Then $\mu \otimes \kappa = f(a) \cdot (\nu \otimes \kappa) + \mu_s \otimes \kappa$. The second term lives on $A \times \beta$, a $(\nu \otimes \kappa)$-null set, so the uniqueness of the Lebesgue decomposition gives the claim. $\square$

**Proposition.** Let $\mu$ be a finite measure and $\kappa$, $\eta$ finite kernels, with the countability hypothesis. Then $\frac{d(\mu \otimes \kappa)}{d(\mu \otimes \eta)}(a, b) = \mathrm{rnDeriv}(\kappa, \eta)(a, b)$ for $(\mu \otimes \eta)$-almost every $(a, b)$.

*Proof.* By the Lebesgue decomposition of kernels, $\mu \otimes \kappa = \mathrm{rnDeriv}(\kappa, \eta) \cdot (\mu \otimes \eta) + \mu \otimes \mathrm{singularPart}(\kappa, \eta)$. The second term lives on $\{(a, b) : b \in S_a\}$, and this set is $(\mu \otimes \eta)$-null because $\eta(a)(S_a) = 0$ for each $a$. The uniqueness of the Lebesgue decomposition gives the claim. $\square$

**Proposition.** Let $\mu$ and $\nu$ be finite measures, $\kappa$ and $\eta$ finite kernels, and assume $\mu \otimes \kappa \ll \mu \otimes \eta$. Then for $(\nu \otimes \eta)$-almost every $(a, b)$,
$$\frac{d(\mu \otimes \kappa)}{d(\nu \otimes \eta)}(a, b) = \frac{d\mu}{d\nu}(a) \, \frac{d(\mu \otimes \kappa)}{d(\mu \otimes \eta)}(a, b).$$

*Proof.* The chain rule for derivatives of measures (Volume 18), with $\mu \otimes \kappa \ll \mu \otimes \eta$, gives the product of $\frac{d(\mu \otimes \kappa)}{d(\mu \otimes \eta)}$ and $\frac{d(\mu \otimes \eta)}{d(\nu \otimes \eta)}$. The first proposition, with $\eta$ in place of $\kappa$, identifies the second factor with $\frac{d\mu}{d\nu}(a)$. $\square$

- `ProbabilityTheory.rnDeriv_measure_compProd_left`: the first case, with no countability hypothesis.
- `ProbabilityTheory.rnDeriv_measure_compProd_right`: the second case, with `κ.rnDeriv η p.1 p.2`.
- `ProbabilityTheory.rnDeriv_compProd`: the third case, under the hypothesis `μ ⊗ₘ κ ≪ μ ⊗ₘ η`.

The module `Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous` gives the criterion for absolute continuity. The theorem `MeasureTheory.Measure.absolutelyContinuous_compProd_iff'` says that $\mu \otimes \kappa \ll \nu \otimes \eta$ if and only if $\mu \ll \nu$ and $\kappa(a) \ll \eta(a)$ for $\mu$-almost every $a$. The theorem `MeasureTheory.Measure.absolutelyContinuous_compProd_right_iff` is the case $\mu = \nu$. The theorem `MeasureTheory.Measure.mutuallySingular_compProd_right_iff` gives the criterion for mutual singularity, and `MeasureTheory.Measure.AbsolutelyContinuous.kernel_of_compProd` extracts the condition on the kernels.

#### Common errors

1. The kernel `ProbabilityTheory.Kernel.withDensity` is $0$ when the density is not measurable as a function of the pair. A proof that unfolds it must give the measurability, and a function that is measurable in $b$ for each fixed $a$ is not enough.
2. The derivative `ProbabilityTheory.Kernel.rnDeriv` needs the instance `MeasurableSpace.CountableOrCountablyGenerated`. On a general target space no jointly measurable choice need exist, and the lemmas do not apply.
3. The equality of `ProbabilityTheory.Kernel.rnDeriv` with the derivative of measures holds only almost everywhere for each $a$. A rewrite inside an integral needs the almost everywhere form, and not an equality of functions.

### Exercises

1. (A) Show that $\kappa.\mathrm{withDensity}(1) = \kappa$ for an s-finite kernel $\kappa$, and that the density $f + g$ gives the sum of the two kernels with density.
2. (A) Let $\kappa$ be a Markov kernel and $f$ a measurable density bounded by $C$. Show that $(f \cdot \kappa)(a)(\beta) \le C$ for each $a$.
3. (B) Show that $\mathrm{singularPart}(\kappa, \eta) = 0$ when $\kappa(a) \ll \eta(a)$ for all $a$, and deduce that $\kappa = \eta.\mathrm{withDensity}(\mathrm{rnDeriv}(\kappa, \eta))$ in this case.
4. (B) Let $\alpha$ be countable. Show directly that a choice of $d\kappa(a)/d\eta(a)$ for each $a$ gives a jointly measurable function. Explain why the argument fails for an uncountable $\alpha$.
5. (B) Prove the chain rule $d(\mu \otimes \kappa)/d(\nu \otimes \eta) = (d\mu/d\nu)(d\kappa/d\eta)$ when $\mu \ll \nu$ and $\kappa(a) \ll \eta(a)$ for all $a$, with the integral formula for the composition-product.
6. (C) Deduce from the chain rule that the Kullback-Leibler divergence satisfies $\mathrm{KL}(\mu \otimes \kappa \parallel \nu \otimes \eta) = \mathrm{KL}(\mu \parallel \nu) + \int \mathrm{KL}(\kappa(a) \parallel \eta(a)) \, d\mu(a)$ when all the divergences are finite.

### Reference

<?reference?>
