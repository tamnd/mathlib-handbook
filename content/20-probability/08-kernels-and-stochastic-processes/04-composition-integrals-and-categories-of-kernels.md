---
title: Composition, integrals and categories of kernels
kind: api
modules:
  - Mathlib.Probability.Kernel.Composition.CompNotation
  - Mathlib.Probability.Kernel.Composition.MeasureComp
  - Mathlib.Probability.Kernel.Composition.Lemmas
  - Mathlib.Probability.Kernel.Composition.IntegralCompProd
  - Mathlib.Probability.Kernel.Integral
  - Mathlib.Probability.Kernel.SetIntegral
  - Mathlib.Probability.Kernel.MeasurableIntegral
  - Mathlib.Probability.Kernel.MeasurableLIntegral
  - Mathlib.Probability.Kernel.CompProdEqIff
  - Mathlib.Probability.Kernel.Composition.ParallelComp
  - Mathlib.Probability.Kernel.Composition.KernelLemmas
  - Mathlib.Probability.Kernel.Deterministic
  - Mathlib.Probability.Kernel.Representation
  - Mathlib.Probability.Kernel.Category.SFinKer
  - Mathlib.Probability.Kernel.Category.Stoch
explains:
  E2: [MeasureTheory.Measure.comp_assoc, MeasureTheory.Measure.compProd_eq_comp_prod, ProbabilityTheory.integral_compProd, ProbabilityTheory.Kernel.compProd_eq_iff, ProbabilityTheory.Kernel.parallelComp, ProbabilityTheory.Kernel.parallelComp_apply, ProbabilityTheory.IsDeterministic, ProbabilityTheory.Kernel.isDeterministic_iff_isZeroOneMeasure, ProbabilityTheory.Kernel.exists_measurable_map_eq_unitInterval, SFinKer, ProbabilityTheory.Kernel.IsDeterministic.exists_eq_deterministic, StochHom, Stoch, ProbabilityTheory.Kernel.comp_parallelComp_comp_copy]
  E1: auto
lower:
  SFinKer: "the category of s-finite kernels, a repackaging of Kernel.comp and Kernel.id in the language of category theory"
  ProbabilityTheory.integral_compProd: "The Bochner integral form of the iterated integral formula of Section 1, a tool for computations."
  ProbabilityTheory.Kernel.isDeterministic_iff_isZeroOneMeasure: "A characterization of the deterministic kernels with a short proof on rectangles."
  ProbabilityTheory.Kernel.exists_measurable_map_eq_unitInterval: "A representation result with a parameter, proved with quantile functions as for one measure."
  ProbabilityTheory.Kernel.IsDeterministic.exists_eq_deterministic: "A deterministic kernel is a Dirac kernel, a short consequence of the zero-one characterization."
  StochHom: "The property of a morphism of SFinKer to be a Markov kernel, a technical step for the definition of Stoch."
  Stoch: "The category of Markov kernels, a repackaging of the kernels of Section 1 in the language of category theory."
  ProbabilityTheory.Kernel.comp_parallelComp_comp_copy: "The positivity equation of Stoch, a computation on rectangles with the zero-one characterization."
families: []
requires: [V18, V20.C01, V20.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Composition, integrals and categories of kernels

### Overview

Section 1 defined kernels, their composition $\eta \circ \kappa$ and their composition-product $\kappa \otimes \eta$. This section collects the rest of the toolkit. It has five parts: the composition of a measure with a kernel, the integral against a composition-product, the measurability of integrals that depend on a parameter, the parallel composition of two kernels, and the deterministic kernels. The section ends with the two categories that Mathlib builds from kernels.

The composition of a measure $\mu$ on $\alpha$ with a kernel $\kappa$ from $\alpha$ to $\beta$ is the measure
$$(\kappa \circ \mu)(B) = \int \kappa(a)(B) \, d\mu(a).$$
If $\mu$ is the law of $X$ and $\kappa$ is the conditional law of $Y$ given $X$, then $\kappa \circ \mu$ is the law of $Y$. The composition-product $\mu \otimes \kappa$ is the joint law of $(X, Y)$, and the integral of $f$ against it is the iterated integral $\int \int f(a, b) \, d\kappa(a)(b) \, d\mu(a)$. This is the theorem of Fubini for kernels, and most proofs about kernels reduce to it.

A kernel is deterministic when it carries no randomness: each measure $\kappa(a)$ takes only the values $0$ and $1$. The Dirac kernel $a \mapsto \delta_{f(a)}$ of a measurable map is the basic example. In the other direction, each Markov kernel with values in a standard Borel space is the image of the uniform measure on $[0, 1]$ under a measurable map. So all the randomness of a kernel can be moved into one uniform variable.

### The library around it

#### The composition of a measure and a kernel

The notation `κ ∘ₘ μ` of `Mathlib.Probability.Kernel.Composition.CompNotation` stands for `MeasureTheory.Measure.bind` $\mu$ $\kappa$. The module defines no new operation. Its lemmas `MeasureTheory.Measure.comp_apply_univ`, `MeasureTheory.Measure.deterministic_comp_eq_map` and `MeasureTheory.Measure.const_comp` give the total mass, the composition with a Dirac kernel, which is the image measure, and the composition with a constant kernel.

The module `Mathlib.Probability.Kernel.Composition.MeasureComp` proves the algebra of the composition. The law `MeasureTheory.Measure.comp_assoc` is the associativity $\eta \circ (\kappa \circ \mu) = (\eta \circ \kappa) \circ \mu$. The composition is additive in both arguments and commutes with scalars. The theorem `MeasureTheory.Measure.ae_comp_iff` says that a property holds almost everywhere for $\kappa \circ \mu$ if and only if it holds $\kappa(a)$-almost everywhere for $\mu$-almost every $a$. The theorem `MeasureTheory.Measure.compProd_eq_comp_prod` writes the composition-product as a composition: $\mu \otimes \kappa = (\mathrm{id} \times \kappa) \circ \mu$. The lemmas `MeasureTheory.Measure.AbsolutelyContinuous.comp` and its two one sided forms show that the composition preserves absolute continuity.

#### Integrals against a composition-product

The module `Mathlib.Probability.Kernel.Composition.IntegralCompProd` proves the theorem of Fubini for kernels. The criterion `ProbabilityTheory.integrable_compProd_iff` says that $f$ is integrable for $(\kappa \otimes \eta)(a)$ if and only if $f(b, \cdot)$ is integrable for $\eta(a, b)$ for almost every $b$ and the integral of its norm is integrable. The formula is `ProbabilityTheory.integral_compProd`:
$$\int f \, d(\kappa \otimes \eta)(a) = \int \int f(b, c) \, d\eta(a, b)(c) \, d\kappa(a)(b).$$
**Proposition.** Let $\kappa$ and $\eta$ be s-finite and let $f$ be integrable for $(\kappa \otimes \eta)(a)$. Then $\int f\, d(\kappa \otimes \eta)(a) = \int \int f(b, c)\, \eta(a, b)(dc)\, \kappa(a)(db)$.

*Proof idea.* For $f \ge 0$ this is the formula for lower integrals of Section 1. For a real $f$, apply it to $f^+$ and $f^-$, which have finite integrals. For $f$ with values in a Banach space, approximate $f$ by simple functions, as in the theorem of Fubini of Volume 18. $\square$

The same module proves the version for the composition $\eta \circ \kappa$, the set integral versions, and the forms for a measure, such as `MeasureTheory.Measure.integral_compProd`. The module `Mathlib.Probability.Kernel.Integral` computes the integral against the simple kernels: `ProbabilityTheory.Kernel.integral_deterministic` gives $\int g \, d\delta_{f(a)} = g(f(a))$, and there are lemmas for the constant, restricted and piecewise kernels. The single lemma of `Mathlib.Probability.Kernel.SetIntegral` is `ProbabilityTheory.Kernel.integral_integral_indicator`.

#### Measurability of integrals with a parameter

A composition needs $a \mapsto \int f(a, b) \, d\kappa(a)(b)$ to be measurable. The module `Mathlib.Probability.Kernel.MeasurableLIntegral` proves it for the lower integral of a measurable function with values in $[0, \infty]$, in `Measurable.lintegral_kernel_prod_right` and its variants, and `ProbabilityTheory.Kernel.measurable_kernel_prodMk_left` is the case of an indicator. The module `Mathlib.Probability.Kernel.MeasurableIntegral` proves strong measurability for the Bochner integral, in `MeasureTheory.StronglyMeasurable.integral_kernel_prod_right` and its variants, and shows that the set of parameters where the function is integrable is measurable.

#### Equality almost everywhere

The theorem `ProbabilityTheory.Kernel.compProd_eq_iff` says that $\mu \otimes \kappa = \mu \otimes \eta$ if and only if $\kappa = \eta$ for $\mu$-almost every point, for finite kernels and a finite measure. It needs $\alpha$ countable or the $\sigma$-algebra of $\beta$ countably generated. This is the uniqueness statement behind the disintegration of Section 2: a conditional kernel is unique up to a null set.

#### Parallel composition

The kernel `ProbabilityTheory.Kernel.parallelComp` $\kappa$ $\eta$, with the notation `κ ∥ₖ η`, runs two kernels side by side. It goes from $\alpha \times \gamma$ to $\beta \times \delta$, and `ProbabilityTheory.Kernel.parallelComp_apply` gives $(\kappa \parallel \eta)(a, c) = \kappa(a) \times \eta(c)$. The definition needs s-finite kernels, and it takes the value $0$ otherwise. The module `Mathlib.Probability.Kernel.Composition.KernelLemmas` proves the interchange law `ProbabilityTheory.Kernel.parallelComp_comp_parallelComp`, $(\eta_1 \parallel \eta_2) \circ (\kappa_1 \parallel \kappa_2) = (\eta_1 \circ \kappa_1) \parallel (\eta_2 \circ \kappa_2)$, and the symmetry `ProbabilityTheory.Kernel.swap_parallelComp`. With the copy kernel $a \mapsto \delta_{(a, a)}$, the module `Mathlib.Probability.Kernel.Composition.Lemmas` writes a composition-product as a copy followed by a parallel composition, in `MeasureTheory.Measure.compProd_eq_parallelComp_comp_copy_comp`.

#### Deterministic kernels and representation

The class `ProbabilityTheory.IsDeterministic` $\kappa$ says that copying the input and then applying $\kappa$ to both copies gives the same result as applying $\kappa$ and then copying the output. This is the definition of a deterministic map in a Markov category. The theorem `ProbabilityTheory.Kernel.isDeterministic_iff_isZeroOneMeasure` connects it with the measure theoretic notion: a finite kernel is deterministic if and only if each $\kappa(a)$ takes only the values $0$ and $1$. On a standard Borel space, `ProbabilityTheory.Kernel.IsDeterministic.exists_eq_deterministic` says that a deterministic Markov kernel is the Dirac kernel of a measurable map. The Dirac kernels, the identity, the copy, the discard and the swap kernels are deterministic by instances.

**Proposition.** A finite kernel $\kappa$ is deterministic if and only if $\kappa(a)(B) \in \{0, 1\}$ for each $a$ and each measurable $B$.

*Proof.* At $a$, the two sides of the copy condition are $\kappa(a) \times \kappa(a)$ and the image of $\kappa(a)$ under $y \mapsto (y, y)$. On a rectangle $B \times C$ they give $\kappa(a)(B)\, \kappa(a)(C)$ and $\kappa(a)(B \cap C)$. If the condition holds, take $B = C$: then $\kappa(a)(B)^2 = \kappa(a)(B)$, so $\kappa(a)(B) \in \{0, 1\}$. Conversely, if all values are $0$ or $1$, then $\kappa(a)(B \cap C) = \kappa(a)(B)\, \kappa(a)(C)$, because two sets of measure $1$ have complements of measure $0$. Two finite measures that agree on the rectangles are equal. $\square$

**Proposition.** Let $Y$ be standard Borel and let $\kappa$ be a deterministic Markov kernel from $X$ to $Y$. Then there is a measurable map $f : X \to Y$ with $\kappa(a) = \delta_{f(a)}$ for each $a$.

*Proof.* Fix $a$. A standard Borel space has a countable family $(B_n)$ of measurable sets that separates the points. Let $C_n = B_n$ if $\kappa(a)(B_n) = 1$ and $C_n = B_n^c$ otherwise. By the proposition above, each $C_n$ has measure $1$, so $C = \bigcap_n C_n$ has measure $1$. Two points of $C$ are not separated by any $B_n$, so $C$ is one point $f(a)$, and $\kappa(a) = \delta_{f(a)}$. For measurable $B$, the set $f^{-1}(B) = \{a : \kappa(a)(B) = 1\}$ is measurable, because $a \mapsto \kappa(a)(B)$ is measurable. $\square$

- `ProbabilityTheory.Kernel.IsDeterministic.exists_eq_deterministic`: a deterministic Markov kernel to a standard Borel space is `ProbabilityTheory.Kernel.deterministic` $f$ for a measurable $f$.

The module `Mathlib.Probability.Kernel.Representation` proves `ProbabilityTheory.Kernel.exists_measurable_map_eq_unitInterval`. For a Markov kernel $\kappa$ with values in a standard Borel space, there is a jointly measurable $f : \alpha \to [0, 1] \to \beta$ such that $\kappa(a)$ is the image of the Lebesgue measure under $f(a)$. The special case `MeasureTheory.Measure.exists_measurable_map_eq` is the statement for one probability measure.

**Proposition.** Let $\kappa$ be a Markov kernel from $X$ to a standard Borel space $Y$. Then there is a measurable $f : X \times [0, 1] \to Y$ such that $\kappa(a)$ is the image of the Lebesgue measure under $f(a, \cdot)$ for each $a$.

*Proof idea.* For $Y = \mathbb{R}$, let $F_a$ be the distribution function of $\kappa(a)$ and $f(a, u) = \inf\{t : F_a(t) \ge u\}$, as in Exercise 6. The set $\{(a, u) : f(a, u) \le t\} = \{(a, u) : u \le F_a(t)\}$ is measurable, because $a \mapsto F_a(t)$ is measurable. For a general $Y$, use a measurable embedding of $Y$ into $\mathbb{R}$ with a measurable image. $\square$

#### Categories of kernels

**Definition (The category of s-finite kernels).** The category `SFinKer` has the measurable spaces as objects. A morphism from $X$ to $Y$ is an s-finite kernel $\kappa$ from $X$ to $Y$, the composition of $\kappa$ and $\eta$ is the kernel $\eta \circ \kappa$ of Section 1, and the identity of $X$ is the kernel $x \mapsto \delta_x$. The axioms of a category hold because the composition of kernels is associative (`ProbabilityTheory.Kernel.comp_assoc`) and has the kernel `ProbabilityTheory.Kernel.id` as a unit on each side.

The category lets the results of category theory, such as string diagrams for monoidal categories, apply to kernels.

The module `Mathlib.Probability.Kernel.Category.SFinKer` defines the category `SFinKer`. Its objects are measurable spaces and its morphisms are s-finite kernels, with the composition of kernels. The product of measurable spaces and the parallel composition make it a symmetric monoidal category, and the copy and discard kernels make each object a comonoid. So `SFinKer` is a copy-discard category, by the instance `SFinKer.instCopyDiscardCategory`. The module `Mathlib.Probability.Kernel.Category.Stoch` defines `Stoch` as the wide subcategory of Markov kernels. It is a positive Markov category, by `instPositiveCategoryStoch`. The positivity equation is `ProbabilityTheory.Kernel.comp_parallelComp_comp_copy`, which holds for Markov kernels and fails for s-finite ones.

**Definition (The category of Markov kernels).** The category `Stoch` has the measurable spaces as objects, and its morphisms are the Markov kernels. It is the wide subcategory of `SFinKer` given by the property `StochHom`: a morphism has the property when its kernel is a Markov kernel. The property holds for the identities, the compositions, the parallel compositions, the copy and discard kernels and the structure maps of the monoidal category, so `Stoch` is again a copy-discard category. For a Markov kernel, the discard kernel after $\kappa$ is the discard kernel, because $\kappa(a)(Y) = 1$. This makes `Stoch` a Markov category.

**Proposition (Positivity).** Let $\kappa$ from $X$ to $Y$ and $\eta$ from $Y$ to $Z$ be Markov kernels, and assume that $\eta \circ \kappa$ is deterministic. Then for each $a$ and all measurable $S \subseteq Z$ and $T \subseteq Y$,
$$\int_T \eta(y)(S)\, \kappa(a)(dy) = (\eta \circ \kappa)(a)(S)\, \kappa(a)(T).$$
So $((\eta \circ \kappa) \parallel \kappa) \circ \mathrm{copy} = ((\eta \parallel \mathrm{id}) \circ \mathrm{copy}) \circ \kappa$, because both sides are finite measures at $a$ with these values on the rectangles $S \times T$.

*Proof.* By the proposition on deterministic kernels, $(\eta \circ \kappa)(a)(S)$ is $0$ or $1$. If it is $0$, then $\int \eta(y)(S)\, \kappa(a)(dy) = 0$, so $\eta(y)(S) = 0$ for $\kappa(a)$-a.e. $y$, and both sides are $0$. If it is $1$, then $(\eta \circ \kappa)(a)(S^c) = 0$, so $\eta(y)(S^c) = 0$ for $\kappa(a)$-a.e. $y$. Each $\eta(y)$ is a probability measure, so $\eta(y)(S) = 1$ for these $y$, and both sides are $\kappa(a)(T)$. $\square$

**Counterexample (Positivity needs Markov kernels).** Let $X$, $Y$ and $Z$ be one point, $\kappa = 2\delta$ and $\eta = \frac{1}{2}\delta$. Then $\eta \circ \kappa = \delta$ is deterministic. The left side of the equation of kernels is $\delta \times 2\delta$, with mass $2$. The right side is $2 \cdot (\frac{1}{2}\delta \times \delta)$, with mass $1$. The proof above fails at the step $\eta(y)(S) = 1$.

- `StochHom`: the property of a morphism of `SFinKer` to be a Markov kernel, as a `CategoryTheory.MorphismProperty`.
- `Stoch`: the `CategoryTheory.WideSubcategory` of `SFinKer` for `StochHom`, with the instance `instPositiveCategoryStoch`.
- `ProbabilityTheory.Kernel.comp_parallelComp_comp_copy`: the equation of the proposition, for Markov kernels with `η ∘ₖ κ` deterministic.

#### Common errors

1. The composition `κ ∘ₘ μ` is notation for `MeasureTheory.Measure.bind`, so a search for lemmas must use both names. A goal stated with `MeasureTheory.Measure.bind` matches the lemmas of this section only after a rewrite.
2. The parallel composition and the composition-product of a kernel that is not s-finite are $0$ by definition. A lemma about them needs the instance `ProbabilityTheory.IsSFiniteKernel`, and a missing instance makes the statement true for the wrong reason.
3. The criterion `ProbabilityTheory.Kernel.compProd_eq_iff` needs a countability hypothesis on $\alpha$ or on the $\sigma$-algebra of $\beta$. On general spaces the conclusion can fail.

### Exercises

1. (A) Show that $\delta_{f} \circ \mu$ is the image measure $f_* \mu$, and that the composition of $\mu$ with the constant kernel $\nu$ is $\mu(\alpha) \, \nu$.
2. (A) Show that the total mass of $\kappa \circ \mu$ is $\mu(\alpha)$ when $\kappa$ is a Markov kernel.
3. (B) Prove that $\mu \otimes \kappa = (\mathrm{id} \times \kappa) \circ \mu$, and deduce the integral formula for $\mu \otimes \kappa$ from the formula for compositions.
4. (B) Show that a kernel $\kappa$ with $\kappa(a) \in \{0, \delta_{b}\}$ for each $a$ is deterministic in the sense of copying.
5. (B) Show that the interchange law for parallel composition follows from the formula for the product of two measures on rectangles.
6. (C) Let $F$ be a distribution function on $\mathbb{R}$ and $F^{-1}(u) = \inf \{x : F(x) \ge u\}$. Show that the image of the Lebesgue measure on $[0, 1]$ under $F^{-1}$ has the distribution function $F$. This is the real case of the representation theorem.

### Reference

<?reference?>
