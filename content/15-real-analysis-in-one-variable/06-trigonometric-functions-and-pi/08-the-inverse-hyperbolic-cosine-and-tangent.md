---
title: The inverse hyperbolic cosine and tangent
kind: theory
modules:
  - Mathlib.Analysis.SpecialFunctions.Arcosh
  - Mathlib.Analysis.SpecialFunctions.Artanh
explains:
  E3: [Real.arcosh, Real.artanh]
  E2: [Real.coshPartialEquiv, Real.coshOpenPartialHomeomorph, Real.tanhPartialEquiv, Real.arcosh_cosh, Real.cosh_bijOn, Real.cosh_injOn, Real.cosh_surjOn, Real.arcosh_bijOn, Real.arcosh_injOn, Real.arcosh_surjOn, Real.continuousOn_arcosh, Real.differentiableOn_arcosh, Real.contDiffOn_arcosh, Real.tanh_artanh, Real.artanh_tanh, Real.tanh_injective, Real.tanh_surjOn, Real.tanh_bijOn, Real.artanh_injOn, Real.artanh_surjOn, Real.artanh_bijOn]
  E1: auto
lower:
  Real.coshPartialEquiv: "the bundled form of the inverse identities Real.cosh_arcosh and Real.arcosh_cosh on the sets [0, infinity) and [1, infinity)"
  Real.coshOpenPartialHomeomorph: "the form of Real.coshPartialEquiv on the open sets (0, infinity) and (1, infinity), a tool for the derivative Real.hasDerivAt_arcosh"
  Real.tanhPartialEquiv: "the bundled form of the inverse identities Real.tanh_artanh and Real.artanh_tanh"
  Real.arcosh_cosh: "one of the two inverse identities that make Real.arcosh the inverse of cosh on [0, infinity), with Real.cosh_arcosh"
  Real.cosh_bijOn: "a set form of the inverse identities, read from Real.coshPartialEquiv"
  Real.cosh_injOn: "the injective part of Real.cosh_bijOn, read from Real.coshPartialEquiv"
  Real.cosh_surjOn: "the surjective part of Real.cosh_bijOn, read from Real.coshPartialEquiv"
  Real.arcosh_bijOn: "the set form of the bijection of Real.arcosh, read from the inverse of Real.coshPartialEquiv"
  Real.arcosh_injOn: "the injective part of Real.arcosh_bijOn"
  Real.arcosh_surjOn: "the surjective part of Real.arcosh_bijOn"
  Real.continuousOn_arcosh: "a regularity property of Real.arcosh that follows from its formula with the logarithm and the square root"
  Real.differentiableOn_arcosh: "the form of Real.hasDerivAt_arcosh without the value of the derivative, on (1, infinity)"
  Real.contDiffOn_arcosh: "a regularity property of Real.arcosh on (1, infinity), from its formula with the logarithm and the square root"
  Real.tanh_artanh: "one of the two inverse identities of Real.artanh, with Real.artanh_tanh"
  Real.artanh_tanh: "one of the two inverse identities of Real.artanh, with Real.tanh_artanh"
  Real.tanh_injective: "a direct consequence of the identity Real.artanh_tanh"
  Real.tanh_surjOn: "the surjective part of Real.tanh_bijOn, from the identity Real.tanh_artanh"
  Real.tanh_bijOn: "a set form of the inverse identities, read from Real.tanhPartialEquiv"
  Real.artanh_injOn: "the injective part of Real.artanh_bijOn"
  Real.artanh_surjOn: "the surjective part of Real.artanh_bijOn"
  Real.artanh_bijOn: "the set form of the bijection of Real.artanh, read from the inverse of Real.tanhPartialEquiv"
families: []
requires: [V02, V13, V15.C02, V15.C03, V15.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The inverse hyperbolic cosine and tangent

### Overview

Section 7 of this chapter inverts the hyperbolic sine, which is a bijection of $\mathbb{R}$. The hyperbolic cosine and the hyperbolic tangent are not bijections of $\mathbb{R}$. The cosine is even, so $\cosh(-x) = \cosh x$, and its values are at least $1$. The tangent is injective, but its values lie in $(-1, 1)$. To invert them, the domain or the target must be restricted. The function $\cosh$ is a bijection from $[0, \infty)$ onto $[1, \infty)$, and $\tanh$ is a bijection from $\mathbb{R}$ onto $(-1, 1)$. The inverses have closed formulas with the logarithm:
$$\operatorname{arcosh} x = \log\left(x + \sqrt{x^2 - 1}\right), \qquad \operatorname{artanh} x = \log\sqrt{\frac{1 + x}{1 - x}}.$$

Mathlib takes these formulas as the definitions of `Real.arcosh` and `Real.artanh`. The two functions are total, as `Real.log` and `Real.sqrt` are, and they have junk values outside the natural domains. The restricted bijections are recorded as *partial equivalences*: a pair of maps with a source set and a target set, inverse to each other on these sets. The statements that a map is injective, surjective or bijective between two sets are then read from the partial equivalence.

This section gives the full treatment of the two definitions. It derives the formulas, proves the inverse identities, proves the set statements, and computes the continuity and the derivative of $\operatorname{arcosh}$. Section 5 of this chapter lists the rest of the library, with the formula $\operatorname{artanh} x = \frac12 \log\frac{1 + x}{1 - x}$ and the identity $\cosh(\operatorname{arcosh} x) = x$. The proofs use the exponential and the logarithm of Chapter 5, the square root of Chapter 2 and the derivative of an inverse function of Chapter 3.

### Definitions

**Definition (Inverse hyperbolic cosine).** For $x \in \mathbb{R}$ put
$$\operatorname{arcosh} x = \log\left(x + \sqrt{x^2 - 1}\right).$$

::: mathlib
`Real.arcosh` · `Mathlib.Analysis.SpecialFunctions.Arcosh`

The definition is `Real.arcosh x = Real.log (x + √(x ^ 2 - 1))`, a total function `ℝ → ℝ`. The lemmas carry the hypothesis `1 ≤ x` where the formula needs it. The square root of a negative number is `0` in Mathlib, so for $x < 1$ the value is a junk value.

<?decl Real.arcosh?>
:::

The formula comes from the equation $\cosh y = x$. Put $u = e^y$. The equation is $u + u^{-1} = 2x$, that is $u^2 - 2xu + 1 = 0$, with the roots $u = x \pm \sqrt{x^2 - 1}$. For $x \ge 1$ both roots are real and positive, and their product is $1$. The larger root is at least $1$, so it gives the solution $y = \log u \ge 0$. The smaller root gives the solution $-y$, because $\cosh$ is even.

The first properties hold for $x \ge 1$. The argument $x + \sqrt{x^2 - 1}$ is at least $1$, so $\operatorname{arcosh} x \ge 0$, and $e^{\operatorname{arcosh} x} = x + \sqrt{x^2 - 1}$ (`Real.exp_arcosh`). At $x = 1$ the argument is $1$, so $\operatorname{arcosh} 1 = 0$ (`Real.arcosh_zero`). The inverse of the argument is $x - \sqrt{x^2 - 1}$, since the product is $x^2 - (x^2 - 1) = 1$ (`Real.add_sqrt_self_sq_sub_one_inv`). So
$$\cosh(\operatorname{arcosh} x) = \frac{(x + \sqrt{x^2 - 1}) + (x - \sqrt{x^2 - 1})}{2} = x,$$
which is `Real.cosh_arcosh` of Section 5. In the same way $\sinh(\operatorname{arcosh} x) = \sqrt{x^2 - 1}$ (`Real.sinh_arcosh`). The function is strictly increasing on $[1, \infty)$, as a composite of increasing functions.

**Definition (Inverse hyperbolic tangent).** For $x \in \mathbb{R}$ put
$$\operatorname{artanh} x = \log\sqrt{\frac{1 + x}{1 - x}}.$$

::: mathlib
`Real.artanh` · `Mathlib.Analysis.SpecialFunctions.Artanh`

The definition is `Real.artanh x = Real.log √((1 + x) / (1 - x))`. The square root keeps the definition close to the formula for $\operatorname{arsinh}$, and `Real.artanh_eq_half_log` gives the form $\frac12 \log\frac{1 + x}{1 - x}$ on $[-1, 1]$. Outside $(-1, 1)$ the value is the junk value $0$ (`Real.artanh_eq_zero_iff`).

<?decl Real.artanh?>
:::

The formula comes from the equation $\tanh y = x$. Since $\tanh y = \frac{e^{2y} - 1}{e^{2y} + 1}$, the equation is $e^{2y}(1 - x) = 1 + x$, that is $e^{2y} = \frac{1 + x}{1 - x}$. For $-1 < x < 1$ the quotient is positive, and the unique solution is $y = \frac12 \log\frac{1 + x}{1 - x} = \log\sqrt{\frac{1 + x}{1 - x}}$.

The first properties hold for $-1 < x < 1$. The value at $0$ is $\log 1 = 0$ (`Real.artanh_zero`), and $e^{\operatorname{artanh} x} = \sqrt{(1 + x)/(1 - x)}$ (`Real.exp_artanh`). The function is odd: the quotient at $-x$ is the inverse of the quotient at $x$, so $\operatorname{artanh}(-x) = -\operatorname{artanh} x$. It is strictly increasing on $(-1, 1)$, because $x \mapsto \frac{1 + x}{1 - x}$ is strictly increasing there (`Real.strictMonoOn_one_add_div_one_sub`, `Real.strictMonoOn_artanh`). Its sign is the sign of $x$ (`Real.artanh_pos`, `Real.artanh_neg`).

The next three definitions bundle a map with its inverse on two sets.

**Definition (cosh as a partial equivalence).** The data $(\cosh, \operatorname{arcosh}, [0, \infty), [1, \infty))$ form a *partial equivalence* of $\mathbb{R}$ with itself: $\cosh$ maps $[0, \infty)$ into $[1, \infty)$, $\operatorname{arcosh}$ maps $[1, \infty)$ into $[0, \infty)$, and the two maps are inverse to each other on these sets.

**Definition (cosh as an open partial homeomorphism).** The data $(\cosh, \operatorname{arcosh}, (0, \infty), (1, \infty))$ form an *open partial homeomorphism*: a partial equivalence with open source and target sets, where both maps are continuous on their sets.

**Definition (tanh as a partial equivalence).** The data $(\tanh, \operatorname{artanh}, \mathbb{R}, (-1, 1))$ form a partial equivalence of $\mathbb{R}$ with itself.

A partial equivalence stores the inverse identities with their domains. The general lemma `PartialEquiv.bijOn` then gives the bijection between the source and the target, and `PartialEquiv.symm` exchanges the roles of the two maps. The open form serves the inverse function theorem: on open sets the derivative of the inverse map is the inverse of the derivative. The theorems below prove the facts that the three definitions need.

### Theorems and proofs

**Theorem (arcosh inverts cosh on the half line).** For $x \ge 0$, $\operatorname{arcosh}(\cosh x) = x$.

*Proof.* Put $c = \cosh x$ and $s = \sinh x$. Then $c^2 - s^2 = 1$, so $c^2 - 1 = s^2$. Since $x \ge 0$, $s \ge 0$, and so $\sqrt{c^2 - 1} = \sqrt{s^2} = s$. Thus the argument of the logarithm is $c + s = e^x$, and $\operatorname{arcosh}(\cosh x) = \log e^x = x$. $\square$

::: mathlib
`Real.arcosh_cosh` · `Mathlib.Analysis.SpecialFunctions.Arcosh`

The hypothesis is `0 ≤ x`. The proof uses `Real.cosh_sq`, `Real.sinh_nonneg_iff`, `Real.sqrt_sq` and `Real.cosh_add_sinh`, as above. With `Real.cosh_arcosh` it gives the two inverse identities on $[0, \infty)$ and $[1, \infty)$.

<?decl Real.arcosh_cosh?>
:::

The hypothesis $x \ge 0$ is necessary. For $x < 0$ the same computation gives $\sqrt{c^2 - 1} = |s| = -s$, so the argument is $c - s = e^{-x}$ and $\operatorname{arcosh}(\cosh x) = -x = |x|$. In general, $\operatorname{arcosh}(\cosh x) = |x|$.

**Corollary (cosh and arcosh as bijections).** The function $\cosh$ is a bijection from $[0, \infty)$ onto $[1, \infty)$: it is injective on $[0, \infty)$, and each $y \ge 1$ is $\cosh x$ for some $x \ge 0$. The function $\operatorname{arcosh}$ is a bijection from $[1, \infty)$ onto $[0, \infty)$, the inverse bijection.

*Proof.* The function $\cosh$ maps $[0, \infty)$ into $[1, \infty)$, since $\cosh x \ge 1$. The function $\operatorname{arcosh}$ maps $[1, \infty)$ into $[0, \infty)$, as the Definitions show. The identities $\cosh(\operatorname{arcosh} y) = y$ for $y \ge 1$ and $\operatorname{arcosh}(\cosh x) = x$ for $x \ge 0$ make the two maps inverse to each other on these sets. A pair of maps with these properties is a partial equivalence, and each map is a bijection between the two sets. $\square$

These are the six statements `Real.cosh_bijOn`, `Real.cosh_injOn`, `Real.cosh_surjOn`, `Real.arcosh_bijOn`, `Real.arcosh_injOn` and `Real.arcosh_surjOn`. Mathlib proves them from `Real.coshPartialEquiv` with `PartialEquiv.bijOn` and the like, and with `PartialEquiv.symm` for $\operatorname{arcosh}$.

**Proposition (Regularity of arcosh).** The function $\operatorname{arcosh}$ is continuous on $[1, \infty)$. On $(1, \infty)$ it is differentiable, of class $C^n$ for each $n$, and
$$\operatorname{arcosh}'(x) = \frac{1}{\sqrt{x^2 - 1}}.$$

*Proof.* On $[1, \infty)$ the function $x \mapsto x + \sqrt{x^2 - 1}$ is continuous and its values are at least $1$, so the composite with $\log$ is continuous. On $(1, \infty)$ the number $x^2 - 1$ is positive, the square root is smooth there, and the argument of the logarithm is positive, so the composite is of class $C^n$. For the derivative, $\operatorname{arcosh}$ is the inverse of $\cosh$ on the open sets $(0, \infty)$ and $(1, \infty)$, and $\cosh' = \sinh$ is not zero on $(0, \infty)$. By the derivative of an inverse function, with $y = \operatorname{arcosh} x$,
$$\operatorname{arcosh}'(x) = \frac{1}{\sinh y} = \frac{1}{\sqrt{x^2 - 1}},$$
since $\sinh(\operatorname{arcosh} x) = \sqrt{x^2 - 1}$. $\square$

::: mathlib
`Real.hasDerivAt_arcosh` · `Mathlib.Analysis.SpecialFunctions.Arcosh`

The derivative is `(√(x ^ 2 - 1))⁻¹` for `x ∈ Set.Ioi 1`. Mathlib proves the strict derivative `Real.hasStrictDerivAt_arcosh` with `OpenPartialHomeomorph.hasStrictDerivAt_symm` for `Real.coshOpenPartialHomeomorph`. The set forms are `Real.continuousOn_arcosh` on `Set.Ici 1`, and `Real.differentiableOn_arcosh` and `Real.contDiffOn_arcosh` on `Set.Ioi 1`.

<?decl Real.hasDerivAt_arcosh?>
:::

At $x = 1$ the derivative does not exist: the difference quotient $\operatorname{arcosh}(x)/(x - 1)$ tends to $+\infty$ as $x \to 1^+$. The graph of $\operatorname{arcosh}$ has a vertical tangent at $(1, 0)$, as the graph of $\cosh$ has a horizontal tangent at $(0, 1)$.

**Theorem (artanh inverts tanh).** For $-1 < x < 1$, $\tanh(\operatorname{artanh} x) = x$. For each $x \in \mathbb{R}$, $\operatorname{artanh}(\tanh x) = x$.

*Proof.* Let $-1 < x < 1$ and put $q = \frac{1 + x}{1 - x} > 0$. Then $e^{2 \operatorname{artanh} x} = q$, so
$$\tanh(\operatorname{artanh} x) = \frac{q - 1}{q + 1} = \frac{(1 + x) - (1 - x)}{(1 + x) + (1 - x)} = x.$$
For the second identity, let $t = \tanh x$. Then $-1 < t < 1$, and
$$\frac{1 + t}{1 - t} = \frac{\cosh x + \sinh x}{\cosh x - \sinh x} = \frac{e^x}{e^{-x}} = e^{2x}.$$
So $\operatorname{artanh} t = \frac12 \log e^{2x} = x$. $\square$

::: mathlib
`Real.tanh_artanh` · `Mathlib.Analysis.SpecialFunctions.Artanh`

The first identity has the hypothesis `x ∈ Set.Ioo (-1) 1`. The second identity `Real.artanh_tanh` has no hypothesis, because each value of `Real.tanh` lies in $(-1, 1)$ (`Real.abs_tanh_lt_one`). The proofs use `Real.tanh_eq`, `Real.exp_artanh` and `Real.artanh_eq_half_log`.

<?decl Real.tanh_artanh?>
:::

**Corollary (tanh and artanh as bijections).** The function $\tanh$ is injective on $\mathbb{R}$ and is a bijection from $\mathbb{R}$ onto $(-1, 1)$. The function $\operatorname{artanh}$ is a bijection from $(-1, 1)$ onto $\mathbb{R}$, the inverse bijection.

*Proof.* If $\tanh x = \tanh y$, then $x = \operatorname{artanh}(\tanh x) = \operatorname{artanh}(\tanh y) = y$. Each $x \in (-1, 1)$ is $\tanh(\operatorname{artanh} x)$, so $\tanh$ maps $\mathbb{R}$ onto $(-1, 1)$. The two identities make $(\tanh, \operatorname{artanh}, \mathbb{R}, (-1, 1))$ a partial equivalence, and each map is a bijection between the two sets. $\square$

The library names are `Real.tanh_injective`, `Real.tanh_surjOn`, `Real.tanh_bijOn`, `Real.artanh_injOn`, `Real.artanh_surjOn` and `Real.artanh_bijOn`. The set statements come from `Real.tanhPartialEquiv`.


### Examples

**Example (Exact values).** At $x = \frac54$, $\sqrt{x^2 - 1} = \sqrt{\frac{9}{16}} = \frac34$, so $\operatorname{arcosh} \frac54 = \log 2$. At $x = \frac53$, $\sqrt{x^2 - 1} = \frac43$, so $\operatorname{arcosh} \frac53 = \log 3$. For the tangent, $\frac{1 + 1/3}{1 - 1/3} = 2$, so $\operatorname{artanh} \frac13 = \frac12 \log 2$, and $\frac{1 + 3/5}{1 - 3/5} = 4$, so $\operatorname{artanh} \frac35 = \log 2$. Thus $\cosh(\log 2) = \frac54$ and $\tanh(\log 2) = \frac35$, which agrees with $\cosh(\log 2) = \frac{2 + 1/2}{2}$ and $\tanh(\log 2) = \frac{4 - 1}{4 + 1}$.

**Example (Junk values).** At $x = \frac12$, the number $x^2 - 1 = -\frac34$ is negative, and Mathlib gives $\sqrt{-3/4} = 0$. So $\operatorname{arcosh} \frac12 = \log \frac12 = -\log 2$. At $x = -\frac12$ the argument is $-\frac12$, and `Real.log` gives $\log(-\frac12) = \log \frac12$. So $\operatorname{arcosh}(-\frac12) = \operatorname{arcosh} \frac12 = -\log 2$: outside $[1, \infty)$ the function is not injective, and its values can be negative. For the tangent, $\frac{1 + 2}{1 - 2} = -3$, so $\operatorname{artanh} 2 = \log \sqrt{-3} = \log 0 = 0$. These values are conventions of the library, and no theorem uses them.

**Counterexample (The hypothesis of the inverse identity).** For $x = -1$, $\cosh(-1) = \cosh 1$, so $\operatorname{arcosh}(\cosh(-1)) = \operatorname{arcosh}(\cosh 1) = 1 \neq -1$. The identity $\operatorname{arcosh}(\cosh x) = x$ fails for each $x < 0$. The other identity $\cosh(\operatorname{arcosh} x) = x$ fails for $x = \frac12$: by the previous example, $\cosh(\operatorname{arcosh} \frac12) = \cosh(\log 2) = \frac54$.

**Example (A value of the derivative).** At $x = \frac54$ the derivative of $\operatorname{arcosh}$ is $\frac{1}{3/4} = \frac43$. The inverse function gives the same value: $\operatorname{arcosh} \frac54 = \log 2$ and $\sinh(\log 2) = \frac{2 - 1/2}{2} = \frac34$, so the derivative is $\frac{1}{\sinh(\log 2)} = \frac43$.

### The library around it

The module `Mathlib.Analysis.SpecialFunctions.Arcosh` defines `Real.arcosh` and proves `Real.exp_arcosh`, `Real.cosh_arcosh`, `Real.sinh_arcosh`, `Real.tanh_arcosh` and `Real.arcosh_cosh`. The order lemmas are `Real.arcosh_nonneg`, `Real.arcosh_pos`, `Real.strictMonoOn_arcosh`, `Real.arcosh_le_arcosh`, `Real.arcosh_lt_arcosh` and `Real.arcosh_eq_zero_iff`. The calculus lemmas are `Real.hasStrictDerivAt_arcosh`, `Real.hasDerivAt_arcosh`, `Real.differentiableAt_arcosh`, `Real.contDiffAt_arcosh` and `Real.analyticAt_arcosh`. The module `Mathlib.Analysis.SpecialFunctions.Artanh` defines `Real.artanh` and proves `Real.exp_artanh`, `Real.sinh_artanh`, `Real.cosh_artanh`, `Real.artanh_eq_half_log`, `Real.log_eq_two_mul_artanh` and the bound `Real.artanh_le_sum_range_add` with the partial sums of the series $\sum_k \frac{x^{2k+1}}{2k+1}$. Section 5 of this chapter lists these names.

The names of this section at the level of a statement:

- `Real.coshPartialEquiv`: the partial equivalence with `toFun = Real.cosh`, `invFun = Real.arcosh`, source `Set.Ici 0` and target `Set.Ici 1`.
- `Real.coshOpenPartialHomeomorph`: the open partial homeomorphism with source `Set.Ioi 0` and target `Set.Ioi 1`, the tool for `Real.hasStrictDerivAt_arcosh`.
- `Real.tanhPartialEquiv`: the partial equivalence with `toFun = Real.tanh`, `invFun = Real.artanh`, source `Set.univ` and target `Set.Ioo (-1) 1`.
- `Real.arcosh_cosh`: `0 ≤ x → Real.arcosh (Real.cosh x) = x`, proved above.
- `Real.cosh_bijOn`: `Set.BijOn Real.cosh (Set.Ici 0) (Set.Ici 1)`, from `PartialEquiv.bijOn`.
- `Real.cosh_injOn`: `Set.InjOn Real.cosh (Set.Ici 0)`, the injective part.
- `Real.cosh_surjOn`: `Set.SurjOn Real.cosh (Set.Ici 0) (Set.Ici 1)`, the surjective part.
- `Real.arcosh_bijOn`: `Set.BijOn Real.arcosh (Set.Ici 1) (Set.Ici 0)`, from the inverse partial equivalence.
- `Real.arcosh_injOn`: `Set.InjOn Real.arcosh (Set.Ici 1)`.
- `Real.arcosh_surjOn`: `Set.SurjOn Real.arcosh (Set.Ici 1) (Set.Ici 0)`.
- `Real.continuousOn_arcosh`: `ContinuousOn Real.arcosh (Set.Ici 1)`, proved above.
- `Real.differentiableOn_arcosh`: `DifferentiableOn ℝ Real.arcosh (Set.Ioi 1)`, from `Real.hasDerivAt_arcosh`.
- `Real.contDiffOn_arcosh`: `ContDiffOn ℝ n Real.arcosh (Set.Ioi 1)` for each `n : WithTop ℕ∞`.
- `Real.tanh_artanh`: `x ∈ Set.Ioo (-1) 1 → Real.tanh (Real.artanh x) = x`, proved above.
- `Real.artanh_tanh`: `Real.artanh (Real.tanh x) = x` for each real `x`, proved above.
- `Real.tanh_injective`: `Function.Injective Real.tanh`, from `Real.artanh_tanh`.
- `Real.tanh_surjOn`: `Set.SurjOn Real.tanh Set.univ (Set.Ioo (-1) 1)`, from `Real.tanh_artanh`.
- `Real.tanh_bijOn`: `Set.BijOn Real.tanh Set.univ (Set.Ioo (-1) 1)`, from `Real.tanhPartialEquiv`.
- `Real.artanh_injOn`: `Set.InjOn Real.artanh (Set.Ioo (-1) 1)`.
- `Real.artanh_surjOn`: `Set.SurjOn Real.artanh (Set.Ioo (-1) 1) Set.univ`.
- `Real.artanh_bijOn`: `Set.BijOn Real.artanh (Set.Ioo (-1) 1) Set.univ`, from the inverse partial equivalence.

Common errors of a learner:

- Using `Real.arcosh_cosh` without the hypothesis `0 ≤ x`. For a negative argument, rewrite first with `Real.cosh_abs` and use `abs_nonneg`.
- Expecting `Real.cosh_arcosh` for each real `x`. The hypothesis `1 ≤ x` is necessary, as the junk values show.
- Expecting a derivative of `Real.arcosh` at `1`. The lemma `Real.hasDerivAt_arcosh` needs `1 < x`.

### Exercises

1. (A) Show that $\operatorname{arcosh} \frac{13}{12} = \log \frac32 = \operatorname{artanh} \frac{5}{13}$.
2. (A) Show that $\operatorname{artanh}(-x) = -\operatorname{artanh} x$ for each real $x$, junk values included.
3. (A) Show that $\tanh(\operatorname{arcosh} x) = \frac{\sqrt{x^2 - 1}}{x}$ for $x \ge 1$.
4. (B) Show that $\operatorname{arcosh} x = 2 \operatorname{arsinh} \sqrt{\frac{x - 1}{2}}$ for $x \ge 1$. Hint: $\cosh y - 1 = 2 \sinh^2 \frac{y}{2}$.
5. (B) Show that $\operatorname{arcosh} x - \log(2x) \to 0$ as $x \to \infty$.
6. (B) Show that $\operatorname{artanh} x = \operatorname{arsinh} \frac{x}{\sqrt{1 - x^2}}$ for $-1 < x < 1$.
7. (C) Find the derivative of $\operatorname{artanh}$ on $(-1, 1)$, and show that $\operatorname{artanh} x \ge x$ for $0 \le x < 1$.
8. (C) Show that $\operatorname{arcosh}(1 + h) / \sqrt{2h} \to 1$ as $h \to 0^+$. Conclude that $\operatorname{arcosh}$ has no derivative at $1$ from the right.

### Notes and history

The names arcosh and artanh abbreviate the Latin "area cosinus hyperbolicus" and "area tangens hyperbolicus", as Section 7 explains for arsinh. For $t \ge 0$ the point $(\cosh t, \sinh t)$ lies on the hyperbola $X^2 - Y^2 = 1$, and $t$ is twice the area of the sector from $(1, 0)$ to this point. So $\operatorname{arcosh} x$ is twice the area of the sector that ends at the abscissa $x$. Some texts write $\cosh^{-1}$, $\operatorname{arccosh}$ or $\tanh^{-1}$. In special relativity, the quantity $\operatorname{artanh}(v/c)$ is the rapidity of a velocity $v$, with $c$ the speed of light. The addition formula $\tanh(a + b) = \frac{\tanh a + \tanh b}{1 + \tanh a \tanh b}$ shows that rapidities add when velocities are composed.

### Reference

<?reference?>
