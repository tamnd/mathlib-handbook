---
title: The logarithm on the extended nonnegative reals and the exponential on the extended reals
kind: theory
modules:
  - Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
  - Mathlib.Analysis.SpecialFunctions.Log.ERealExp
  - Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
explains:
  E3: [ENNReal.log, EReal.exp]
  E2: [ENNReal.log_strictMono, ENNReal.log_injective, ENNReal.log_surjective, ENNReal.log_bijective, ENNReal.log_pow, ENNReal.log_rpow, EReal.exp_strictMono, EReal.exp_add, EReal.exp_neg, ENNReal.exp_log, EReal.log_exp, EReal.exp_nmul, EReal.exp_mul, ENNReal.logOrderIso, EReal.expOrderIso, ENNReal.logHomeomorph, EReal.expHomeomorph]
  E1: auto
lower:
  ENNReal.log_strictMono: "the order property of the definition ENNReal.log, from Real.log_lt_log by a case split at 0 and at infinity"
  ENNReal.log_injective: "a consequence of ENNReal.log_strictMono, since a strictly monotone map of a linear order is injective"
  ENNReal.log_surjective: "the surjectivity half of ENNReal.log_bijective, with the preimage of a real y equal to exp y"
  ENNReal.log_bijective: "the conjunction of ENNReal.log_injective and ENNReal.log_surjective, the step to ENNReal.logOrderIso"
  ENNReal.log_pow: "the case of a natural exponent of ENNReal.log_rpow"
  ENNReal.log_rpow: "the form of Real.log_rpow on the extended nonnegative reals, with no hypothesis on the base"
  EReal.exp_strictMono: "the order property of the definition EReal.exp, the mirror of ENNReal.log_strictMono"
  EReal.exp_add: "the form of Real.exp_add on the extended reals, by a case split at the two infinities"
  EReal.exp_neg: "the form of Real.exp_neg on the extended reals, with 0 and infinity as inverses"
  ENNReal.exp_log: "one of the two inverse laws that make EReal.exp the inverse of ENNReal.log"
  EReal.log_exp: "one of the two inverse laws that make EReal.exp the inverse of ENNReal.log"
  EReal.exp_nmul: "the case of a natural factor of EReal.exp_mul"
  EReal.exp_mul: "a corollary of ENNReal.log_rpow and the inverse laws, the form of Real.exp_mul on the extended reals"
  ENNReal.logOrderIso: "the bundled form of ENNReal.log with its inverse EReal.exp as an order isomorphism"
  EReal.expOrderIso: "the inverse of the order isomorphism ENNReal.logOrderIso"
  ENNReal.logHomeomorph: "the order isomorphism ENNReal.logOrderIso seen as a homeomorphism of the order topologies"
  EReal.expHomeomorph: "the inverse of the homeomorphism ENNReal.logHomeomorph"
families: []
requires: [V02, V13, V15.C01, V15.C03]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The logarithm on the extended nonnegative reals and the exponential on the extended reals

### Overview

Measure theory works with values in $[0, \infty]$: a measure, a lower integral and a sum of nonnegative terms can be infinite. Many arguments then need the logarithm of such a value. The rate $\limsup_n \frac1n \log u_n$ of exponential growth of a sequence $u_n \in [0, \infty]$ is one case, and Section 3 of Chapter 7 uses it. The real logarithm of Section 2 does not fit: it has the junk value $\log 0 = 0$, and $\infty$ is not in its domain. The right target of a logarithm on $[0, \infty]$ is the set $[-\infty, \infty]$ of extended reals, with $\log 0 = -\infty$ and $\log \infty = \infty$.

This section defines the logarithm $\log : [0, \infty] \to [-\infty, \infty]$ and the exponential $\exp : [-\infty, \infty] \to [0, \infty]$. It proves that they are strictly increasing, that each is the inverse of the other, and that the laws $\log(x^y) = y \log x$, $\exp(x + y) = \exp x \exp y$ and $\exp(-x) = (\exp x)^{-1}$ hold with no hypothesis. The two maps are then an order isomorphism and a homeomorphism. The proofs are case splits: the real case is the result of Sections 1 and 2, and the cases at $0$ and at the two infinities follow from the conventions of the arithmetic.

These conventions are the key point. In $[0, \infty]$, Mathlib uses $0 \cdot \infty = 0$, $0^{-1} = \infty$ and $\infty^{-1} = 0$. In $[-\infty, \infty]$, it uses $-\infty + \infty = -\infty$, $0 \cdot (\pm\infty) = 0$, and $a \cdot \infty = \infty$ for $a > 0$ and $a \cdot \infty = -\infty$ for $a < 0$. With these rules the logarithm turns the product of $[0, \infty]$ into the sum of $[-\infty, \infty]$, also at the infinite values.

### Definitions

**Definition (The logarithm on $[0, \infty]$).** For $x \in [0, \infty]$ put
$$\log x = \begin{cases} -\infty & \text{if } x = 0, \\ \infty & \text{if } x = \infty, \\ \log x \text{ (the real logarithm)} & \text{if } 0 < x < \infty. \end{cases}$$

The definition extends the real logarithm on $(0, \infty)$ by its limits at the two ends: $\log x \to -\infty$ as $x \to 0^+$ and $\log x \to \infty$ as $x \to \infty$, by the theorem on order and continuity of Section 2. So the extension has no junk value. The first properties are immediate: $\log 1 = 0$, $\log x = -\infty$ only for $x = 0$, and $\log x = \infty$ only for $x = \infty$. The next part proves that $\log$ is a strictly increasing bijection.

::: mathlib
`ENNReal.log` · `Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog`

`ENNReal.log : ℝ≥0∞ → EReal` is defined by `if x = 0 then ⊥ else if x = ⊤ then ⊤ else Real.log x.toReal`, the three cases above. The values are `ENNReal.log_zero`, `ENNReal.log_one` and `ENNReal.log_top`. On a finite positive number it is `Real.log` (`ENNReal.log_pos_real`), and `ENNReal.log_ofReal` treats a real number cast with `ENNReal.ofReal`.

<?decl ENNReal.log?>
:::

**Definition (The exponential on $[-\infty, \infty]$).** For $x \in [-\infty, \infty]$ put $\exp(-\infty) = 0$, $\exp(\infty) = \infty$, and $\exp x = e^x$ for real $x$.

Again the values at the ends are the limits of $e^x$ as $x \to \pm\infty$. The first properties are $\exp 0 = 1$, $\exp x = 0$ only for $x = -\infty$, and $\exp x = \infty$ only for $x = \infty$. For a real $x$ the value $e^x$ is positive and finite, so it lies in $(0, \infty)$, and $\log(\exp x) = x$ there by Section 2.

::: mathlib
`EReal.exp` · `Mathlib.Analysis.SpecialFunctions.Log.ERealExp`

`EReal.exp : EReal → ℝ≥0∞` is defined by recursion on the three kinds of extended reals, with the real case `ENNReal.ofReal (Real.exp x)`. The values are `EReal.exp_bot`, `EReal.exp_zero`, `EReal.exp_top` and `EReal.exp_coe`.

<?decl EReal.exp?>
:::

**Definition (Order isomorphism).** An order isomorphism between two partially ordered sets $P$ and $Q$ is a bijection $f : P \to Q$ with $x \le y \iff f(x) \le f(y)$ for all $x, y \in P$.

The inverse of an order isomorphism is an order isomorphism. The aim of the theorems below is to show that $\log : [0, \infty] \to [-\infty, \infty]$ is an order isomorphism with inverse $\exp$.

::: mathlib
`ENNReal.logOrderIso` · `Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp`

The order isomorphism `ℝ≥0∞ ≃o EReal` with the map `ENNReal.log` and the inverse `EReal.exp` (`ENNReal.logOrderIso_apply`). Its inverse is `EReal.expOrderIso : EReal ≃o ℝ≥0∞`. The same maps as homeomorphisms are `ENNReal.logHomeomorph : ℝ≥0∞ ≃ₜ EReal` and `EReal.expHomeomorph : EReal ≃ₜ ℝ≥0∞`, built with `OrderIso.toHomeomorph`.

<?decl ENNReal.logOrderIso?>
:::

### Theorems and proofs

**Proposition (Order of the logarithm).** The map $\log : [0, \infty] \to [-\infty, \infty]$ is strictly increasing. It is injective and surjective, so it is a bijection.

*Proof.* Let $x < y$ in $[0, \infty]$. If $x = 0$, then $y > 0$, so $\log y > -\infty = \log x$. If $y = \infty$, then $x < \infty$, so $\log x < \infty = \log y$. In the remaining case $0 < x < y < \infty$, and $\log x < \log y$ by the strict increase of the real logarithm (Section 2). A strictly increasing map of a linear order is injective. For surjectivity, $-\infty = \log 0$, $\infty = \log \infty$, and a real number $y$ is the logarithm of $e^y \in (0, \infty)$. $\square$

::: mathlib
`ENNReal.log_strictMono` · `Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog`

`StrictMono ENNReal.log`. The other three claims are `ENNReal.log_injective`, `ENNReal.log_surjective` and `ENNReal.log_bijective`. The order lemmas in iff form, such as `ENNReal.log_le_log_iff` and `ENNReal.log_lt_log_iff`, follow from strict monotonicity.

<?decl ENNReal.log_strictMono?>
:::

**Proposition (The exponential).** The map $\exp : [-\infty, \infty] \to [0, \infty]$ is strictly increasing. For all $x, y \in [-\infty, \infty]$,
$$\exp(x + y) = \exp x \cdot \exp y, \qquad \exp(-x) = (\exp x)^{-1}.$$

*Proof.* Monotonicity has the same three cases as for the logarithm, with the strict increase of $e^x$ from Section 1. For the sum, let first $x = -\infty$. Then $x + y = -\infty$ for every $y$, by the convention $-\infty + y = -\infty$, so the left side is $0$. The right side is $0 \cdot \exp y = 0$, also for $\exp y = \infty$, by the convention $0 \cdot \infty = 0$. The case $y = -\infty$ is the same. Let next $x = \infty$ and $y > -\infty$. Then $x + y = \infty$ and the left side is $\infty$. The right side is $\infty \cdot \exp y$ with $\exp y > 0$, which is $\infty$. The case $y = \infty$ with $x > -\infty$ is the same. If $x$ and $y$ are real, the claim is $e^{x+y} = e^x e^y$ from Section 1. For the negation, $\exp(-(-\infty)) = \exp \infty = \infty = 0^{-1}$ and $\exp(-\infty) = 0 = \infty^{-1}$. For real $x$, $e^{-x} = (e^x)^{-1}$. $\square$

::: mathlib
`EReal.exp_add` · `Mathlib.Analysis.SpecialFunctions.Log.ERealExp`

`∀ x y : EReal, exp (x + y) = exp x * exp y`, with no hypothesis. The other parts are `EReal.exp_neg` and `EReal.exp_strictMono`. The proof in Mathlib is the case split above, with `EReal.bot_add`, `EReal.top_add_coe` and `ENNReal.top_mul`.

<?decl EReal.exp_add?>
:::

**Proposition (Inverse laws).** For $x \in [0, \infty]$, $\exp(\log x) = x$. For $y \in [-\infty, \infty]$, $\log(\exp y) = y$. So $\log$ is an order isomorphism from $[0, \infty]$ onto $[-\infty, \infty]$, with inverse $\exp$.

*Proof.* For $x = 0$, $\exp(\log 0) = \exp(-\infty) = 0$. For $x = \infty$, $\exp(\log \infty) = \exp \infty = \infty$. For $0 < x < \infty$, $\exp(\log x) = e^{\log x} = x$ by the inverse law of Section 2. The second law has the same three cases. A strictly increasing bijection $f$ between linear orders satisfies $x \le y \iff f(x) \le f(y)$, because $x > y$ would give $f(x) > f(y)$. So $\log$ is an order isomorphism, and the inverse laws identify its inverse. $\square$

::: mathlib
`ENNReal.exp_log` · `Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp`

`∀ x : ℝ≥0∞, exp (log x) = x`, and `EReal.log_exp : ∀ x : EReal, log (exp x) = x`. Both are simp lemmas. They are the fields `left_inv` and `right_inv` of `ENNReal.logOrderIso`.

<?decl ENNReal.exp_log?>
:::

Section 5 of this chapter proves the product rule $\log(xy) = \log x + \log y$ for all $x, y \in [0, \infty]$ as `ENNReal.log_mul_add`. The rule for powers is the next result.

**Proposition (Powers).** For $x \in [0, \infty]$, $y \in \mathbb{R}$ and $n \in \mathbb{N}$,
$$\log(x^y) = y \log x, \qquad \log(x^n) = n \log x.$$

*Proof.* For $0 < x < \infty$, $x^y$ is finite and positive, and the claim is the real rule $\log(x^y) = y \log x$ of Section 3. For $y = 0$, $x^0 = 1$, and both sides are $0$, by $0 \cdot (\pm\infty) = 0$. Let $x = 0$. For $y > 0$, $0^y = 0$, and both sides are $-\infty$, since $y \cdot (-\infty) = -\infty$. For $y < 0$, $0^y = \infty$ by the convention $0^{-1} = \infty$, and both sides are $\infty$, since $y \cdot (-\infty) = \infty$. Let $x = \infty$. For $y > 0$ both sides are $\infty$, and for $y < 0$, $\infty^y = 0$ and both sides are $-\infty$. The natural power $x^n$ agrees with the real power $x^{(n)}$, and this gives the second rule. $\square$

::: mathlib
`ENNReal.log_rpow` · `Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog`

`∀ {x : ℝ≥0∞} {y : ℝ}, log (x ^ y) = y * log x`, with the coercion of `y` to `EReal`. The natural form is `ENNReal.log_pow`, and the inverse form is `ENNReal.log_inv`: $\log(x^{-1}) = -\log x$. Compare `Real.log_rpow`, which needs `0 < x`.

<?decl ENNReal.log_rpow?>
:::

**Corollary (Powers of the exponential).** For $x \in [-\infty, \infty]$, $y \in \mathbb{R}$ and $n \in \mathbb{N}$,
$$\exp(xy) = (\exp x)^y, \qquad \exp(nx) = (\exp x)^n.$$
For $x \in [0, \infty]$ and $y \in \mathbb{R}$, $x^y = \exp(y \log x)$.

*Proof.* The logarithm is injective, so it suffices to compare the logarithms of the two sides. By the rule for powers and the inverse laws, $\log\bigl((\exp x)^y\bigr) = y \log(\exp x) = yx$, and $\log(\exp(xy)) = xy$. The products $xy$ and $yx$ agree in $[-\infty, \infty]$. The natural case is the same with the second rule for powers. For the last claim, $x^y = \exp(\log(x^y)) = \exp(y \log x)$. $\square$

::: mathlib
`EReal.exp_mul` · `Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp`

`∀ (x : EReal) (y : ℝ), exp (x * y) = exp x ^ y`. The natural form is `EReal.exp_nmul : exp (n * x) = exp x ^ n`, and the last claim is `ENNReal.rpow_eq_exp_mul_log`. Each proof in Mathlib rewrites with `ENNReal.log_eq_iff`, the injectivity of the logarithm, as above.

<?decl EReal.exp_mul?>
:::

**Corollary (Homeomorphism).** With the order topologies on $[0, \infty]$ and $[-\infty, \infty]$, the map $\log$ is a homeomorphism with inverse $\exp$. In particular both maps are continuous.

*Proof.* The order topology has as a subbasis the open rays $\{x : x < a\}$ and $\{x : x > a\}$. An order isomorphism maps the ray $\{x : x < a\}$ onto the ray $\{z : z < \log a\}$, and the same holds for the other rays. So $\log$ and its inverse map open sets to open sets. $\square$

::: mathlib
`ENNReal.logHomeomorph` · `Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp`

`ENNReal.logHomeomorph : ℝ≥0∞ ≃ₜ EReal` is the homeomorphism that `OrderIso.toHomeomorph` builds from `ENNReal.logOrderIso`, and its inverse is `EReal.expHomeomorph`. Continuity is `ENNReal.continuous_log` and `ENNReal.continuous_exp`, and measurability is `ENNReal.measurable_log` and `EReal.measurable_exp`.

<?decl ENNReal.logHomeomorph?>
:::

### Examples

**Example.** The values at the ends. By the definitions, $\log 0 = -\infty$, $\log 1 = 0$ and $\log \infty = \infty$, and $\exp(-\infty) = 0$, $\exp 0 = 1$ and $\exp \infty = \infty$. For a finite positive number the maps are the real ones: $\log e^2 = 2$ and $\exp(\log 5) = 5$. The real logarithm gives $\log 0 = 0$, a junk value. The logarithm of this section gives $\log 0 = -\infty$, the limit of $\log x$ as $x \to 0^+$.

**Example.** The product $0 \cdot \infty$. In $[0, \infty]$ the product is $0 \cdot \infty = 0$, so $\log(0 \cdot \infty) = \log 0 = -\infty$. The product rule of Section 5 gives $\log 0 + \log \infty = -\infty + \infty$. This sum is $-\infty$ by the convention of $[-\infty, \infty]$, and the two sides agree. If the sum $-\infty + \infty$ were $\infty$, the rule would fail at this pair. So the convention $-\infty + \infty = -\infty$ is the one that matches $0 \cdot \infty = 0$.

**Example.** A negative power of $0$. Take $x = 0$ and $y = -1$. Then $0^{-1} = \infty$ in $[0, \infty]$, so $\log(0^{-1}) = \infty$. The right side of the rule for powers is $(-1) \cdot \log 0 = (-1) \cdot (-\infty) = \infty$. The last claim of the corollary on powers of the exponential gives the same value: $0^{-1} = \exp((-1) \cdot (-\infty)) = \exp \infty = \infty$.

**Example.** Growth rates. Let $u_n = 3^n$ in $[0, \infty]$. Then $\log u_n = n \log 3$ by the rule for powers, so $\frac1n \log u_n = \log 3$ for each $n \ge 1$. For $u_n = 0$ for all $n$, $\log u_n = -\infty$ and the rate is $-\infty$. For $u_n = \infty$, the rate is $\infty$. All three rates are values in $[-\infty, \infty]$, with no special case in the definition.

**Counterexample.** The rule $\log(x^y) = y \log x$ needs a real exponent $y$. The power $x^y$ in Mathlib takes $y \in \mathbb{R}$, so $y = \pm\infty$ is not in the domain. A formal extension to $y = \infty$ would need a value of $1^\infty$. The rule would force $\log(1^\infty) = \infty \cdot 0 = 0$, but the limit of $(1 + \frac1n)^n$ is $e$, not $1$. So no extension to infinite exponents keeps both the rule and continuity.

### The library around it

The three modules are short. `Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog` defines `ENNReal.log` and proves the order lemmas, the powers and the product rule. `Mathlib.Analysis.SpecialFunctions.Log.ERealExp` defines `EReal.exp` and proves its order lemmas and `EReal.exp_add`. `Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp` joins the two: the inverse laws, the order isomorphism and the homeomorphism.

Limits come from the homeomorphism. For example `EReal.tendsto_exp_nhds_bot_nhds_zero` says that $\exp x \to 0$ as $x \to -\infty$. The values are simp lemmas: `EReal.exp_bot`, `EReal.exp_zero`, `EReal.exp_top` and `EReal.exp_coe`, and `ENNReal.log_zero`, `ENNReal.log_one` and `ENNReal.log_top`. To test a value, use `ENNReal.log_eq_bot_iff` and `ENNReal.log_eq_iff`. The monotone forms are `ENNReal.log_monotone` and `EReal.exp_monotone`, and the iff forms are `ENNReal.log_le_log_iff` and `EReal.exp_le_exp_iff`.

The arithmetic conventions of the Overview are `ENNReal.zero_rpow_of_neg`, `ENNReal.top_rpow_of_neg` and `ENNReal.mul_top` in $[0, \infty]$, and `EReal.bot_add`, `EReal.add_bot`, `EReal.zero_mul`, `EReal.mul_bot_of_pos` and `EReal.coe_mul_bot_of_neg` in $[-\infty, \infty]$. Section 4 of this chapter treats the power $x^y$ on $[0, \infty]$, and Section 5 treats the product rule.

### Exercises

1. (A) Compute $\log(\exp 3 \cdot \exp(-\infty))$ and $\exp(\log 4 + \log \infty)$ with the rules of this section.
2. (A) Prove that $\log x < 0$ if and only if $x < 1$, for $x \in [0, \infty]$.
3. (B) Prove $\log(x^{-1}) = -\log x$ for every $x \in [0, \infty]$. Check the cases $x = 0$ and $x = \infty$ by hand, and compare the result with the rule for powers at $y = -1$.
4. (B) Show that $\exp$ is not additive for a different convention: if $-\infty + \infty$ were $\infty$, find $x$ and $y$ with $\exp(x + y) \ne \exp x \cdot \exp y$.
5. (B) Let $x, y \in [0, \infty]$. Prove $\log(x + y) \le \log 2 + \max(\log x, \log y)$.
6. (C) Prove that $\exp(x) \to 0$ as $x \to -\infty$ in $[-\infty, \infty]$, from the homeomorphism and the value $\exp(-\infty) = 0$. Then deduce the real limit $e^x \to 0$ as $x \to -\infty$.

### Notes and history

The extended real line and the arithmetic of $[0, \infty]$ are standard in measure theory, and the convention $0 \cdot \infty = 0$ appears in every textbook of the subject. The conventions for $-\infty + \infty$ differ between texts: many texts leave this sum undefined. Mathlib must give every sum a value, and it chooses $-\infty + \infty = -\infty$. This section shows that the choice makes the logarithm a morphism from the product of $[0, \infty]$ to the sum of $[-\infty, \infty]$.

### Reference

<?reference?>
