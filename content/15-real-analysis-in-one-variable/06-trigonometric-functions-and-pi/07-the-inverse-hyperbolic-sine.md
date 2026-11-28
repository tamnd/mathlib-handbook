---
title: The inverse hyperbolic sine
kind: theory
modules:
  - Mathlib.Analysis.SpecialFunctions.Arsinh
explains:
  E3: [Real.arsinh]
  E2: []
  E1: auto
families: []
requires: [V02, V13, V15.C02, V15.C03, V15.C05]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The inverse hyperbolic sine

### Overview

The hyperbolic sine $\sinh x = \frac{e^x - e^{-x}}{2}$ is a bijection of $\mathbb{R}$. Its inverse has a closed formula: $\operatorname{arsinh} x = \log(x + \sqrt{1 + x^2})$. Mathlib takes this formula as the definition of `Real.arsinh`, and then proves that it is the inverse of $\sinh$. Section 5 of this chapter lists the library around `Real.arsinh` and its companions $\operatorname{arcosh}$ and $\operatorname{artanh}$. This section gives the full treatment of the definition: why the formula makes sense, the two inverse identities, the symmetry, the monotonicity, the derivative and the growth at infinity. The proofs use the exponential and the logarithm of Chapter 5, the square root of Chapter 2 and the rules for derivatives of Chapter 3.

### Definitions

**Definition (Inverse hyperbolic sine).** For $x \in \mathbb{R}$ put
$$\operatorname{arsinh} x = \log\left(x + \sqrt{1 + x^2}\right).$$

::: mathlib
`Real.arsinh` · `Mathlib.Analysis.SpecialFunctions.Arsinh`

The definition is `Real.arsinh x = Real.log (x + √(1 + x ^ 2))`. Since `Real.log` is defined on all of $\mathbb{R}$ with junk values, the definition needs no proof that the argument is positive. The lemma `Real.exp_arsinh` below shows that the argument is positive, so no junk value occurs.

<?decl Real.arsinh?>
:::

The argument of the logarithm is positive. Indeed $\sqrt{1 + x^2} > \sqrt{x^2} = |x| \ge -x$, so $x + \sqrt{1 + x^2} > 0$. So the logarithm is the true inverse of $\exp$ at this point, and
$$e^{\operatorname{arsinh} x} = x + \sqrt{1 + x^2}.$$

**Example.** At $x = 0$ the argument is $0 + 1 = 1$, so $\operatorname{arsinh} 0 = \log 1 = 0$. At $x = \frac34$, $\sqrt{1 + \frac{9}{16}} = \frac54$, so $\operatorname{arsinh} \frac34 = \log 2$. At $x = \frac43$, $\sqrt{1 + \frac{16}{9}} = \frac53$, so $\operatorname{arsinh} \frac43 = \log 3$. Check: $\sinh(\log 2) = \frac{2 - \frac12}{2} = \frac34$.

**Example.** At $x = 1$, $\operatorname{arsinh} 1 = \log(1 + \sqrt 2) \approx 0.8814$. At $x = -1$, the argument is $\sqrt 2 - 1 = \frac{1}{1 + \sqrt 2}$, so $\operatorname{arsinh}(-1) = -\log(1 + \sqrt 2)$, as the symmetry theorem below predicts.

**Counterexample (The other root).** The equation $\sinh y = x$ is the quadratic equation $u^2 - 2xu - 1 = 0$ for $u = e^y$, with the two roots $u = x \pm \sqrt{1 + x^2}$. The root with the minus sign is negative, since $\sqrt{1 + x^2} > x$, and so it is not of the form $e^y$. The formula $\log(x - \sqrt{1 + x^2})$ gives only the junk value of `Real.log` at a negative number. In Mathlib `Real.log` of a negative number $t$ is $\log |t|$, so this formula gives $\log(\sqrt{1 + x^2} - x) = -\operatorname{arsinh} x$, the wrong sign.

### Theorems and proofs

**Theorem (Exponential of arsinh).** For every real $x$, $e^{\operatorname{arsinh} x} = x + \sqrt{1 + x^2}$.

::: mathlib
`Real.exp_arsinh` · `Mathlib.Analysis.SpecialFunctions.Arsinh`

The first lemma of the module, and the step for each identity below.

<?decl Real.exp_arsinh?>
:::

*Proof.* The argument $u = x + \sqrt{1 + x^2}$ is positive, as shown after the definition. For $u > 0$, $e^{\log u} = u$ (Chapter 5). $\square$

**Theorem (Inverse identities).** For every real $x$, $\sinh(\operatorname{arsinh} x) = x$ and $\operatorname{arsinh}(\sinh x) = x$. So $\operatorname{arsinh}$ is a bijection of $\mathbb{R}$, and it is the inverse of $\sinh$.

::: mathlib
`Real.arsinh_sinh` · `Mathlib.Analysis.SpecialFunctions.Arsinh`

The identity $\operatorname{arsinh}(\sinh x) = x$. The other identity is `Real.sinh_arsinh`, and the bijection is `Real.arsinh_bijective`.

<?decl Real.arsinh_sinh?>
:::

*Proof.* First identity. Let $u = e^{\operatorname{arsinh} x} = x + \sqrt{1 + x^2}$. The product $(x + \sqrt{1 + x^2})(\sqrt{1 + x^2} - x) = 1 + x^2 - x^2 = 1$ gives $e^{-\operatorname{arsinh} x} = u^{-1} = \sqrt{1 + x^2} - x$. So $\sinh(\operatorname{arsinh} x) = \frac{u - u^{-1}}{2} = \frac{2x}{2} = x$. Second identity. Let $s = \sinh x$. By $\cosh^2 x = 1 + \sinh^2 x$ and $\cosh x > 0$, $\sqrt{1 + s^2} = \cosh x$. So $s + \sqrt{1 + s^2} = \sinh x + \cosh x = e^x$, and $\operatorname{arsinh} s = \log e^x = x$. The two identities show that $\operatorname{arsinh}$ and $\sinh$ are inverse maps, so each is a bijection. $\square$

**Theorem (Symmetry).** For every real $x$, $\operatorname{arsinh}(-x) = -\operatorname{arsinh} x$.

::: mathlib
`Real.arsinh_neg` · `Mathlib.Analysis.SpecialFunctions.Arsinh`

The function is odd. With it, a statement for $x \ge 0$ gives the statement for $x \le 0$.

<?decl Real.arsinh_neg?>
:::

*Proof.* The arguments of the logarithm at $-x$ and at $x$ are $\sqrt{1 + x^2} - x$ and $\sqrt{1 + x^2} + x$. Their product is $1$, as in the proof above. Both are positive, so $\operatorname{arsinh}(-x) + \operatorname{arsinh} x = \log 1 = 0$. $\square$

**Theorem (Monotonicity).** The function $\operatorname{arsinh}$ is strictly increasing on $\mathbb{R}$.

::: mathlib
`Real.arsinh_strictMono` · `Mathlib.Analysis.SpecialFunctions.Arsinh`

`StrictMono Real.arsinh`. The iff forms are `Real.arsinh_le_arsinh` and `Real.arsinh_lt_arsinh`.

<?decl Real.arsinh_strictMono?>
:::

*Proof.* The function $\sinh$ is strictly increasing: for $x < y$, $e^x < e^y$ and $e^{-x} > e^{-y}$, so $e^x - e^{-x} < e^y - e^{-y}$. Let $x < y$ and assume $\operatorname{arsinh} x \ge \operatorname{arsinh} y$. Since $\sinh$ is increasing, $\sinh(\operatorname{arsinh} x) \ge \sinh(\operatorname{arsinh} y)$, that is $x \ge y$ by the inverse identities. This is false, so $\operatorname{arsinh} x < \operatorname{arsinh} y$. $\square$

**Theorem (Derivative).** For every real $x$, the function $\operatorname{arsinh}$ has the strict derivative $\frac{1}{\sqrt{1 + x^2}}$ at $x$. In particular it is differentiable, with $\operatorname{arsinh}' x = \frac{1}{\sqrt{1 + x^2}}$.

::: mathlib
`Real.hasStrictDerivAt_arsinh` · `Mathlib.Analysis.SpecialFunctions.Arsinh`

The statement is `HasStrictDerivAt Real.arsinh (√(1 + x ^ 2))⁻¹ x`. The form `Real.hasDerivAt_arsinh` follows, and the module proves `Real.contDiff_arsinh` for all orders.

<?decl Real.hasStrictDerivAt_arsinh?>
:::

*Proof.* Let $b = \operatorname{arsinh} x$. The function $\sinh$ has the strict derivative $\cosh b$ at $b$, by the rule for sums of Chapter 3 and the strict derivative of $\exp$ (Chapter 5). By the proof of the inverse identities, $\cosh b = \frac{u + u^{-1}}{2} = \sqrt{1 + x^2}$ with $u = e^b$, and this is not $0$. The function $\operatorname{arsinh}$ is continuous at $x$, as a composite of continuous functions with a positive argument of $\log$. For all $y$, $\sinh(\operatorname{arsinh} y) = y$. So the theorem on the strict derivative of an inverse function (Chapter 3, Section 1, `HasStrictDerivAt.of_local_left_inverse`) applies with $f = \sinh$ and $g = \operatorname{arsinh}$, and gives the strict derivative $\frac{1}{\cosh b} = \frac{1}{\sqrt{1 + x^2}}$. $\square$

The chain rule gives the same value directly: the derivative of $x + \sqrt{1 + x^2}$ is $1 + \frac{x}{\sqrt{1 + x^2}} = \frac{x + \sqrt{1 + x^2}}{\sqrt{1 + x^2}}$, and the derivative of the logarithm divides by $x + \sqrt{1 + x^2}$.

**Theorem (Growth at infinity).** As $x \to +\infty$, $\operatorname{arsinh} x - \log(2x) \to 0$.

*Proof.* For $x > 0$, $\operatorname{arsinh} x - \log(2x) = \log \frac{x + \sqrt{1 + x^2}}{2x} = \log \frac{1 + \sqrt{1 + 1/x^2}}{2}$. As $x \to +\infty$, $1/x^2 \to 0$, so the argument tends to $\frac{1 + 1}{2} = 1$ by the continuity of the square root. By the continuity of $\log$ at $1$, the expression tends to $\log 1 = 0$. $\square$

So $\operatorname{arsinh}$ grows like the logarithm, while its derivative tends to $0$.

### Examples

**Example (A value of the derivative).** At $x = 0$ the derivative is $1$, so $\operatorname{arsinh} x$ is close to $x$ near $0$. At $x = \frac34$ the derivative is $\frac{1}{5/4} = \frac45$, so the tangent line at $\frac34$ is $y = \log 2 + \frac45(x - \frac34)$.

**Example (An antiderivative).** By the derivative theorem, $\operatorname{arsinh}$ is an antiderivative of $\frac{1}{\sqrt{1 + x^2}}$. The fundamental theorem of calculus, which is outside the subject of this volume (Volume 18), gives
$$\int_0^1 \frac{dx}{\sqrt{1 + x^2}} = \operatorname{arsinh} 1 - \operatorname{arsinh} 0 = \log(1 + \sqrt 2).$$

**Example (A Lipschitz bound).** Since $0 < \frac{1}{\sqrt{1 + x^2}} \le 1$, the mean value theorem of Chapter 3 gives $|\operatorname{arsinh} x - \operatorname{arsinh} y| \le |x - y|$ for all real $x, y$. With $y = 0$, $|\operatorname{arsinh} x| \le |x|$.

**Counterexample (Bounded derivative, unbounded function).** The derivative $\frac{1}{\sqrt{1 + x^2}}$ tends to $0$ as $x \to \pm\infty$, but $\operatorname{arsinh}$ is not bounded. Indeed $\operatorname{arsinh}(\sinh n) = n$ for each $n \in \mathbb{N}$. So a derivative that tends to $0$ does not make the function bounded.

### The library around it

The module `Mathlib.Analysis.SpecialFunctions.Arsinh` defines `Real.arsinh` and proves the identities `Real.exp_arsinh`, `Real.sinh_arsinh`, `Real.arsinh_sinh` and `Real.cosh_arsinh`. It bundles the bijection as `Real.sinhEquiv`, `Real.sinhOrderIso` and `Real.sinhHomeomorph`. The order lemmas `Real.arsinh_le_arsinh`, `Real.arsinh_pos_iff`, `Real.arsinh_nonneg_iff` and the others come from the order isomorphism. For calculus there are `Real.continuous_arsinh`, `Real.differentiable_arsinh`, `Real.contDiff_arsinh` and `Real.analyticAt_arsinh`, and the composite forms such as `HasDerivAt.arsinh` and `Continuous.arsinh`. Section 5 of this chapter lists these names with the companions `Real.arcosh` and `Real.artanh`.

Common errors of a learner:

- Forgetting the square: the definition uses $\sqrt{1 + x^2}$, written `√(1 + x ^ 2)` in Lean.
- Using `Real.log_exp` to simplify `Real.arsinh (Real.sinh x)` by hand. The lemma `Real.arsinh_sinh` does it in one step.
- Writing the derivative as `1 / √(1 + x ^ 2)` in a goal. The lemma states it as `(√(1 + x ^ 2))⁻¹`, and a rewrite with `one_div` may be necessary.

### Exercises

1. (A) Compute $\operatorname{arsinh} \frac{5}{12}$ and $\operatorname{arsinh} \frac{12}{5}$.
2. (A) Show that $\cosh(\operatorname{arsinh} x) = \sqrt{1 + x^2}$ and $\tanh(\operatorname{arsinh} x) = \frac{x}{\sqrt{1 + x^2}}$.
3. (A) Find the second derivative of $\operatorname{arsinh}$, and show that $\operatorname{arsinh}$ is concave on $[0, \infty)$.
4. (B) Show that $\operatorname{arsinh} x \le \log(1 + 2x)$ for $x \ge 0$. Hint: $\sqrt{1 + x^2} \le 1 + x$.
5. (B) Show that $\operatorname{arsinh} x + \operatorname{arsinh} y = \operatorname{arsinh}\left(x\sqrt{1 + y^2} + y\sqrt{1 + x^2}\right)$. Hint: the addition formula for $\sinh$.
6. (C) Show that $x - \frac{x^3}{6} \le \operatorname{arsinh} x \le x$ for $x \ge 0$. Hint: compare the derivatives with $\frac{1}{\sqrt{1 + x^2}} \ge 1 - \frac{x^2}{2}$.

### Notes and history

The name arsinh abbreviates the Latin "area sinus hyperbolicus". The reason is geometric: for $t \ge 0$ the point $(\cosh t, \sinh t)$ lies on the hyperbola $X^2 - Y^2 = 1$, and the region bounded by the segment from the origin to this point, the segment from the origin to $(1, 0)$ and the arc of the hyperbola has the area $\frac{t}{2}$. So $\operatorname{arsinh} y$ is twice the area of the sector that ends at height $y$. Some texts write $\sinh^{-1}$ or $\operatorname{arcsinh}$ for the same function. Mathlib uses the name `Real.arsinh`.

### Reference

<?reference?>
