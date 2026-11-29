---
title: Slope bounds and absolutely monotone functions
kind: theory
modules:
  - Mathlib.Analysis.Calculus.Deriv.MeanValue
  - Mathlib.Analysis.Calculus.AbsolutelyMonotone
explains:
  E3: [AbsolutelyMonotoneOn]
  E2: [Convex.image_sub_le_mul_sub_of_deriv_le, Convex.image_sub_lt_mul_sub_of_deriv_lt, Convex.mul_sub_le_image_sub_of_le_deriv, Convex.mul_sub_lt_image_sub_of_lt_deriv, antitoneOn_of_deriv_nonpos, strictMono_of_deriv_pos, strictAnti_of_deriv_neg, AbsolutelyMonotoneOn.add, AbsolutelyMonotoneOn.contDiffOn, AbsolutelyMonotoneOn.iff_iteratedDerivWithin_nonneg, AbsolutelyMonotoneOn.of_contDiff, AbsolutelyMonotoneOn.smul]
  E1: auto
lower:
  Convex.image_sub_le_mul_sub_of_deriv_le: "a direct consequence of the mean value theorem of Lagrange in Section 2, upper bound form"
  Convex.image_sub_lt_mul_sub_of_deriv_lt: "the strict form of Convex.image_sub_le_mul_sub_of_deriv_le"
  Convex.mul_sub_le_image_sub_of_le_deriv: "the lower bound form of Convex.image_sub_le_mul_sub_of_deriv_le"
  Convex.mul_sub_lt_image_sub_of_lt_deriv: "the strict lower bound form of Convex.image_sub_le_mul_sub_of_deriv_le"
  antitoneOn_of_deriv_nonpos: "the decreasing form of monotoneOn_of_deriv_nonneg, applied to the negative of the function"
  strictMono_of_deriv_pos: "the form of strictMonoOn_of_deriv_pos on the whole line"
  strictAnti_of_deriv_neg: "the decreasing form of strictMono_of_deriv_pos"
  AbsolutelyMonotoneOn.add: "the API of the definition AbsolutelyMonotoneOn: closure under sums"
  AbsolutelyMonotoneOn.contDiffOn: "the API of the definition AbsolutelyMonotoneOn: an absolutely monotone function is smooth"
  AbsolutelyMonotoneOn.iff_iteratedDerivWithin_nonneg: "the API of the definition AbsolutelyMonotoneOn: the textbook form with iterated derivatives"
  AbsolutelyMonotoneOn.of_contDiff: "the API of the definition AbsolutelyMonotoneOn: a sufficient condition for a smooth function on the line"
  AbsolutelyMonotoneOn.smul: "the API of the definition AbsolutelyMonotoneOn: closure under nonnegative multiples"
families: []
requires: [V02, V13, V15.C01, V15.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Slope bounds and absolutely monotone functions

### Overview

Section 2 of this chapter proves the mean value theorem of Lagrange and deduces the test for monotonicity by the sign of $f'$. This section collects two further subjects that rest on the signs of derivatives.

The first part gives bounds for the slope $\frac{f(y) - f(x)}{y - x}$ from bounds for $f'$, and the decreasing and the global forms of the monotonicity test. All these results follow from the mean value theorem on a segment, in the same way as the test of Section 2.

The second part defines the absolutely monotone functions: the smooth functions whose derivatives of all orders are nonnegative. The exponential is the main example, and the power series with nonnegative coefficients give many more. The class is closed under sums and nonnegative multiples, and it depends on the set: $x^2$ is absolutely monotone on $[0, \infty)$ and not on $\mathbb{R}$. Absolutely monotone functions appear in the theory of the Laplace transform.

### Definitions

**Definition (Absolutely monotone function).** Let $s \subseteq \mathbb{R}$ be an interval with more than one point. A function $f : \mathbb{R} \to \mathbb{R}$ is absolutely monotone on $s$ if $f$ has derivatives of all orders on $s$ and
$$f^{(n)}(x) \ge 0 \quad \text{for all } n \ge 0 \text{ and all } x \in s.$$
At an end point of $s$ that is in $s$, the derivatives are one-sided.

The name comes from the first two cases: $n = 0$ says that $f \ge 0$, and $n = 1$ says that $f$ is increasing, by Theorem (Monotonicity from the derivative) of Section 2. The case $n = 2$ says that $f'$ is increasing, so $f$ is convex (Chapter 4). In general each derivative $f^{(n)}$ is nonnegative, increasing and convex on $s$. The motivating examples are the power series $\sum_{k} a_k x^k$ with all $a_k \ge 0$ on $[0, r)$ inside the interval of convergence: each derivative is again such a series, so it is nonnegative for $x \ge 0$. A theorem of Bernstein gives the converse: a function that is absolutely monotone on $[0, r)$ is the sum of its Taylor series at $0$ there.

The first properties follow from the linearity of the derivative:

1. If $f$ and $g$ are absolutely monotone on $s$, then so is $f + g$, since $(f + g)^{(n)} = f^{(n)} + g^{(n)} \ge 0$.
2. If $f$ is absolutely monotone on $s$ and $c \ge 0$, then so is $cf$, since $(cf)^{(n)} = c f^{(n)} \ge 0$.
3. If $f$ is absolutely monotone on $s$, then $f$ is smooth on $s$, by definition, and $f$, $f'$, $f''$, and so on are increasing on $s$.
4. If $f$ is absolutely monotone on $s$ and $t \subseteq s$ is an interval with more than one point, then $f$ is absolutely monotone on $t$. The derivatives within $t$ are the derivatives within $s$, because a derivative is a limit and $t$ has no isolated points.

The class depends on the set. The function $x^2$ is absolutely monotone on $[0, \infty)$, but not on $\mathbb{R}$, because its derivative $2x$ is negative for $x < 0$.

::: mathlib
`AbsolutelyMonotoneOn` · `Mathlib.Analysis.Calculus.AbsolutelyMonotone`

`AbsolutelyMonotoneOn f s` for `f : ℝ → ℝ` and any `s : Set ℝ`. The definition asks for a Taylor series `p` of `f` up to order $\infty$ on `s` (`HasFTaylorSeriesUpToOn`, Chapter 4) with `0 ≤ p x n (fun _ ↦ 1)` for all `n` and `x ∈ s`. This avoids the iterated derivative within a set that has no unique derivatives. For an interval, `AbsolutelyMonotoneOn.iff_iteratedDerivWithin_nonneg` gives the textbook form.

<?decl AbsolutelyMonotoneOn?>
:::

### Theorems and proofs

#### Consequences of the mean value theorem

In this part $D \subseteq \mathbb{R}$ is a convex set, that is an interval, and $f$ is continuous on $D$ and differentiable at each interior point of $D$.

**Proposition (Slope bounds from the derivative).** Let $C \in \mathbb{R}$ and $x, y \in D$.

1. If $f'(t) \le C$ for each interior point $t$ of $D$ and $x \le y$, then $f(y) - f(x) \le C(y - x)$.
2. If $f'(t) < C$ for each interior point $t$ of $D$ and $x < y$, then $f(y) - f(x) < C(y - x)$.
3. If $C \le f'(t)$ for each interior point $t$ of $D$ and $x \le y$, then $C(y - x) \le f(y) - f(x)$.
4. If $C < f'(t)$ for each interior point $t$ of $D$ and $x < y$, then $C(y - x) < f(y) - f(x)$.

*Proof.* For $x = y$ both sides of parts 1 and 3 are $0$. Let $x < y$. Then $[x, y] \subseteq D$ because $D$ is an interval, and each point of $(x, y)$ is an interior point of $D$. The mean value theorem of Lagrange (Section 2) gives $c \in (x, y)$ with $f(y) - f(x) = f'(c)(y - x)$. Multiply the bound for $f'(c)$ by $y - x > 0$. $\square$

::: mathlib
`Convex.image_sub_le_mul_sub_of_deriv_le` · `Mathlib.Analysis.Calculus.Deriv.MeanValue`

Part 1, with `Convex ℝ D`, `ContinuousOn f D`, `DifferentiableOn ℝ f (interior D)` and `deriv f x ≤ C` on `interior D`. Parts 2 to 4 are the lemmas listed in the library part. The forms without `Convex.` take a differentiable function on all of $\mathbb{R}$.

<?decl Convex.image_sub_le_mul_sub_of_deriv_le?>
:::

The case $C = 0$ of parts 1 and 3 is the monotonicity test of Section 2 and its decreasing form.

**Corollary (Decreasing functions and the whole line).**

1. If $f'(t) \le 0$ for each interior point $t$ of $D$, then $f$ is decreasing on $D$.
2. If $g : \mathbb{R} \to \mathbb{R}$ and $\operatorname{deriv} g\, x > 0$ for all $x$, then $g$ is strictly increasing on $\mathbb{R}$. If $\operatorname{deriv} g\, x < 0$ for all $x$, then $g$ is strictly decreasing.

*Proof.* Part 1 is part 1 of Theorem (Monotonicity from the derivative) of Section 2 for $-f$, whose derivative is $-f' \ge 0$. For part 2, the junk value of $\operatorname{deriv}$ at a point of non-differentiability is $0$. So $\operatorname{deriv} g\, x \ne 0$ means that $g$ is differentiable at $x$, with derivative $\operatorname{deriv} g\, x$. Then $g$ is differentiable on $\mathbb{R}$, hence continuous, and part 2 of the same theorem on $I = \mathbb{R}$ gives the claim. Apply this to $-g$ for the decreasing case. $\square$

::: mathlib
`strictMono_of_deriv_pos` · `Mathlib.Analysis.Calculus.Deriv.MeanValue`

`(∀ x, 0 < deriv f x) → StrictMono f`, with no differentiability hypothesis, as in the proof. The decreasing form is `strictAnti_of_deriv_neg`, and part 1 is `antitoneOn_of_deriv_nonpos`.

<?decl strictMono_of_deriv_pos?>
:::

The converse of part 2 fails: $x^3$ is strictly increasing, but its derivative is $0$ at $0$.


#### Absolutely monotone functions

**Proposition (Absolutely monotone functions and iterated derivatives).** Let $f : \mathbb{R} \to \mathbb{R}$ and $s \subseteq \mathbb{R}$.

1. If $s$ has unique derivatives, for example an interval with more than one point, then $f$ is absolutely monotone on $s$ if and only if $f$ is smooth on $s$ and its iterated derivatives within $s$ are nonnegative at each point of $s$.
2. If $f$ is smooth on $\mathbb{R}$ and $f^{(n)}(x) \ge 0$ for all $n$ and all $x \in s$, then $f$ is absolutely monotone on $s$.
3. If $f$ is absolutely monotone on $s$, then $f$ is smooth on $s$.

*Proof idea.* On a set with unique derivatives a Taylor series of $f$ is unique, and its terms at the vector $(1, \dots, 1)$ are the iterated derivatives within $s$ (Chapter 4). This gives part 1. For part 2, the iterated derivatives of $f$ on $\mathbb{R}$ form a Taylor series of $f$ on $\mathbb{R}$, hence on $s$. Part 3 holds because a function with a Taylor series up to order $\infty$ on $s$ is smooth on $s$. $\square$

::: mathlib
`AbsolutelyMonotoneOn.iff_iteratedDerivWithin_nonneg` · `Mathlib.Analysis.Calculus.AbsolutelyMonotone`

Part 1, with the hypothesis `UniqueDiffOn ℝ s` and the conclusion `ContDiffOn ℝ ∞ f s ∧ ∀ n, ∀ x ∈ s, 0 ≤ iteratedDerivWithin n f s x`. Part 2 is `AbsolutelyMonotoneOn.of_contDiff` and part 3 is `AbsolutelyMonotoneOn.contDiffOn`. For intervals, `uniqueDiffOn_Icc` and `uniqueDiffOn_Ici` give the hypothesis.

<?decl AbsolutelyMonotoneOn.iff_iteratedDerivWithin_nonneg?>
:::

**Proposition (Sums and nonnegative multiples).** If $f$ and $g$ are absolutely monotone on $s$ and $c \ge 0$, then $f + g$ and $cf$ are absolutely monotone on $s$.

*Proof.* If $p$ and $q$ are Taylor series of $f$ and $g$ on $s$, then $p + q$ is a Taylor series of $f + g$ and $cp$ is a Taylor series of $cf$. Their terms at $(1, \dots, 1)$ are sums of nonnegative numbers and products of nonnegative numbers. $\square$

::: mathlib
`AbsolutelyMonotoneOn.add` · `Mathlib.Analysis.Calculus.AbsolutelyMonotone`

The sum. The multiple is `AbsolutelyMonotoneOn.smul`, with the hypothesis `0 ≤ c` and the function `c • f`.

<?decl AbsolutelyMonotoneOn.add?>
:::

### Examples

**Example (The exponential is absolutely monotone on $\mathbb{R}$).** The function $\exp$ is smooth on $\mathbb{R}$, and $\exp^{(n)} = \exp$ for each $n$ (Chapter 5). Since $\exp x > 0$ for all $x$, each derivative is positive. Part 2 of Proposition (Absolutely monotone functions and iterated derivatives) shows that $\exp$ is absolutely monotone on $\mathbb{R}$, hence on each subset. In Mathlib the three facts are `Real.contDiff_exp`, `Real.iter_deriv_exp` and `Real.exp_pos`. With the sums and multiples, $3 + 2e^x$ is also absolutely monotone on $\mathbb{R}$.

**Example (A function with a pole).** Let $f(x) = \frac{1}{1 - x}$ on $s = [0, 1)$. By induction, $f^{(n)}(x) = \frac{n!}{(1 - x)^{n + 1}}$: the case $n = 0$ is the definition, and the derivative of $n!(1 - x)^{-(n+1)}$ is $(n + 1)!(1 - x)^{-(n+2)}$. For $x \in [0, 1)$ the number $1 - x$ is positive, so every derivative is positive, and $f$ is absolutely monotone on $[0, 1)$. The criterion `AbsolutelyMonotoneOn.of_contDiff` does not apply, because $f$ is not smooth on all of $\mathbb{R}$ (in Mathlib, $f(1) = 1/0 = 0$). The criterion with `iteratedDerivWithin` applies, because $[0, 1)$ has unique derivatives. Here $f(x) = \sum_{k \ge 0} x^k$ on $[0, 1)$, a power series with coefficients $1 \ge 0$, as in the theorem of Bernstein.

**Counterexample (The sine).** The sine is absolutely monotone on no set $s$ with a point $x$. The derivatives of $\sin$ at $x$ are $\sin x$, $\cos x$, $-\sin x$, $-\cos x$, and then they repeat. If all four are nonnegative, then $\sin x = 0$ and $\cos x = 0$, which contradicts $\sin^2 x + \cos^2 x = 1$.

**Example (A slope bound for the exponential).** Let $D = (-\infty, 0]$. The interior of $D$ is $(-\infty, 0)$, and there $\exp' t = e^t < 1$. Part 2 of Proposition (Slope bounds from the derivative) with $C = 1$ gives $e^y - e^x < y - x$ for $x < y \le 0$. With $y = 0$ this is $1 - e^x < -x$, that is $e^x > 1 + x$ for $x < 0$.

### The library around it

The real mean value theorem and its consequences are in `Mathlib.Analysis.Calculus.Deriv.MeanValue`. The module `Mathlib.Analysis.Calculus.AbsolutelyMonotone` has the definition and the five lemmas of this section. It has no lemma for products. Exercise 2 proves the product rule on paper.

- `Convex.image_sub_lt_mul_sub_of_deriv_lt`: part 2 of Proposition (Slope bounds from the derivative), with `x < y`.
- `Convex.mul_sub_le_image_sub_of_le_deriv`: part 3, the lower bound `C * (y - x) ≤ f y - f x`.
- `Convex.mul_sub_lt_image_sub_of_lt_deriv`: part 4, the strict lower bound.
- `antitoneOn_of_deriv_nonpos`: part 1 of Corollary (Decreasing functions and the whole line), as `AntitoneOn f D`.
- `strictAnti_of_deriv_neg`: the decreasing case of part 2 of the same corollary.
- `AbsolutelyMonotoneOn.of_contDiff`: part 2 of Proposition (Absolutely monotone functions and iterated derivatives).
- `AbsolutelyMonotoneOn.contDiffOn`: part 3 of the same proposition.
- `AbsolutelyMonotoneOn.smul`: the nonnegative multiples.

The global slope bounds `image_sub_le_mul_sub_of_deriv_le` and `mul_sub_le_image_sub_of_le_deriv` take `Differentiable ℝ f`. The strict forms on a convex set, `strictMonoOn_of_deriv_pos` of Section 2 and `strictAntiOn_of_deriv_neg`, need no differentiability hypothesis, for the reason in the proof of the corollary.

Common errors of a learner:

- Using a strict slope bound with `x ≤ y`: for `x = y` both sides are $0$.
- Forgetting that `AbsolutelyMonotoneOn f s` depends on `s`: it says nothing about $f$ outside $s$.

### Exercises

1. (A) Show that $x \mapsto x^3$ is absolutely monotone on $[0, \infty)$ and not on $[-1, \infty)$.
2. (B) Let $f$ and $g$ be absolutely monotone on an open interval $s$. Use the Leibniz rule $(fg)^{(n)} = \sum_{k = 0}^{n} \binom{n}{k} f^{(k)} g^{(n - k)}$ to prove that $fg$ is absolutely monotone on $s$. Deduce that $e^{2x}$ and $x^n e^x$ on $(0, \infty)$ are absolutely monotone.
3. (B) Let $f$ be absolutely monotone on $[0, r)$. Use Taylor's theorem with the Lagrange remainder (Chapter 4) to prove $f(x) \ge \sum_{k = 0}^{n} \frac{f^{(k)}(0)}{k!} x^k$ for $x \in [0, r)$ and each $n$.
4. (A) Use Proposition (Slope bounds from the derivative) to prove $\log y - \log x \le \frac{y - x}{x}$ for $0 < x \le y$.
5. (A) The derivative of $x^3$ is $0$ at $0$, so `strictMono_of_deriv_pos` does not apply. Prove with `strictMonoOn_of_deriv_pos` that $x^3$ is strictly increasing on $[0, \infty)$ and on $(-\infty, 0]$, and deduce that it is strictly increasing on $\mathbb{R}$.
6. (C) Let $f$ be absolutely monotone on $[0, r)$. Prove that $f^{(n)}(0) \le \frac{n!\, f(x)}{x^n}$ for $0 < x < r$, and deduce that the Taylor series of $f$ at $0$ converges on $[0, r)$.

### Notes and history

The absolutely monotone functions belong to the work of S. Bernstein. The theorem of Bernstein says that such a function on $[0, r)$ is the sum of its Taylor series at $0$. The completely monotone functions, with $(-1)^n f^{(n)} \ge 0$, are the mirror class: $f$ is completely monotone on $(0, \infty)$ if and only if $x \mapsto f(-x)$ is absolutely monotone on $(-\infty, 0)$. The theorem of Bernstein and Widder says that the completely monotone functions on $(0, \infty)$ are the Laplace transforms of positive measures. The book of Widder on the Laplace transform, the reference of the Mathlib module, treats both classes.

### Reference

<?reference?>
