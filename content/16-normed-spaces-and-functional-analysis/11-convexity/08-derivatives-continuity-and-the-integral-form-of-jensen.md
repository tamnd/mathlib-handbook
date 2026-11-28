---
title: Derivatives, continuity and the integral form of Jensen
kind: theory
modules:
  - Mathlib.Analysis.Convex.Deriv
  - Mathlib.Analysis.Convex.Continuous
  - Mathlib.Analysis.Convex.Integral
explains:
  E3: [convexOn_of_deriv2_nonneg, ConvexOn.continuousOn, ConvexOn.map_integral_le]
  E2: []
  E1: auto
families: []
requires: [V07, V13, V16.C01, V16.C03, V16.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Derivatives, continuity and the integral form of Jensen

### Overview

Section 7 of this chapter proves the inequality of Jensen for finite sums. This section proves three further results on convex functions. The first is the test with the second derivative: a function on an interval with $f'' \ge 0$ is convex. The second is automatic continuity: a convex function on an open set of a finite dimensional real normed space is continuous. The third is the inequality of Jensen for integrals: for a probability measure $\mu$, a convex function $g$ and an integrable function $f$, $g(\int f\,d\mu) \le \int g \circ f\,d\mu$.

The three proofs use three different tools. The first uses the mean value theorem of Volume 15. The second uses the maximum principle of Section 7 on a small polytope, and the continuity of linear maps in finite dimension from Chapter 3. The third uses the separation theorem of Hahn and Banach from Chapter 5, Section 3, and the fact that a continuous linear map commutes with the integral, from Volume 18.

### Definitions

The section uses the definitions of Section 7. Two more notions are needed.

**Definition (slope).** For a function $f : \mathbb{R} \to \mathbb{R}$ and $x \ne y$, the *slope* of $f$ between $x$ and $y$ is
$$\operatorname{slope}(f, x, y) = \frac{f(y) - f(x)}{y - x}.$$

The slope is symmetric in $x$ and $y$. It is the slope of the chord from $(x, f(x))$ to $(y, f(y))$. Convexity on an interval is a condition on slopes. Let $x < y < z$ and write $y = ax + bz$ with $a = (z - y)/(z - x)$ and $b = (y - x)/(z - x)$. Then $a, b > 0$, $a + b = 1$, $y - x = b(z - x)$ and $z - y = a(z - x)$. The inequality $f(y) \le a f(x) + b f(z)$ is equivalent to $a(f(y) - f(x)) \le b(f(z) - f(y))$, and division by $ab(z - x) > 0$ makes it
$$\operatorname{slope}(f, x, y) \le \operatorname{slope}(f, y, z). \tag{S}$$
So $f$ is convex on an interval $D$ if and only if (S) holds for all $x < y < z$ in $D$. The library form is `convexOn_iff_slope_mono_adjacent`. For example, $f(x) = |x|$ has the slopes $-1$ to the left of $0$ and $1$ to the right, so (S) holds and $|x|$ is convex.

**Definition (integrable function with values in a set).** Let $(\alpha, \mu)$ be a probability space and let $s$ be a subset of a real Banach space $E$. A function $f : \alpha \to E$ has *values almost everywhere in $s$* if the set of $x$ with $f(x) \notin s$ has measure $0$.

The condition is the form of "$f$ has values in $s$" that does not change when $f$ changes on a null set. The integral $\int f\,d\mu$ is the Bochner integral of Volume 18. For $s$ convex and $f$ a simple function $\sum_i e_i \mathbf{1}_{A_i}$ with disjoint sets $A_i$ of positive measure and $e_i \in s$, the integral is $\sum_i \mu(A_i) e_i$. This is a convex combination, and it lies in $s$ by Section 7. Lemma 4 below extends this to integrable functions for closed convex $s$.

### Theorems and proofs

**Theorem 1 (monotone derivative test).** Let $D \subseteq \mathbb{R}$ be an interval and let $f$ be continuous on $D$ and differentiable on the interior of $D$. If $f'$ is monotone on the interior of $D$, then $f$ is convex on $D$.

*Proof.* Let $x < y < z$ be in $D$. The function $f$ is continuous on $[x, y]$ and differentiable on $(x, y)$, which is in the interior of $D$. By the mean value theorem, $\operatorname{slope}(f, x, y) = f'(\xi)$ for some $\xi \in (x, y)$. In the same way, $\operatorname{slope}(f, y, z) = f'(\eta)$ for some $\eta \in (y, z)$. Then $\xi < y < \eta$, and both points are interior, so $f'(\xi) \le f'(\eta)$. This is (S), so $f$ is convex. $\square$

**Theorem 2 (second derivative test).** Let $D \subseteq \mathbb{R}$ be an interval and let $f$ be continuous on $D$. Suppose that $f$ and $f'$ are differentiable on the interior of $D$, and that $f''(x) \ge 0$ for each $x$ in the interior. Then $f$ is convex on $D$.

::: mathlib
`convexOn_of_deriv2_nonneg` · `Mathlib.Analysis.Convex.Deriv`

`convexOn_of_deriv2_nonneg hD hf hf' hf'' hf''_nonneg : ConvexOn ℝ D f` for `hD : Convex ℝ D`, `ContinuousOn f D`, `DifferentiableOn ℝ f (interior D)`, `DifferentiableOn ℝ (deriv f) (interior D)` and `∀ x ∈ interior D, 0 ≤ deriv^[2] f x`. The second derivative is the iterate `deriv^[2] f` of the function `deriv`. The convex sets of `ℝ` are the intervals, so `Convex ℝ D` is the interval condition.

<?decl convexOn_of_deriv2_nonneg?>
:::

*Proof.* By Theorem 1, it is sufficient to show that $f'$ is monotone on the interior $I$ of $D$. The set $I$ is an open interval. Let $u < v$ be in $I$. The function $f'$ is differentiable on $I$, so it is continuous on $[u, v]$ and differentiable on $(u, v)$. The mean value theorem gives $f'(v) - f'(u) = f''(\zeta)(v - u)$ for some $\zeta \in (u, v)$. Since $f''(\zeta) \ge 0$ and $v - u > 0$, $f'(u) \le f'(v)$. $\square$

The second derivative test gives most of the convex functions of analysis. Section 3 of this chapter lists the library forms for the exponential, the powers and $x \log x$.

**Theorem 3 (continuity of convex functions).** Let $E$ be a finite dimensional real normed space, let $C \subseteq E$ be open and convex, and let $f : C \to \mathbb{R}$ be convex. Then $f$ is continuous on $C$.

::: mathlib
`ConvexOn.continuousOn` · `Mathlib.Analysis.Convex.Continuous`

`ConvexOn.continuousOn hC hf : ContinuousOn f C` for `hC : IsOpen C` and `hf : ConvexOn ℝ C f`, under `[FiniteDimensional ℝ E]`. The library proof goes through `ConvexOn.continuousOn_tfae`, a list of equivalent conditions, and gives the stronger `ConvexOn.locallyLipschitzOn_interior`.

<?decl ConvexOn.continuousOn?>
:::

*Proof.* Fix $x_0 \in C$. The proof has three steps.

*Step 1: a bound above near $x_0$.* Choose a basis $e_1, \dots, e_d$ of $E$ and write $x - x_0 = \sum_i t_i(x) e_i$. The coordinates $t_i$ are linear, so they are continuous by Chapter 3. Since $C$ is open, there is $\delta > 0$ such that the $2d$ points $x_0 \pm \delta e_i$ lie in $C$. Let $P$ be the hull of these points. Then $P \subseteq C$, since $C$ is convex. The set $P$ contains each $x$ with $\sum_i |t_i(x)| \le \delta$: such an $x$ is
$$x = \Bigl(1 - \sum_i \frac{|t_i(x)|}{\delta}\Bigr) x_0 + \sum_i \frac{|t_i(x)|}{\delta}\bigl(x_0 \pm \delta e_i\bigr),$$
with the sign of $t_i(x)$, and $x_0$ is the mean of $x_0 + \delta e_1$ and $x_0 - \delta e_1$. The map $x \mapsto \sum_i |t_i(x)|$ is continuous and is $0$ at $x_0$, so there is $r > 0$ such that the closed ball $B$ of radius $r$ about $x_0$ lies in $P$. By Corollary 4 of Section 7, $f(x) \le M$ on $B$, with $M$ the largest of the $2d$ values $f(x_0 \pm \delta e_i)$.

*Step 2: a bound below.* For $x \in B$, the point $x' = 2x_0 - x$ is also in $B$, and $x_0 = \tfrac12 x + \tfrac12 x'$. So $f(x_0) \le \tfrac12 f(x) + \tfrac12 M$, and $f(x) \ge 2f(x_0) - M$. With $K = M - f(x_0) \ge 0$, this gives $|f(x) - f(x_0)| \le K$ for each $x \in B$.

*Step 3: continuity at $x_0$.* Let $x \ne x_0$ with $\|x - x_0\| \le r$. Put $\lambda = \|x - x_0\|/r \in (0, 1]$ and $y = x_0 + (x - x_0)/\lambda$, so $\|y - x_0\| = r$ and $x = (1 - \lambda)x_0 + \lambda y$. Convexity gives
$$f(x) - f(x_0) \le \lambda\bigl(f(y) - f(x_0)\bigr) \le \lambda K.$$
The point $z = 2x_0 - y$ is in $B$, and $x_0 = \frac{1}{1 + \lambda} x + \frac{\lambda}{1 + \lambda} z$. Convexity gives $(1 + \lambda) f(x_0) \le f(x) + \lambda f(z)$, so
$$f(x_0) - f(x) \le \lambda\bigl(f(z) - f(x_0)\bigr) \le \lambda K.$$
So $|f(x) - f(x_0)| \le K\|x - x_0\|/r$, and $f$ is continuous at $x_0$. Since $C$ is open, $f$ is continuous on $C$. $\square$

The proof of Step 3 shows more: $f$ is Lipschitz near each point of $C$. The hypotheses are needed. On the closed interval $[0, 1]$, the function equal to $0$ on $(0, 1)$ and to $1$ at $0$ and $1$ is convex and is not continuous. In an infinite dimensional normed space, a linear functional that is not continuous is convex.

**Lemma 4 (the integral lies in a closed convex set).** Let $(\alpha, \mu)$ be a probability space, let $s$ be a closed convex subset of a real Banach space $E$, and let $f : \alpha \to E$ be integrable with values almost everywhere in $s$. Then $\int f\,d\mu \in s$.

*Proof.* The set $s$ is not empty, since $\mu(\alpha) = 1$ and $f(x) \in s$ for almost every $x$. Put $p = \int f\,d\mu$ and suppose that $p \notin s$. By the separation theorem of Chapter 5, Section 3, for a point and a closed convex set, there are a continuous linear functional $\varphi$ and a real number $u$ with $\varphi(p) < u$ and $u < \varphi(y)$ for each $y \in s$. A continuous linear map commutes with the integral, so
$$\varphi(p) = \int \varphi(f(x))\,d\mu(x) \ge \int u\,d\mu = u,$$
since $\varphi(f(x)) > u$ for almost every $x$ and $\mu(\alpha) = 1$. This contradicts $\varphi(p) < u$. So $p \in s$. $\square$

In the library this is `Convex.integral_mem`. Its proof in Mathlib does not use separation. It approximates $f$ by simple functions with values in $s$, whose integrals are convex combinations, and it uses that $s$ is closed.

**Theorem 5 (inequality of Jensen for integrals).** Let $(\alpha, \mu)$ be a probability space, let $s$ be a closed convex subset of a real Banach space $E$, and let $g : E \to \mathbb{R}$ be convex and continuous on $s$. Let $f : \alpha \to E$ be integrable with values almost everywhere in $s$, and suppose that $g \circ f$ is integrable. Then
$$g\Bigl(\int f\,d\mu\Bigr) \le \int g(f(x))\,d\mu(x).$$

::: mathlib
`ConvexOn.map_integral_le` · `Mathlib.Analysis.Convex.Integral`

`hg.map_integral_le hgc hsc hfs hfi hgi : g (∫ x, f x ∂μ) ≤ ∫ x, g (f x) ∂μ` for `hg : ConvexOn ℝ s g`, `hgc : ContinuousOn g s`, `hsc : IsClosed s`, `hfs : ∀ᵐ x ∂μ, f x ∈ s`, and the two integrability conditions, under `[IsProbabilityMeasure μ]` and `[CompleteSpace E]`. It is the case of `ConvexOn.map_average_le` where the average is the integral.

<?decl ConvexOn.map_integral_le?>
:::

*Proof.* Let $A = \{(y, t) \in E \times \mathbb{R} : y \in s,\ g(y) \le t\}$, the epigraph of $g$ over $s$. It is convex by Section 7. It is closed: if $(y_n, t_n) \to (y, t)$ with $(y_n, t_n) \in A$, then $y \in s$ because $s$ is closed, and $g(y_n) \to g(y)$ because $g$ is continuous on $s$, so $g(y) \le t$. The function $F(x) = (f(x), g(f(x)))$ with values in the Banach space $E \times \mathbb{R}$ is integrable, its values are almost everywhere in $A$, and $\int F\,d\mu = \bigl(\int f\,d\mu, \int g \circ f\,d\mu\bigr)$, since the two projections are continuous and linear. By Lemma 4, this point is in $A$. This is the claim. $\square$

### Examples

**Example (the exponential and the logarithm).** The exponential has $\exp'' = \exp > 0$, so it is convex on $\mathbb{R}$ by Theorem 2. The function $-\log$ on $(0, \infty)$ has the second derivative $1/x^2 > 0$, so $\log$ is concave. The function $x \log x$ on $[0, \infty)$, with the value $0$ at $0$, is continuous, and on $(0, \infty)$ its second derivative is $1/x > 0$. So it is convex on $[0, \infty)$. Theorem 2 asks for continuity on $D$ and for derivatives only on the interior, so the end point $0$ is no problem.

**Example (a convex function without a second derivative).** The function $|x|$ is convex on $\mathbb{R}$ by the slope test, but it is not differentiable at $0$. So Theorem 2 is a sufficient condition, and not a necessary one. The function $x^4$ has $f''(0) = 0$, and it is convex by Theorem 2. The function $x^3$ has $f''(x) = 6x < 0$ for $x < 0$, and Theorem 2 applies only on $[0, \infty)$.

**Example (a norm in finite dimension).** Let $\|\cdot\|'$ be any norm on $\mathbb{R}^d$. It is convex, so Theorem 3 gives that it is continuous for the Euclidean norm. Chapter 3 proves this fact in another way, as part of the equivalence of norms in finite dimension.

**Example (mean and variance).** Let $f$ be a real random variable with $\int f^2\,d\mu < \infty$. Theorem 5 with $g(y) = y^2$ and $s = \mathbb{R}$ gives $\bigl(\int f\,d\mu\bigr)^2 \le \int f^2\,d\mu$. The difference is the variance of $f$. With $g = \exp$ and an $f$ with $\int e^{f}\,d\mu < \infty$, the theorem gives $\exp\bigl(\int f\,d\mu\bigr) \le \int e^{f}\,d\mu$.

**Example (the norm of an integral).** Let $f : \alpha \to E$ be integrable. The norm $g(y) = \|y\|$ is convex and continuous on $E$, so Theorem 5 gives $\|\int f\,d\mu\| \le \int \|f\|\,d\mu$ for a probability measure.

### The library around it

The file `Mathlib.Analysis.Convex.Deriv` has Theorem 1 as `MonotoneOn.convexOn_of_deriv`, the strict form `StrictMonoOn.strictConvexOn_of_deriv`, and the concave form `concaveOn_of_deriv2_nonpos`. The converse direction `ConvexOn.monotoneOn_deriv` says that the derivative of a differentiable convex function is monotone. The slope criterion (S) is `convexOn_iff_slope_mono_adjacent` in `Mathlib.Analysis.Convex.Slope`.

The file `Mathlib.Analysis.Convex.Continuous` has `ConvexOn.continuousOn_interior` for a convex set that is not open, and `ConvexOn.lipschitzOnWith_of_abs_le`, which is the Lipschitz bound of Step 3 in a general normed space. The lemma `ConvexOn.isBoundedUnder_abs` is Step 2. The finite dimensional hypothesis enters only in Step 1, which gives the bound above.

The file `Mathlib.Analysis.Convex.Integral` has Lemma 4 as `Convex.integral_mem`, the forms with averages `Convex.average_mem` and `ConvexOn.map_average_le`, the form with the epigraph `ConvexOn.average_mem_epigraph`, and the concave form `ConcaveOn.le_map_integral`. The strict form `StrictConvexOn.ae_eq_const_or_map_average_lt` says that equality in Theorem 5 for a strictly convex $g$ holds only if $f$ is constant almost everywhere. The commuting of a continuous linear map with the integral is `ContinuousLinearMap.integral_comp_comm`.

### Exercises

1. (A) Use Theorem 2 to show that $x \mapsto x^p$ is convex on $[0, \infty)$ for each real $p \ge 1$.
2. (A) Use Theorem 2 to show that $x \mapsto \log(1 + e^x)$ is convex on $\mathbb{R}$.
3. (A) Let $f$ be convex and differentiable on an open interval $I$. Show that $f(y) \ge f(x) + f'(x)(y - x)$ for $x, y \in I$.
4. (A) Let $\mu$ be a probability measure and $f > 0$ with $f$ and $\log f$ integrable. Show that $\int \log f\,d\mu \le \log \int f\,d\mu$.
5. (B) Show that the converse of Theorem 1 holds: if $f$ is convex and differentiable on an open interval, then $f'$ is monotone.
6. (B) Let $f$ be convex on an open convex set $C$ of a real normed space, and suppose that $f$ is bounded above on a ball in $C$. Show that $f$ is continuous on $C$, without the finite dimensional hypothesis.
7. (B) Let $\mu$ be a probability measure and let $f$ be integrable with values almost everywhere in $s = (0, 1]$. Show that $\int f\,d\mu \in s$, although $s$ is not closed. Use that a function that is positive almost everywhere has a positive integral.
8. (C) Let $f$ be convex on an open interval $I$. Show that $f$ has a right derivative at each point of $I$, that it is monotone, and that $f$ is differentiable at all but countably many points of $I$.

### Notes and history

The tests with derivatives, the continuity of convex functions in finite dimension and the inequality of Jensen are classical. The proof of Lemma 4 by separation is a standard route in functional analysis. Mathlib uses the route by simple functions, which needs no Hahn and Banach theorem. The file `Mathlib.Analysis.Convex.Deriv` has the authors Sébastien Gouëzel, Yury Kudryashov and David Loeffler, the file `Mathlib.Analysis.Convex.Continuous` has the authors Yaël Dillies and Zichen Wang, and the file `Mathlib.Analysis.Convex.Integral` has the author Yury Kudryashov.

### Reference

<?reference?>
