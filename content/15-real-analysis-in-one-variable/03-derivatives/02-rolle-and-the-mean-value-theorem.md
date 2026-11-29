---
title: Rolle's theorem and the mean value theorem
kind: theory
modules:
  - Mathlib.Analysis.Calculus.LocalExtr.Basic
  - Mathlib.Analysis.Calculus.LocalExtr.Rolle
  - Mathlib.Analysis.Calculus.Deriv.MeanValue
  - Mathlib.Analysis.Calculus.MeanValue
  - Mathlib.Analysis.Calculus.Darboux
explains:
  E3: [IsLocalMax.hasDerivAt_eq_zero, exists_hasDerivAt_eq_zero, exists_hasDerivAt_eq_slope, exists_ratio_hasDerivAt_eq_ratio_slope, IsLocalExtr.deriv_eq_zero, IsLocalExtr.fderiv_eq_zero, IsLocalMin.fderiv_eq_zero, exists_deriv_eq_zero, exists_deriv_eq_slope, exists_ratio_deriv_eq_ratio_slope]
  E2: [monotoneOn_of_deriv_nonneg, strictMonoOn_of_deriv_pos, is_const_of_deriv_eq_zero, Convex.norm_image_sub_le_of_norm_deriv_le]
  E1: auto
lower:
  monotoneOn_of_deriv_nonneg: "part 1 of Theorem (Monotonicity from the derivative)"
families: []
requires: [V02, V13, V15.C01, V15.C02]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Rolle's theorem and the mean value theorem

### Overview

The derivative is defined at one point, but its main use is global: the sign of $f'$ on an interval tells whether $f$ increases, and a bound on $|f'|$ tells how far $f$ can move. The bridge is the mean value theorem: the slope $\frac{f(b) - f(a)}{b - a}$ is the value of $f'$ at some interior point. The proof needs the completeness of $\mathbb{R}$, through the extreme value theorem of Chapter 2. The section proves the theorems of Fermat, Rolle, Lagrange and Cauchy, the consequences for monotonicity, and Darboux's theorem. Section 3 uses the theorem of Cauchy for l'Hôpital's rule.

### Definitions

**Definition (Local extremum).** The point $c$ is a *local maximum* of $f$ if there is $\delta > 0$ with $f(x) \le f(c)$ for all $x$ with $|x - c| < \delta$, and a *local minimum* if $f(x) \ge f(c)$ for these $x$. A *local extremum* is one of the two.

A local extremum is an interior notion. A maximum of $f$ on $[a, b]$ at the end point $a$ is not a local maximum in this sense. For example $f(x) = x$ on $[0, 1]$ has its maximum at $1$ and $f'(1) = 1 \neq 0$.

::: mathlib
`IsLocalMax` · `Mathlib.Topology.Order.LocalExtr`

`IsLocalMax f a` means `∀ᶠ x in 𝓝 a, f x ≤ f a`. It is defined in Volume 13 for any topological space and preorder. The forms `IsLocalMin` and `IsLocalExtr` are similar.

<?decl IsLocalMax?>
:::

**Definition (Fréchet derivative of a real function).** Let $E$ be a real normed space, $f : E \to \mathbb{R}$ and $a \in E$. A continuous linear map $L : E \to \mathbb{R}$ is the *Fréchet derivative* of $f$ at $a$ if
$$f(a + h) = f(a) + L(h) + r(h), \qquad \frac{|r(h)|}{\|h\|} \to 0 \text{ as } h \to 0.$$

This is the linear approximation form of Section 1 with a vector $h$ in place of the number $x - a$. For $E = \mathbb{R}$ the map $L$ is $h \mapsto f'(a) h$. For $E = \mathbb{R}^2$ and $f(x, y) = x^2 + y^2$ at $a = (1, 0)$, the map $L(h_1, h_2) = 2h_1$ works: $f(1 + h_1, h_2) = 1 + 2h_1 + (h_1^2 + h_2^2)$, and the rest is $\|h\|^2$. Volume 17 develops this derivative. In Mathlib, `fderiv ℝ f a` is $L$ when it exists and the junk value $0$ otherwise (`fderiv_zero_of_not_differentiableAt`), as `deriv` is in Section 1.

**Definition (Monotone function).** A function $f$ on an interval $I$ is *increasing* if $x \le y$ implies $f(x) \le f(y)$, and *strictly increasing* if $x < y$ implies $f(x) < f(y)$. In Mathlib these are `MonotoneOn f I` and `StrictMonoOn f I` (Volume 4).

### Theorems and proofs

**Theorem (Fermat).** If $f$ has a local extremum at $c$ and is differentiable at $c$, then $f'(c) = 0$.

*Proof.* Let $c$ be a local maximum; for a minimum use $-f$. Choose $\delta > 0$ with $f(x) \le f(c)$ for $|x - c| < \delta$. For $c < x < c + \delta$ the slope $\frac{f(x) - f(c)}{x - c}$ has numerator $\le 0$ and denominator $> 0$, so it is $\le 0$, and its limit gives $f'(c) \le 0$. For $c - \delta < x < c$ the denominator is $< 0$, the slope is $\ge 0$, and $f'(c) \ge 0$. So $f'(c) = 0$. $\square$

The converse fails: $x^3$ has derivative $0$ at $0$ and no local extremum there.

::: mathlib
`IsLocalMax.hasDerivAt_eq_zero` · `Mathlib.Analysis.Calculus.LocalExtr.Basic`

`IsLocalMax f a → HasDerivAt f f' a → f' = 0`, with the forms `IsLocalMin.hasDerivAt_eq_zero` and `IsLocalExtr.hasDerivAt_eq_zero`. Mathlib proves the Fréchet form `IsLocalMax.hasFDerivAt_eq_zero` first and gets this one as a special case.

<?decl IsLocalMax.hasDerivAt_eq_zero?>
:::

**Theorem (Fermat for the derivative function).** If $f : \mathbb{R} \to \mathbb{R}$ has a local extremum at $a$, then $\operatorname{deriv} f\, a = 0$. No differentiability is assumed.

*Proof.* If $f$ is differentiable at $a$, then $\operatorname{deriv} f\, a = f'(a) = 0$ by Fermat's theorem. If $f$ is not differentiable at $a$, then $\operatorname{deriv} f\, a = 0$ by the junk value of Section 1. $\square$

::: mathlib
`IsLocalExtr.deriv_eq_zero` · `Mathlib.Analysis.Calculus.LocalExtr.Basic`

The statement `IsLocalExtr f a → deriv f a = 0`, with the forms `IsLocalMax.deriv_eq_zero` and `IsLocalMin.deriv_eq_zero`. The case split of the proof is the case split of the Mathlib proof.

<?decl IsLocalExtr.deriv_eq_zero?>
:::

**Theorem (Fermat in a normed space).** Let $E$ be a real normed space, and let $f : E \to \mathbb{R}$ have a local minimum or a local maximum at $a$. If $f$ has the Fréchet derivative $L$ at $a$, then $L = 0$. So in every case $\operatorname{fderiv} f\, a = 0$.

*Proof.* Let $a$ be a local minimum; for a maximum apply the argument to $-f$. Fix $v \in E$ with $v \ne 0$, and put $\varphi(t) = f(a + tv)$ for real $t$. For small $|t|$, $a + tv$ is near $a$, so $\varphi(t) \ge \varphi(0)$, and $\varphi$ has a local minimum at $0$. With $h = tv$ and $\|h\| = |t|\,\|v\|$,
$$\frac{\varphi(t) - \varphi(0)}{t} = L(v) + \frac{r(tv)}{t}, \qquad \left| \frac{r(tv)}{t} \right| = \frac{|r(tv)|}{\|tv\|}\, \|v\| \to 0.$$
So $\varphi'(0) = L(v)$, and Fermat's theorem gives $L(v) = 0$. Also $L(0) = 0$ by linearity. So $L = 0$. If $f$ has no Fréchet derivative at $a$, then $\operatorname{fderiv} f\, a$ is the junk value $0$. $\square$

The proof reduces the vector case to lines through $a$. It also shows that each directional derivative vanishes at an extremum.

::: mathlib
`IsLocalMin.fderiv_eq_zero` · `Mathlib.Analysis.Calculus.LocalExtr.Basic`

The statement `IsLocalMin f a → fderiv ℝ f a = 0` for `f : E → ℝ` on a real normed space `E`, with no differentiability hypothesis because of the junk value. The form with a given derivative is `IsLocalMin.hasFDerivAt_eq_zero`. Mathlib proves it with tangent cones, which also give a version for extrema within a set.

<?decl IsLocalMin.fderiv_eq_zero?>
:::

::: mathlib
`IsLocalExtr.fderiv_eq_zero` · `Mathlib.Analysis.Calculus.LocalExtr.Basic`

The same for a local extremum, `IsLocalExtr f a → fderiv ℝ f a = 0`. It splits into `IsLocalMin.fderiv_eq_zero` and `IsLocalMax.fderiv_eq_zero`.

<?decl IsLocalExtr.fderiv_eq_zero?>
:::

**Theorem (Rolle).** Let $a < b$, $f$ continuous on $[a, b]$, differentiable on $(a, b)$, and $f(a) = f(b)$. Then $f'(c) = 0$ for some $c \in (a, b)$.

*Proof.* By the extreme value theorem there are $p, q \in [a, b]$ with $f(p) \le f(x) \le f(q)$ on $[a, b]$. If $p$ and $q$ are both end points, then $f(p) = f(q) = f(a)$, so $f$ is constant and $f' = 0$ on $(a, b)$. Otherwise one of them, $c$, lies in $(a, b)$. Since $(a, b)$ is a neighbourhood of $c$, $c$ is a local extremum, and Fermat's theorem gives $f'(c) = 0$. $\square$

::: mathlib
`exists_hasDerivAt_eq_zero` · `Mathlib.Analysis.Calculus.LocalExtr.Rolle`

From `a < b`, `ContinuousOn f (Icc a b)`, `f a = f b` and `∀ x ∈ Ioo a b, HasDerivAt f (f' x) x` it gives `∃ c ∈ Ioo a b, f' c = 0`. The variant `exists_hasDerivAt_eq_zero'` replaces continuity on `Icc a b` by equal limits at `a` and `b`.

<?decl exists_hasDerivAt_eq_zero?>
:::

**Theorem (Rolle for the derivative function).** Let $a < b$, $f$ continuous on $[a, b]$, and $f(a) = f(b)$. Then $\operatorname{deriv} f\, c = 0$ for some $c \in (a, b)$. No differentiability is assumed.

*Proof.* By the extreme value theorem there are $p, q \in [a, b]$ with $f(p) \le f(x) \le f(q)$ for $x \in [a, b]$. If $p$ or $q$ lies in $(a, b)$, call it $c$. If both are end points, then $f(p) = f(q) = f(a)$, so $f$ is constant on $[a, b]$; put $c = \frac{a + b}{2}$. In each case $f(c)$ is the maximum or the minimum of $f$ on $[a, b]$, and $(a, b)$ is a neighbourhood of $c$, so $c$ is a local extremum. Fermat for the derivative function gives $\operatorname{deriv} f\, c = 0$. $\square$

The point $c$ is a critical point only when $f$ is differentiable at $c$, as the box below says.

::: mathlib
`exists_deriv_eq_zero` · `Mathlib.Analysis.Calculus.LocalExtr.Rolle`

The `deriv` form has no differentiability hypothesis. If `f` is not differentiable at an interior point `c`, then `deriv f c = 0` by the junk value, and `c` satisfies the conclusion. So the point may be a corner, not a critical point.

<?decl exists_deriv_eq_zero?>
:::

**Theorem (Mean value theorem, Lagrange).** Let $a < b$, $f$ continuous on $[a, b]$ and differentiable on $(a, b)$. Then there is $c \in (a, b)$ with $f'(c) = \frac{f(b) - f(a)}{b - a}$.

*Proof.* Let $s$ be this slope and $h(x) = f(x) - f(a) - s(x - a)$. Then $h$ satisfies the hypotheses of Rolle, with $h(a) = 0 = h(b)$ and $h' = f' - s$. Rolle gives $c$ with $h'(c) = 0$, that is $f'(c) = s$. $\square$

::: mathlib
`exists_hasDerivAt_eq_slope` · `Mathlib.Analysis.Calculus.Deriv.MeanValue`

`∃ c ∈ Ioo a b, f' c = (f b - f a) / (b - a)` under the hypotheses of the theorem. Mathlib derives it from the Cauchy form with `g = id`. The `deriv` form `exists_deriv_eq_slope` needs `DifferentiableOn ℝ f (Ioo a b)`. For vector valued functions there is no such point in general, and Mathlib has only inequalities.

<?decl exists_hasDerivAt_eq_slope?>
:::

**Theorem (Mean value theorem, Cauchy).** Let $a < b$ and $f, g$ continuous on $[a, b]$ and differentiable on $(a, b)$. Then there is $c \in (a, b)$ with
$$\big(g(b) - g(a)\big) f'(c) = \big(f(b) - f(a)\big) g'(c).$$
If also $g' \neq 0$ on $(a, b)$, then $g(b) \neq g(a)$ and $\frac{f'(c)}{g'(c)} = \frac{f(b) - f(a)}{g(b) - g(a)}$.

*Proof.* Let $h(x) = (g(b) - g(a)) f(x) - (f(b) - f(a)) g(x)$. Expanding gives $h(a) = g(b) f(a) - f(b) g(a) = h(b)$. Rolle gives $c \in (a, b)$ with $0 = h'(c) = (g(b) - g(a)) f'(c) - (f(b) - f(a)) g'(c)$. If $g' \neq 0$ on $(a, b)$ and $g(b) = g(a)$, Rolle for $g$ gives a zero of $g'$, which is excluded. So $g(b) - g(a) \neq 0$ and $g'(c) \neq 0$, and division gives the second claim. $\square$

With $g(x) = x$ this is the theorem of Lagrange. Applying Lagrange to $f$ and $g$ separately does not prove it, because the two points $c_1$ and $c_2$ differ.

::: mathlib
`exists_ratio_hasDerivAt_eq_ratio_slope` · `Mathlib.Analysis.Calculus.Deriv.MeanValue`

The cross multiplied form `(g b - g a) * f' c = (f b - f a) * g' c`, which needs no hypothesis on `g'`.

<?decl exists_ratio_hasDerivAt_eq_ratio_slope?>
:::

**Theorem (The mean value theorems for the derivative function).** Let $a < b$, and let $f$ and $g$ be continuous on $[a, b]$ and differentiable on $(a, b)$. Then there are $c, c' \in (a, b)$ with
$$\operatorname{deriv} f\, c = \frac{f(b) - f(a)}{b - a}, \qquad \big(g(b) - g(a)\big)\operatorname{deriv} f\, c' = \big(f(b) - f(a)\big)\operatorname{deriv} g\, c'.$$

*Proof.* Each point $x \in (a, b)$ has a neighbourhood inside the open interval $(a, b)$, so $f$ and $g$ are differentiable at $x$, with the derivatives $\operatorname{deriv} f\, x$ and $\operatorname{deriv} g\, x$. The theorem of Lagrange with $f' = \operatorname{deriv} f$ gives $c$, and the theorem of Cauchy with $f' = \operatorname{deriv} f$ and $g' = \operatorname{deriv} g$ gives $c'$. $\square$

Here the differentiability is necessary, in contrast with Rolle. The second counterexample below shows why.

::: mathlib
`exists_deriv_eq_slope` · `Mathlib.Analysis.Calculus.Deriv.MeanValue`

The statement `∃ c ∈ Ioo a b, deriv f c = (f b - f a) / (b - a)` under `a < b`, `ContinuousOn f (Icc a b)` and `DifferentiableOn ℝ f (Ioo a b)`. The function `f` is an explicit argument. The step from `DifferentiableOn` on the open interval to `DifferentiableAt` is `DifferentiableOn.differentiableAt`.

<?decl exists_deriv_eq_slope?>
:::

::: mathlib
`exists_ratio_deriv_eq_ratio_slope` · `Mathlib.Analysis.Calculus.Deriv.MeanValue`

The Cauchy form `∃ c ∈ Ioo a b, (g b - g a) * deriv f c = (f b - f a) * deriv g c`, with continuity on `Icc a b` and differentiability on `Ioo a b` for both functions. As in the `HasDerivAt` form, the cross multiplied equation needs no hypothesis on `deriv g`.

<?decl exists_ratio_deriv_eq_ratio_slope?>
:::

**Theorem (Monotonicity from the derivative).** Let $f$ be continuous on an interval $I$ and differentiable at each interior point $x$ of $I$.

1. If $f'(x) \ge 0$ for each such $x$, then $f$ is increasing on $I$.
2. If $f'(x) > 0$ for each such $x$, then $f$ is strictly increasing on $I$.
3. If $f'(x) = 0$ for each such $x$, then $f$ is constant on $I$.
4. If $|f'(x)| \le M$ for each such $x$, then $|f(y) - f(x)| \le M |y - x|$ for $x, y \in I$.

*Proof.* Let $x < y$ in $I$. Then $[x, y] \subseteq I$ because $I$ is an interval, and $(x, y)$ consists of interior points. The mean value theorem gives $c \in (x, y)$ with $f(y) - f(x) = f'(c)(y - x)$. Since $y - x > 0$, the sign of $f(y) - f(x)$ is the sign of $f'(c)$, which gives parts 1 to 3, and $|f(y) - f(x)| = |f'(c)|\,|y - x| \le M|y - x|$ gives part 4. $\square$

The interval is needed: on $\mathbb{R} \setminus \{0\}$ the function $-1$ for $x < 0$ and $1$ for $x > 0$ has derivative $0$ and is not constant.

::: mathlib
`monotoneOn_of_deriv_nonneg` · `Mathlib.Analysis.Calculus.Deriv.MeanValue`

Part 1 on a convex set `D`, with `ContinuousOn f D`, `DifferentiableOn ℝ f (interior D)` and `0 ≤ deriv f x` on `interior D`. Differentiability is needed: the junk value `0` satisfies `0 ≤ deriv f x`.

<?decl monotoneOn_of_deriv_nonneg?>
:::

::: mathlib
`strictMonoOn_of_deriv_pos` · `Mathlib.Analysis.Calculus.Deriv.MeanValue`

Part 2, with no differentiability hypothesis: `0 < deriv f x` forces `deriv f x ≠ 0`, so `f` is differentiable at `x`.

<?decl strictMonoOn_of_deriv_pos?>
:::

::: mathlib
`is_const_of_deriv_eq_zero` · `Mathlib.Analysis.Calculus.MeanValue`

Part 3 on the whole line: `Differentiable 𝕜 f → (∀ x, deriv f x = 0) → ∀ x y, f x = f y`.

<?decl is_const_of_deriv_eq_zero?>
:::

::: mathlib
`Convex.norm_image_sub_le_of_norm_deriv_le` · `Mathlib.Analysis.Calculus.MeanValue`

Part 4 on a convex set, for values in any normed space: if `‖deriv f x‖ ≤ C` on `s`, then `‖f y - f x‖ ≤ C * ‖y - x‖`. Its proof does not use the mean value equality, which fails for vector values.

<?decl Convex.norm_image_sub_le_of_norm_deriv_le?>
:::

**Theorem (Darboux).** Let $f$ be differentiable on $[a, b]$, with one-sided derivatives at the end points. If $m$ lies strictly between $f'(a)$ and $f'(b)$, then $f'(c) = m$ for some $c \in (a, b)$.

*Proof.* Let $f'(a) < m < f'(b)$; for the other order use $-f$ and $-m$. Let $g(x) = f(x) - mx$, so $g'(a) < 0 < g'(b)$. By the extreme value theorem $g$ has a minimum on $[a, b]$ at some $c$. Since the right derivative $g'(a)$ is negative, the slope $\frac{g(x) - g(a)}{x - a}$ is negative for $x$ close to $a$ on the right, so $g(x) < g(a)$ there, and $c \neq a$. In the same way $g'(b) > 0$ gives $g(x) < g(b)$ for $x$ close to $b$ on the left, and $c \neq b$. So $c \in (a, b)$ is a local minimum, and Fermat gives $g'(c) = 0$. $\square$

So a function with a jump, such as the sign function, is not a derivative on an interval, while the discontinuous derivative of $x^2 \sin(1/x)$ still has the intermediate value property.

Section 6 of this chapter proves the Mathlib forms of this theorem in full: `exists_hasDerivWithinAt_eq_of_gt_of_lt`, its three companions, and the statements `Convex.image_deriv` and `Set.OrdConnected.image_deriv` on the image of a derivative.

### Examples

**Example (A Lipschitz bound for the sine).** The derivative of $\sin$ is $\cos$, and $|\cos t| \le 1$ (Chapter 6). Part 4 on $\mathbb{R}$ gives $|\sin x - \sin y| \le |x - y|$, and with $y = 0$, $|\sin x| \le |x|$. In Mathlib this is `Real.abs_sin_sub_sin_le`.

**Example (An estimate of a square root).** The mean value theorem for $\sqrt{x}$ on $[100, 101]$ gives $c \in (100, 101)$ with $\sqrt{101} - 10 = \frac{1}{2\sqrt c}$. Since $10 < \sqrt c < 11$, $10.045 < \sqrt{101} < 10.05$.

**Example (Exactly one root).** Let $p(x) = x^3 + x - 1$. Since $p(0) < 0 < p(1)$, $p$ has a root in $(0, 1)$. Since $p'(x) = 3x^2 + 1 > 0$, $p$ is strictly increasing by part 2, and it has no other root.

**Counterexample (Rolle without differentiability).** The function $|x|$ on $[-1, 1]$ is continuous with equal values at $\pm 1$, but its derivative is $\pm 1$ where it exists. So no $c$ has $f'(c) = 0$. The lemma `exists_deriv_eq_zero` still gives $c = 0$, the junk value.

**Counterexample (Rolle without continuity at an end point).** Let $f(x) = x$ on $[0, 1)$ and $f(1) = 0$. Then $f(0) = f(1)$ and $f' = 1$ on $(0, 1)$. The proof fails at the extreme value theorem: $f$ has no maximum on $[0, 1]$.

**Example (Fermat in the plane).** Let $f(x, y) = x^2 + 2y^2$ on $\mathbb{R}^2$. It has a minimum at $0$, and indeed $f(h) = 0 + 0 + (h_1^2 + 2h_2^2)$ with $|r(h)| \le 2\|h\|^2$, so the Fréchet derivative at $0$ is $0$. The function $g(x, y) = x^2 - y^2$ also has the Fréchet derivative $0$ at $0$, and it has no extremum there: $g(t, 0) > 0 > g(0, t)$ for $t \ne 0$. So the converse of Fermat fails in the plane too.

**Example (The mean value theorems for $\operatorname{deriv}$).** For $f(x) = x^2$ on $[1, 3]$ the slope is $\frac{9 - 1}{2} = 4$, and $\operatorname{deriv} f\, c = 2c = 4$ gives $c = 2$. For $f(x) = x^3$ and $g(x) = x^2$ on $[0, 1]$, the Cauchy form asks for $1 \cdot 3c^2 = 1 \cdot 2c$, so $c = \frac23$.

**Counterexample (The mean value theorem without differentiability).** Let $f(x) = |x|$ on $[-1, 2]$. The slope is $\frac{2 - 1}{3} = \frac13$. The values of $\operatorname{deriv} f$ are $-1$ on $(-1, 0)$, $1$ on $(0, 2)$, and the junk value $0$ at $0$. None is $\frac13$. So `exists_deriv_eq_slope` needs its differentiability hypothesis, while the `deriv` form of Rolle does not.

### The library around it

The real mean value theorems are in `Mathlib.Analysis.Calculus.Deriv.MeanValue`, and the inequalities for vector valued functions are in `Mathlib.Analysis.Calculus.MeanValue`. The names follow the pattern `exists_<form>_eq_<conclusion>`, and the monotonicity results come in the families `monotoneOn_of_deriv_nonneg`, `antitoneOn_of_deriv_nonpos`, `strictMonoOn_of_deriv_pos` and `strictAntiOn_of_deriv_neg`, each with a global form without `On`. The file `Mathlib.Analysis.Calculus.Monotone` proves the theorem of Lebesgue that a monotone function is differentiable almost everywhere.

Common errors of a learner:

- Applying Fermat's theorem at an end point of the interval.
- Forgetting continuity on the closed interval $[a, b]$ in Rolle and in the mean value theorem.
- Concluding that $f$ is constant from $f' = 0$ on a set that is not an interval.
- Treating the point of the `deriv` form of Rolle's theorem as a critical point.

### Exercises

1. (A) Find the point $c$ of the mean value theorem for $x^3$ on $[0, 2]$.
2. (A) Show that $x^5 + 3x + 1$ has exactly one real root.
3. (A) Show that $|\sqrt{x} - \sqrt{y}| \le \frac{1}{2}|x - y|$ for $x, y \ge 1$.
4. (B) Let $f$ be twice differentiable on $[a, b]$ with $f(a) = f(b) = f(c) = 0$ for some $c \in (a, b)$. Show that $f''(\xi) = 0$ for some $\xi \in (a, b)$.
5. (B) Let $f$ be continuous on $[a, b]$, differentiable on $(a, b)$, and $f'(x) \to L$ as $x \to a^+$. Show that the right derivative of $f$ at $a$ is $L$. Hint: the mean value theorem on $[a, x]$.
6. (C) Let $\gamma(t) = (\cos t, \sin t)$ on $[0, 2\pi]$. Show that no $c$ has $2\pi\gamma'(c) = \gamma(2\pi) - \gamma(0)$. Hint: $|\gamma'(c)| = 1$.
7. (C) Let $f$ be differentiable on an interval with $f'$ increasing. Show that $f$ is convex. Hint: compare the slopes on $[x, z]$ and $[z, y]$ by the mean value theorem.
8. (B) Let $f(x, y) = x^4 + y^4 - 4xy$ on $\mathbb{R}^2$. Use Fermat in a normed space to find the candidates for local extrema. Hint: the directional derivatives along $(1, 0)$ and $(0, 1)$ vanish.


### Notes and history

Rolle stated his theorem for polynomials in 1691 with an algebraic proof. The mean value theorem is in Lagrange's *Théorie des fonctions analytiques* (1797), the form with two functions in Cauchy (1823), and Darboux's theorem in a memoir of 1875. In Mathlib, `Mathlib.Analysis.Calculus.Deriv.MeanValue` has the authors Yury Kudryashov and Sébastien Gouëzel, and `Mathlib.Analysis.Calculus.Darboux` the author Yury Kudryashov.

### Reference

<?reference?>
