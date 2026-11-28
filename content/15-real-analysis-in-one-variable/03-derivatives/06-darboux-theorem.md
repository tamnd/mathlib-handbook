---
title: Darboux's theorem
kind: theory
modules:
  - Mathlib.Analysis.Calculus.Darboux
explains:
  E3: [exists_hasDerivWithinAt_eq_of_gt_of_lt, exists_hasDerivWithinAt_eq_of_lt_of_gt, exists_hasDerivWithinAt_eq_of_ge_of_le, exists_hasDerivWithinAt_eq_of_le_of_ge, Set.OrdConnected.image_hasDerivWithinAt, Set.OrdConnected.image_derivWithin, Set.OrdConnected.image_deriv, Convex.image_hasDerivWithinAt, Convex.image_derivWithin, Convex.image_deriv]
  E2: []
  E1: auto
families: []
requires: [V02, V13, V15.C01, V15.C02]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Darboux's theorem

### Overview

A continuous function on an interval takes every value between two of its values. This is the intermediate value theorem of Chapter 2. A derivative need not be continuous, but it has the same property: if $f$ is differentiable on an interval, then $f'$ takes every value between two of its values. This is Darboux's theorem. Section 2 of this chapter states it and gives a short proof. This section proves it in the forms of the Mathlib file `Mathlib.Analysis.Calculus.Darboux`: four forms on a closed interval $[a, b]$, with strict or non-strict bounds and with the two orders of $f'(a)$ and $f'(b)$, and six forms on the image of a set, for the predicate `HasDerivWithinAt` and for the functions `derivWithin` and `deriv`. The proofs use only the extreme value theorem of Chapter 2 and Fermat's theorem of Section 2.

### Definitions

The image forms need a name for the sets that have no gaps.

**Definition (Order connected set).** A set $s \subseteq \mathbb{R}$ is order connected if for all $x, y \in s$ with $x \le y$, the interval $[x, y]$ is a subset of $s$.

::: mathlib
`Set.OrdConnected` · `Mathlib.Order.Interval.Set.Defs`

A class on a set in any preorder. The field `Set.OrdConnected.out` gives `Set.Icc x y ⊆ s` for `x ∈ s` and `y ∈ s`.

<?decl Set.OrdConnected?>
:::

In $\mathbb{R}$ the order connected sets are exactly the intervals of all kinds: open, closed, half open, bounded or not, a single point, and the empty set. A set $s \subseteq \mathbb{R}$ is convex if $tx + (1 - t)y \in s$ for $x, y \in s$ and $t \in [0, 1]$. The points $tx + (1 - t)y$ for $t \in [0, 1]$ are exactly the points of the segment between $x$ and $y$, so in $\mathbb{R}$ a set is convex if and only if it is order connected. Mathlib states this as `convex_iff_ordConnected`, with the two directions `Convex.ordConnected` and `Set.OrdConnected.convex`.

**Example.** The sets $(0, 1]$, $[2, \infty)$, $\{3\}$ and $\emptyset$ are order connected. The set $[0, 1] \cup [2, 3]$ is not: it contains $1$ and $2$, but not $\frac32$.

**Counterexample.** The set $\mathbb{Q}$ is not order connected in $\mathbb{R}$. It contains $1$ and $2$, but $[1, 2]$ contains $\sqrt 2$, which is not rational. The set $\mathbb{Z}$ is also not order connected, because $[0, 1]$ contains $\frac12$.

**Definition (Derivative within a set).** Let $s \subseteq \mathbb{R}$, $x \in \mathbb{R}$ and $L \in \mathbb{R}$. The function $f$ has the derivative $L$ at $x$ within $s$ if $f(y) = f(x) + L(y - x) + r(y)$ with $\frac{r(y)}{y - x} \to 0$ as $y \to x$ in $s \setminus \{x\}$. In Mathlib this is `HasDerivWithinAt f L s x`, and `derivWithin f s x` is the value $L$ when $f$ is differentiable at $x$ within $s$, and $0$ otherwise.

For $s = [a, b]$ with $a < b$, the derivative within $s$ at $a$ is the right derivative, at $b$ the left derivative, and at a point of $(a, b)$ the usual derivative.

**Example.** Let $f(x) = |x|$ and $s = [0, 1]$. Then $f(y) = y$ on $s$, so $f$ has the derivative $1$ at $0$ within $s$, while it has no derivative at $0$. So `derivWithin f (Set.Icc 0 1) 0 = 1` and `deriv f 0 = 0`.

**Counterexample.** Let $s = \{0\}$. Then $s \setminus \{0\}$ is empty, the condition on $r$ is empty, and every $L$ is a derivative of every $f$ at $0$ within $s$. So the derivative within a set is not unique in general. For an interval $[a, b]$ with $a < b$ it is unique, and the forms of Darboux's theorem below exclude the case of one point with the hypothesis $f'(a) < m < f'(b)$ or with a separate argument.

### Theorems and proofs

In the four forms on $[a, b]$, the hypothesis is the same: $a \le b$, and for every $x \in [a, b]$, $f$ has the derivative $f'(x)$ at $x$ within $[a, b]$. Here $f'$ is a given function, and it is not required to be continuous.

**Lemma (Sign at an end point).** Let $g$ have the derivative $L$ at $a$ within $[a, b]$, with $a < b$. If $L < 0$, then $g(x) < g(a)$ for all $x \in (a, b]$ close to $a$. If $g$ has the derivative $L$ at $b$ within $[a, b]$ and $L > 0$, then $g(x) < g(b)$ for all $x \in [a, b)$ close to $b$.

*Proof.* The quotient $\frac{g(x) - g(a)}{x - a}$ tends to $L$ as $x \to a$ in $(a, b]$. Since $L < 0$, the quotient is negative for $x \in (a, b]$ close to $a$, and since $x - a > 0$, $g(x) - g(a) < 0$. At $b$, the quotient $\frac{g(x) - g(b)}{x - b}$ tends to $L > 0$, so it is positive for $x \in [a, b)$ close to $b$, and since $x - b < 0$, $g(x) - g(b) < 0$. $\square$

**Theorem (Darboux, increasing order).** Let $f$ and $f'$ satisfy the hypothesis on $[a, b]$. If $f'(a) < m < f'(b)$, then $f'(c) = m$ for some $c \in (a, b)$.

::: mathlib
`exists_hasDerivWithinAt_eq_of_gt_of_lt` · `Mathlib.Analysis.Calculus.Darboux`

The main form. The conclusion is `m ∈ f' '' Set.Ioo a b`, so the point $c$ is in the open interval.

<?decl exists_hasDerivWithinAt_eq_of_gt_of_lt?>
:::

*Proof.* If $a = b$, then $f'(a) < m < f'(a)$, which is false. So $a < b$. Let $g(x) = f(x) - mx$. For $x \in [a, b]$, $g$ has the derivative $f'(x) - m$ at $x$ within $[a, b]$, by the rules of Section 1. A function with a derivative within $[a, b]$ at each point of $[a, b]$ is continuous on $[a, b]$, so by the extreme value theorem of Chapter 2, $g$ has a minimum on $[a, b]$ at some $c \in [a, b]$. Since $g'(a) = f'(a) - m < 0$, the lemma gives points $x \in (a, b]$ with $g(x) < g(a)$, so $c \ne a$. Since $g'(b) = f'(b) - m > 0$, the lemma gives points $x \in [a, b)$ with $g(x) < g(b)$, so $c \ne b$. So $c \in (a, b)$. Then $[a, b]$ contains an open interval around $c$, so the derivative of $g$ within $[a, b]$ at $c$ is the usual derivative, and $c$ is a local minimum of $g$. Fermat's theorem of Section 2 gives $f'(c) - m = 0$. $\square$

**Theorem (Darboux, decreasing order).** Let $f$ and $f'$ satisfy the hypothesis on $[a, b]$. If $f'(b) < m < f'(a)$, then $f'(c) = m$ for some $c \in (a, b)$.

::: mathlib
`exists_hasDerivWithinAt_eq_of_lt_of_gt` · `Mathlib.Analysis.Calculus.Darboux`

The form for the other order of $f'(a)$ and $f'(b)$. The Mathlib proof applies the increasing form to `-f` and `-f'`.

<?decl exists_hasDerivWithinAt_eq_of_lt_of_gt?>
:::

*Proof.* The function $-f$ has the derivative $-f'(x)$ at each $x \in [a, b]$ within $[a, b]$, and $-f'(a) < -m < -f'(b)$. The increasing form gives $c \in (a, b)$ with $-f'(c) = -m$, so $f'(c) = m$. $\square$

**Theorem (Darboux with non-strict bounds).** Let $f$ and $f'$ satisfy the hypothesis on $[a, b]$.

1. If $f'(a) \le m \le f'(b)$, then $f'(c) = m$ for some $c \in [a, b]$.
2. If $f'(b) \le m \le f'(a)$, then $f'(c) = m$ for some $c \in [a, b]$.

::: mathlib
`exists_hasDerivWithinAt_eq_of_ge_of_le` · `Mathlib.Analysis.Calculus.Darboux`

Part 1. The conclusion is `m ∈ f' '' Set.Icc a b`, with the closed interval, because $c$ can be an end point.

<?decl exists_hasDerivWithinAt_eq_of_ge_of_le?>
:::

::: mathlib
`exists_hasDerivWithinAt_eq_of_le_of_ge` · `Mathlib.Analysis.Calculus.Darboux`

Part 2, the form for the other order.

<?decl exists_hasDerivWithinAt_eq_of_le_of_ge?>
:::

*Proof.* Part 1. If $m = f'(a)$, let $c = a$. If $m = f'(b)$, let $c = b$. Otherwise $f'(a) < m < f'(b)$, and the increasing form gives $c \in (a, b) \subseteq [a, b]$. Part 2 is the same with the decreasing form. $\square$

**Theorem (Darboux for the image of a set).** Let $s \subseteq \mathbb{R}$ be order connected, and let $f$ have the derivative $f'(x)$ at $x$ within $s$ for every $x \in s$. Then the image $f'(s)$ is order connected.

::: mathlib
`Set.OrdConnected.image_hasDerivWithinAt` · `Mathlib.Analysis.Calculus.Darboux`

The form for the predicate `HasDerivWithinAt` on an order connected set. In words: on an interval, the image of a derivative is an interval.

<?decl Set.OrdConnected.image_hasDerivWithinAt?>
:::

*Proof.* Let $u, v \in f'(s)$ with $u \le v$, and let $m \in [u, v]$. Choose $a, b \in s$ with $f'(a) = u$ and $f'(b) = v$. Assume first $a \le b$. Since $s$ is order connected, $[a, b] \subseteq s$. A derivative within $s$ is also a derivative within each subset of $s$ that contains the point, because the limit along the smaller set has the same value. So $f$ has the derivative $f'(x)$ at $x$ within $[a, b]$ for each $x \in [a, b]$. Since $f'(a) \le m \le f'(b)$, part 1 of the non-strict form gives $c \in [a, b] \subseteq s$ with $f'(c) = m$, so $m \in f'(s)$. If $b \le a$, the same argument on $[b, a]$ with part 2 gives the result. $\square$

The theorem uses the derivative within $s$, so it holds at the end points of $s$ with one-sided derivatives. The next two theorems give the forms for `derivWithin` and for `deriv`.

**Theorem (Darboux for `derivWithin` and `deriv`).** Let $s \subseteq \mathbb{R}$ be order connected.

1. If $f$ is differentiable within $s$ at each point of $s$, then the image of $s$ under the function $x \mapsto$ `derivWithin f s x` is order connected.
2. If $f$ is differentiable at each point of $s$, then the image of $s$ under `deriv f` is order connected.

::: mathlib
`Set.OrdConnected.image_derivWithin` · `Mathlib.Analysis.Calculus.Darboux`

Part 1. The hypothesis `DifferentiableOn ℝ f s` means that $f$ is differentiable within $s$ at each point of $s$.

<?decl Set.OrdConnected.image_derivWithin?>
:::

::: mathlib
`Set.OrdConnected.image_deriv` · `Mathlib.Analysis.Calculus.Darboux`

Part 2. It needs differentiability at each point of $s$, also at the end points.

<?decl Set.OrdConnected.image_deriv?>
:::

*Proof.* Part 1. If $f$ is differentiable at $x$ within $s$, then $f$ has the derivative `derivWithin f s x` at $x$ within $s$; this is `DifferentiableWithinAt.hasDerivWithinAt`. Apply the theorem for the image of a set with $f' = $ `derivWithin f s`. Part 2. If $f$ is differentiable at $x$, then $f$ has the derivative `deriv f x` at $x$, and a derivative is also a derivative within each set, by `HasDerivAt.hasDerivWithinAt`. Apply the theorem for the image of a set with $f' = $ `deriv f`. $\square$

**Theorem (Darboux for convex sets).** Let $s \subseteq \mathbb{R}$ be convex.

1. If $f$ has the derivative $f'(x)$ at $x$ within $s$ for every $x \in s$, then $f'(s)$ is convex.
2. If $f$ is differentiable within $s$ at each point of $s$, then the image of $s$ under `derivWithin f s` is convex.
3. If $f$ is differentiable at each point of $s$, then the image of $s$ under `deriv f` is convex.

::: mathlib
`Convex.image_hasDerivWithinAt` · `Mathlib.Analysis.Calculus.Darboux`

Part 1, with the hypothesis and the conclusion as `Convex ℝ`.

<?decl Convex.image_hasDerivWithinAt?>
:::

::: mathlib
`Convex.image_derivWithin` · `Mathlib.Analysis.Calculus.Darboux`

Part 2, for the function `derivWithin f s`.

<?decl Convex.image_derivWithin?>
:::

::: mathlib
`Convex.image_deriv` · `Mathlib.Analysis.Calculus.Darboux`

Part 3, for the function `deriv f`.

<?decl Convex.image_deriv?>
:::

*Proof.* In $\mathbb{R}$, a set is convex if and only if it is order connected (`convex_iff_ordConnected`). So $s$ is order connected. The three theorems for order connected sets give that each image is order connected, and so each image is convex. $\square$

### Examples

**Example (A discontinuous derivative).** Let $f(x) = x^2 \sin(1/x)$ for $x \ne 0$ and $f(0) = 0$. Then $f'(x) = 2x \sin(1/x) - \cos(1/x)$ for $x \ne 0$, and $f'(0) = \lim_{h \to 0} h \sin(1/h) = 0$. The derivative has no limit at $0$, since $\cos(1/x)$ takes the values $1$ and $-1$ for $x$ arbitrarily close to $0$. Darboux's theorem still says that $f'([-1, 1])$ is an interval. For example, $f'$ takes the value $\frac12$ on $[-1, 1]$: at $x = \frac{1}{2\pi}$, $f'(x) = -1$, and at $x = \frac{1}{\pi}$, $f'(x) = 1$, so the decreasing order form on $[\frac{1}{2\pi}, \frac{1}{\pi}]$ gives a point $c$ with $f'(c) = \frac12$.

**Counterexample (A jump is not a derivative).** Let $h(x) = 0$ for $x < 0$ and $h(x) = 1$ for $x \ge 0$. There is no $f$ with $f' = h$ on $[-1, 1]$, because $h([-1, 1]) = \{0, 1\}$ is not an interval. In the same way, the floor function $\lfloor x \rfloor$ is not a derivative on any interval that contains an integer in its interior. So the fundamental theorem of calculus, which gives an antiderivative of each continuous function, does not extend to all functions with jumps.

**Counterexample (The set must be order connected).** Let $s = [0, 1] \cup [2, 3]$, and let $f(x) = 0$ on $[0, 1]$ and $f(x) = x - 2$ on $[2, 3]$. Then $f$ has the derivative $0$ within $s$ at each point of $[0, 1]$ and the derivative $1$ within $s$ at each point of $[2, 3]$. The image $f'(s) = \{0, 1\}$ is not an interval. So the hypothesis on $s$ in the image forms is necessary.

**Counterexample (Values in the plane).** Let $\gamma(t) = (\cos t, \sin t)$, a map from $\mathbb{R}$ to $\mathbb{R}^2$. Its derivative is $\gamma'(t) = (-\sin t, \cos t)$, and the image $\gamma'([0, 2\pi])$ is the unit circle. The circle contains $(1, 0)$ and $(-1, 0)$, but not the midpoint $(0, 0)$, so it is not convex. So Darboux's theorem needs real values. This is why the Mathlib statements are for `f : ℝ → ℝ` only.

**Example (A computed point).** Let $f(x) = x^3$ on $[-1, 2]$. Then $f'(x) = 3x^2$, $f'(-1) = 3$ and $f'(2) = 12$. For $m = 6$ the increasing form gives $c \in (-1, 2)$ with $3c^2 = 6$, and indeed $c = \sqrt 2$. Here $f'$ is continuous, and the intermediate value theorem gives the same point. Note that $f'$ is not monotone on $[-1, 2]$, and that the theorem gives no information on the number of such points: $c = -\sqrt 2$ is not in $[-1, 2]$, but on $[-2, 2]$ both points are solutions.

**Example (A one-sided derivative at an end point).** Let $f(x) = |x|$ on $s = [0, 1]$. Then `derivWithin f s x = 1` for all $x \in s$, and the image is $\{1\}$, an interval with one point. The function `deriv f` is $0$ at $0$, the junk value, and $1$ on $(0, 1]$. Its image $\{0, 1\}$ of $s$ is not an interval. This does not contradict part 2 of the theorem for `deriv`, because $f$ is not differentiable at $0$.

### The library around it

The file `Mathlib.Analysis.Calculus.Darboux` proves the ten statements of this section in the order of the proofs above: the strict forms first, then the image forms, then the non-strict forms. Its proof of the strict form uses the positive tangent cone `posTangentConeAt` and the lemma `IsLocalMinOn.hasFDerivWithinAt_nonneg` instead of the lemma on the sign at an end point, which gives the same conclusion for a minimum on a set. The file also proves `hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne`: if $f'(x) \ne m$ for all $x$ in a convex set, then $f' < m$ on the whole set or $f' > m$ on the whole set. With the mean value theorem, this form shows that a function whose derivative is never zero on an interval is strictly monotone.

The names follow a fixed pattern. In `exists_hasDerivWithinAt_eq_of_gt_of_lt`, the part `of_gt_of_lt` gives the two hypotheses in order: `f' a < m` is the statement `m > f' a`, and then `m < f' b`. The suffixes `of_ge_of_le` and `of_le_of_ge` are the non-strict forms. The image forms are in the namespaces `Set.OrdConnected` and `Convex`, so with a hypothesis `hs : Convex ℝ s` the dot notation `hs.image_deriv hf` applies.

Common errors of a learner:

- Thinking that Darboux's theorem makes the derivative continuous. It does not, as the example of $x^2 \sin(1/x)$ shows.
- Applying `Set.OrdConnected.image_deriv` to a function that has only a one-sided derivative at an end point. Use `Set.OrdConnected.image_derivWithin` there.
- Expecting the theorem for functions with values in $\mathbb{C}$ or in $\mathbb{R}^2$.

### Exercises

1. (A) Show that the function $h$ with $h(x) = 1$ for $x \ne 0$ and $h(0) = 0$ is not the derivative of a function on $\mathbb{R}$.
2. (A) Let $f$ be differentiable on $\mathbb{R}$ with $f'(0) = -1$ and $f'(1) = 3$. Show that $f'(c) = 0$ for some $c \in (0, 1)$, and deduce that $f$ has a critical point.
3. (A) Show that a set $s \subseteq \mathbb{R}$ is order connected if and only if it is convex, from the two definitions.
4. (B) Let $f$ be differentiable on an interval $I$ with $f'(x) \ne 0$ for all $x \in I$. Show that $f$ is strictly monotone on $I$. Hint: Darboux's theorem gives a constant sign of $f'$.
5. (B) Let $f$ be differentiable on an interval $I$, and assume that $f'$ takes only the values in $\mathbb{Z}$. Show that $f'$ is constant and that $f$ is affine on $I$.
6. (B) Let $f$ be differentiable on $(a, b)$, and assume that $f'$ is monotone on $(a, b)$. Show that $f'$ is continuous on $(a, b)$. Hint: a monotone function with a jump misses an interval of values.
7. (C) Let $f$ be differentiable on $(a, b)$, and let $x_0 \in (a, b)$. Show that if $f'(x)$ has a limit $L$ as $x \to x_0^+$, then $L = f'(x_0)$. Deduce that $f'$ has no jump discontinuity. Hint: the mean value theorem on $[x_0, x]$.
8. (C) Prove the increasing form of Darboux's theorem without the extreme value theorem, from the mean value theorem: for $f'(a) < m < f'(b)$, consider the slopes $\frac{f(x) - f(a)}{x - a}$ and $\frac{f(b) - f(x)}{b - x}$ as functions of $x$ and use the intermediate value theorem.

### Notes and history

The theorem has the name of Gaston Darboux. It is the standard example of a property that derivatives share with continuous functions, and it is used to show that a function is not a derivative. In the Mathlib file, the proof uses the minimum of $f(x) - mx$ and the positive tangent cone, the same argument as in this section. The library gives the convex forms next to the order connected forms, because convexity is the hypothesis of the mean value inequalities of Section 2.

### Reference

<?reference?>
