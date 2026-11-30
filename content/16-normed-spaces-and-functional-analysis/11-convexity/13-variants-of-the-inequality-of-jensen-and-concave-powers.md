---
title: Variants of the inequality of Jensen, glued functions and concave powers
kind: theory
modules:
  - Mathlib.Analysis.Convex.Jensen
  - Mathlib.Analysis.Convex.Piecewise
  - Mathlib.Analysis.Convex.SpecificFunctions.Pow
  - Mathlib.Analysis.Convex.Deriv
  - Mathlib.Analysis.Convex.Approximation
explains:
  E3: []
  E2: [ConvexOn.map_centerMass_le, ConcaveOn.le_map_sum, ConcaveOn.le_map_centerMass, StrictConvexOn.map_sum_lt, StrictConcaveOn.lt_map_sum, StrictConcaveOn.map_sum_eq_iff, ConvexOn.exists_ge_of_mem_convexHull, ConcaveOn.exists_le_of_mem_convexHull, convexOn_univ_piecewise_Ici_of_monotoneOn_Ici_antitoneOn_Iic, convexOn_univ_piecewise_Iic_of_antitoneOn_Iic_monotoneOn_Ici, concaveOn_univ_piecewise_Ici_of_antitoneOn_Ici_monotoneOn_Iic, concaveOn_univ_piecewise_Iic_of_monotoneOn_Iic_antitoneOn_Ici, Real.concaveOn_rpow, NNReal.concaveOn_rpow, NNReal.strictConcaveOn_rpow, ConvexOn.monotoneOn_deriv, ConvexOn.sSup_of_countable_affine_eq]
  E1: auto
lower:
  ConvexOn.map_centerMass_le: "the form of ConvexOn.map_sum_le with Finset.centerMass, which follows when the weights are divided by their sum"
  ConcaveOn.le_map_sum: "the concave form of ConvexOn.map_sum_le, which follows by the order dual of the values"
  ConcaveOn.le_map_centerMass: "the concave form of ConvexOn.map_centerMass_le, which follows by the order dual of the values"
  StrictConvexOn.map_sum_lt: "the strict form of ConvexOn.map_sum_le, which adds one strict step for two distinct points to the proof of Section 7"
  StrictConcaveOn.lt_map_sum: "the concave form of StrictConvexOn.map_sum_lt, which follows by the order dual of the values"
  StrictConcaveOn.map_sum_eq_iff: "the equality case of ConcaveOn.le_map_sum, a direct consequence of StrictConcaveOn.lt_map_sum"
  ConvexOn.exists_ge_of_mem_convexHull: "the maximum principle, a consequence of ConvexOn.map_sum_le and the description of the convex hull by convex combinations"
  ConcaveOn.exists_le_of_mem_convexHull: "the minimum principle, the concave form of ConvexOn.exists_ge_of_mem_convexHull"
  convexOn_univ_piecewise_Ici_of_monotoneOn_Ici_antitoneOn_Iic: "a tool to glue two convex functions at a point, used to build examples of convex functions on a line"
  convexOn_univ_piecewise_Iic_of_antitoneOn_Iic_monotoneOn_Ici: "the form of convexOn_univ_piecewise_Ici_of_monotoneOn_Ici_antitoneOn_Iic with the roles of the two half lines exchanged"
  concaveOn_univ_piecewise_Ici_of_antitoneOn_Ici_monotoneOn_Iic: "the concave form of convexOn_univ_piecewise_Ici_of_monotoneOn_Ici_antitoneOn_Iic, which follows by negation"
  concaveOn_univ_piecewise_Iic_of_monotoneOn_Iic_antitoneOn_Ici: "the concave form of convexOn_univ_piecewise_Iic_of_antitoneOn_Iic_monotoneOn_Ici, which follows by negation"
  Real.concaveOn_rpow: "the closed range 0 to 1 of the exponents in Real.strictConcaveOn_rpow, with the two end points added"
  NNReal.concaveOn_rpow: "the form of Real.concaveOn_rpow on the nonnegative reals NNReal"
  NNReal.strictConcaveOn_rpow: "the form of Real.strictConcaveOn_rpow on the nonnegative reals NNReal"
  ConvexOn.monotoneOn_deriv: "the converse of MonotoneOn.convexOn_of_deriv, a consequence of the slope bounds ConvexOn.deriv_le_slope and ConvexOn.slope_le_deriv"
  ConvexOn.sSup_of_countable_affine_eq: "the countable form of ConvexOn.sSup_affine_eq in a hereditarily Lindelof space"
families: []
requires: [V07, V13, V16.C01, V16.C05, V16.C08]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Variants of the inequality of Jensen, glued functions and concave powers

### Overview

Section 7 proves the inequality of Jensen for a convex function and nonnegative weights with sum $1$. In applications, the inequality appears in several other forms. The weights do not always have sum $1$. The function can be concave in place of convex. A strictly convex function gives a strict inequality, and then the equality case is a precise statement. This section proves these variants. Each one is a short consequence of the result of Section 7, and the proofs show how.

The inequality of Jensen also gives the maximum principle: a convex function on the convex hull of a set $t$ takes no value larger than its values on $t$. This is the reason why a linear program attains its optimum at a vertex.

The second half of the section collects tools that make new convex functions and use them. Two convex functions on the two half lines at a point $e$ glue to a convex function, provided that the right one increases, the left one decreases, and they agree at $e$. The power $x \mapsto x^p$ is concave on $[0, \infty)$ for $0 \le p \le 1$, which gives the triangle inequality for the distance $\sum_i |x_i - y_i|^p$ with $0 < p < 1$. The derivative of a differentiable convex function is monotone, which is the converse of Theorem 1 of Section 8. At the end, a lower semicontinuous convex function on a closed convex set of a hereditarily Lindelöf space, such as a separable normed space, is the supremum of countably many continuous affine functions.

### Definitions

In this section $\mathbb{K}$ is an ordered field, $E$ is a vector space over $\mathbb{K}$, and $f$ has values in an ordered vector space $\beta$ over $\mathbb{K}$, such as $\mathbb{R}$. A finite family of points $p_i \in E$ for $i \in t$ and weights $w_i \in \mathbb{K}$ are given.

The *center of mass* of the family is the point
$$\operatorname{cm}(w, p) = \Big(\sum_{i \in t} w_i\Big)^{-1} \sum_{i \in t} w_i \, p_i .$$
When the weights are nonnegative with a positive sum, it is a convex combination of the points, with the weights $w_i / \sum_j w_j$. Mathlib calls it `Finset.centerMass`, and Section 1 gives its first properties. The value at the center of mass is compared with the center of mass of the values $f(p_i)$, with the same weights.

For a point $e$ of a linearly ordered vector space, such as $\mathbb{R}$, and two functions $f$ and $g$, the *glued function* is $h(x) = f(x)$ for $x \ge e$ and $h(x) = g(x)$ for $x < e$. Mathlib writes it as `(Set.Ici e).piecewise f g`, with `Set.piecewise`. When $f(e) = g(e)$, the function $h$ also equals $g$ on the closed half line $x \le e$. The form `(Set.Iic e).piecewise f g` puts $f$ on the left.

### Theorems and proofs

#### Weights with any positive sum and concave functions

**Proposition (Jensen with a center of mass).** Let $f$ be convex on a convex set $s$, let $p_i \in s$ and $w_i \ge 0$ for $i \in t$, and let $W = \sum_{i \in t} w_i > 0$. Then
$$f\big(\operatorname{cm}(w, p)\big) \le \operatorname{cm}\big(w, f \circ p\big).$$

*Proof.* Put $v_i = w_i / W$. Then $v_i \ge 0$, $\sum_i v_i = 1$, $\operatorname{cm}(w, p) = \sum_i v_i p_i$ and $\operatorname{cm}(w, f \circ p) = \sum_i v_i f(p_i)$. The inequality of Jensen of Section 7 with the weights $v_i$ is the claim. $\square$

**Proposition (Jensen for concave functions).** Let $f$ be concave on $s$, let $p_i \in s$, $w_i \ge 0$ and $\sum_i w_i = 1$. Then $\sum_i w_i f(p_i) \le f(\sum_i w_i p_i)$. The same holds with centers of mass when the weights have a positive sum.

*Proof.* Give $\beta$ the reversed order. Then $f$ is convex, and the inequality of Jensen for the reversed order is the claim. For $\beta = \mathbb{R}$, it is the same to apply the inequality of Jensen to the convex function $-f$. $\square$

In Mathlib the reversed order is the order dual of $\beta$, and `ConvexOn.dual` and `StrictConcaveOn.dual` change convexity into concavity. Each concave result below has this proof.

#### The strict inequality and the equality case

**Lemma (strict inequality of Jensen).** Let $f$ be strictly convex on $s$, let $p_i \in s$, $w_i > 0$ for $i \in t$ and $\sum_i w_i = 1$. If $p_j \ne p_k$ for some $j, k \in t$, then
$$f\Big(\sum_{i \in t} w_i p_i\Big) < \sum_{i \in t} w_i f(p_i).$$
For a strictly concave function, the reverse strict inequality holds.

*Proof.* Put $a = w_j + w_k$ and $m = (w_j p_j + w_k p_k)/a$. Strict convexity for the two distinct points $p_j, p_k$ with the positive weights $w_j/a$ and $w_k/a$ gives $a f(m) < w_j f(p_j) + w_k f(p_k)$. If $a = 1$, then $j$ and $k$ are the only indices and the claim is this inequality. If $a < 1$, let $r = t \setminus \{j, k\}$ and let $q$ be the mean of the points $p_i$, $i \in r$, with the weights $w_i/(1 - a)$. The point $q$ is in $s$, and $\sum_i w_i p_i = a m + (1 - a) q$. Convexity and the inequality of Jensen for $q$ give $f(\sum_i w_i p_i) \le a f(m) + (1 - a) f(q) \le a f(m) + \sum_{i \in r} w_i f(p_i)$. The strict inequality for $a f(m)$ ends the proof. The concave form follows with the reversed order. $\square$

**Proposition (equality case for concave functions).** Let $f$ be strictly concave on $s$, let $p_i \in s$, $w_i > 0$ and $\sum_i w_i = 1$, and let $m = \sum_i w_i p_i$. Then $f(m) = \sum_i w_i f(p_i)$ if and only if $p_j = m$ for each $j \in t$.

*Proof.* If $p_j = m$ for each $j$, then both sides are $f(m)$, because the weights have sum $1$. Conversely, suppose that equality holds. If two of the points were different, the strict inequality of the lemma would hold. So all the points are equal to one point $p$, and then $m = \sum_i w_i p = p$. $\square$

The convex form of the equality case is `StrictConvexOn.map_sum_eq_iff` of Section 2, with the same proof.

#### The maximum principle

**Proposition (maximum principle).** Let $\beta$ be linearly ordered, let $f$ be convex on $s$, and let $t \subseteq s$. For each $x$ in the convex hull of $t$, there is $y \in t$ with $f(x) \le f(y)$. If $f$ is concave, there is $y \in t$ with $f(y) \le f(x)$.

*Proof.* By Section 7, $x = \sum_{i} w_i p_i$ for finitely many points $p_i \in t$ and weights $w_i \ge 0$ with sum $1$. There is at least one point, since the weights have sum $1$. Choose $k$ such that $f(p_k)$ is the largest of the values $f(p_i)$. The inequality of Jensen gives $f(x) \le \sum_i w_i f(p_i) \le \sum_i w_i f(p_k) = f(p_k)$. Put $y = p_k$. The concave form follows with the reversed order. $\square$

#### Glued functions

**Proposition (gluing at a point).** Let $E$ be a linearly ordered vector space over $\mathbb{K}$, such as $\mathbb{R}$, and let $e \in E$. Let $f$ be convex and monotone on $[e, \infty)$, let $g$ be convex and antitone on $(-\infty, e]$, and let $f(e) = g(e)$. Then the glued function $h$, equal to $f$ on $[e, \infty)$ and to $g$ on $(-\infty, e)$, is convex on $E$. The same holds with $f$ on the left and $g$ on the right: if $f$ is convex and antitone on $(-\infty, e]$ and $g$ is convex and monotone on $[e, \infty)$, then the function equal to $f$ on $(-\infty, e]$ and to $g$ on $(e, \infty)$ is convex.

*Proof.* Since $f(e) = g(e)$, the function $h$ equals $f$ on $[e, \infty)$ and $g$ on $(-\infty, e]$. Let $x \le y$, let $a, b \ge 0$ with $a + b = 1$, and let $z = a x + b y$. If $x$ and $y$ are on the same side of $e$, then so is $z$, and the convexity of $f$ or of $g$ gives $h(z) \le a h(x) + b h(y)$. Suppose that $x < e < y$. The monotonicity gives $g(x) \ge g(e) = f(e)$ and $f(y) \ge f(e) = g(e)$. If $z \ge e$, put $z' = a e + b y$. Then $e \le z \le z'$, so $f(z) \le f(z') \le a f(e) + b f(y) \le a g(x) + b f(y)$. If $z \le e$, put $z'' = a x + b e$. Then $z'' \le z \le e$, so $g(z) \le g(z'') \le a g(x) + b g(e) \le a g(x) + b f(y)$. The case $x > y$ is the same with the roles of $a$ and $b$ exchanged. The second form is the first one for the same function $h$. $\square$

**Corollary (gluing of concave functions).** If $f$ is concave and antitone on $[e, \infty)$, $g$ is concave and monotone on $(-\infty, e]$ and $f(e) = g(e)$, then the glued function is concave on $E$. The same holds with $f$ on the left, monotone, and $g$ on the right, antitone.

*Proof.* Apply the proposition to $-f$ and $-g$. Negation changes concave into convex and exchanges monotone and antitone, and the glued function of $-f$ and $-g$ is $-h$. $\square$

The monotonicity hypotheses are necessary. The functions $f(x) = -x$ on $[0, \infty)$ and $g(x) = x$ on $(-\infty, 0]$ are linear, so convex, and they agree at $0$. The glued function is $-|x|$, which is not convex.

#### Concave powers

**Proposition (concavity of powers).** Let $0 \le p \le 1$. The function $x \mapsto x^p$ is concave on $[0, \infty)$. On the nonnegative reals $\mathbb{R}_{\ge 0}$ with scalars in $\mathbb{R}_{\ge 0}$, the function $x \mapsto x^p$ is concave, and it is strictly concave if $0 < p < 1$.

*Proof.* If $p = 0$, the function is the constant $1$, since $x^0 = 1$ for each $x$, including $x = 0$. If $p = 1$, it is the identity. Both are concave. If $0 < p < 1$, the function is strictly concave on $[0, \infty)$ by `Real.strictConcaveOn_rpow`, so it is concave. Section 3 gives the idea of that proof: $x \mapsto x^p$ is the inverse of the increasing strictly convex bijection $t \mapsto t^{1/p}$ of $[0, \infty)$. For $\mathbb{R}_{\ge 0}$, the map $x \mapsto x$ into $\mathbb{R}$ preserves sums, products with nonnegative scalars and powers, and its image is $[0, \infty)$. So the statements on $[0, \infty)$ transfer. $\square$

A concave function $\varphi$ on $[0, \infty)$ with $\varphi(0) \ge 0$ is subadditive. Thus $(x + y)^p \le x^p + y^p$ for $x, y \ge 0$ and $0 \le p \le 1$, which is `Real.rpow_add_le_add_rpow`. This inequality makes $d(x, y) = \sum_i |x_i - y_i|^p$ a metric on $\mathbb{R}^n$ for $0 < p < 1$, although $\big(\sum_i |x_i|^p\big)^{1/p}$ is not a norm.

#### The derivative of a convex function

**Proposition (monotone derivative).** Let $S \subseteq \mathbb{R}$ and let $f$ be convex on $S$ and differentiable at each point of $S$. Then $f'$ is monotone on $S$.

*Proof.* Let $x < y$ be in $S$. The set $S$ is convex, so it contains $[x, y]$. For $x < u \le y$, the slope $(f(u) - f(x))/(u - x)$ is monotone in $u$ by the slope criterion of Section 2, and it tends to $f'(x)$ as $u$ tends to $x$. So $f'(x)$ is at most the slope $\sigma$ from $x$ to $y$. In the same way, for $x \le u < y$ the slope from $u$ to $y$ is monotone in $u$ and tends to $f'(y)$, so $\sigma \le f'(y)$. Thus $f'(x) \le \sigma \le f'(y)$. $\square$

The two steps of the proof are `ConvexOn.deriv_le_slope` and `ConvexOn.slope_le_deriv`. With Theorem 1 of Section 8, the proposition shows that a differentiable function on an open interval is convex if and only if its derivative is monotone.

#### A countable family of affine minorants

**Proposition (countable affine approximation).** Let $E$ be a locally convex real topological vector space that is hereditarily Lindelöf, let $s \subseteq E$ be closed and let $\varphi : E \to \mathbb{R}$ be convex and lower semicontinuous on $s$. Then there are countably many continuous affine functions $\ell_n$ with $\ell_n \le \varphi$ on $s$ and $\varphi(x) = \sup_n \ell_n(x)$ for each $x \in s$.

*Proof idea.* By `ConvexOn.sSup_affine_eq` of Section 3, $\varphi$ is the supremum on $s$ of the family $\mathcal{F}$ of all continuous affine functions below it. Each member of $\mathcal{F}$ is continuous, so lower semicontinuous. For a rational $q$, the open sets $\{\ell > q\}$, $\ell \in \mathcal{F}$, cover the set $\{\varphi > q\}$. The hereditary Lindelöf property gives countably many of them that cover it. The union of these countable families over all $q \in \mathbb{Q}$ is countable, and its supremum is $\varphi$. In Mathlib this step is `exists_countable_lowerSemicontinuous_isLUB`. $\square$

A space is hereditarily Lindelöf when each subspace has the property that each open cover has a countable subcover. Each second countable space has this property, so the proposition applies to $\mathbb{R}^n$ and to each separable normed space. In Mathlib the affine functions have the form $x \mapsto \operatorname{Re} l(x) + c$ with a continuous $\mathbb{K}$ linear map $l$ for $\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$, and the family is a set of functions on the subtype $s$.

### Examples

**Example (weighted means).** The logarithm is strictly concave on $(0, \infty)$ by `strictConcaveOn_log_Ioi`. For $x_i > 0$ and $w_i > 0$ with $\sum_i w_i = 1$, the concave inequality of Jensen gives $\sum_i w_i \log x_i \le \log \sum_i w_i x_i$. The exponential is increasing, so $\prod_i x_i^{w_i} \le \sum_i w_i x_i$: the weighted geometric mean is at most the weighted arithmetic mean. The equality case shows that equality holds only when all $x_i$ are equal. The library form is `Real.geom_mean_le_arith_mean_weighted`.

**Example (a vertex is a maximum).** Let $f(x, y) = x^2 + y^2$ on the square $Q = [-1, 1]^2$ in $\mathbb{R}^2$. The function is convex, and $Q$ is the convex hull of its four vertices. The maximum principle gives $f \le 2$ on $Q$, because $f = 2$ at each vertex. The minimum $0$ is at the center, so a convex function has no minimum principle.

**Example (a glued function).** Let $f(x) = x^2$ on $[0, \infty)$ and $g(x) = -x$ on $(-\infty, 0]$. Both are convex, $f$ is monotone, $g$ is antitone, and $f(0) = g(0) = 0$. The glued function, equal to $x^2$ for $x \ge 0$ and to $-x$ for $x < 0$, is convex on $\mathbb{R}$. It is not differentiable at $0$, so the derivative tests of Section 8 do not apply to it directly.

**Example (square roots).** With $p = 1/2$, the concavity of powers and the concave inequality of Jensen give $\sum_i w_i \sqrt{x_i} \le \sqrt{\sum_i w_i x_i}$ for $x_i \ge 0$ and weights with sum $1$. With $w_i = 1/n$ this is $\sum_i \sqrt{x_i} \le \sqrt{n \sum_i x_i}$.

### The library around it

- `ConvexOn.map_centerMass_le`: for a convex `f`, nonnegative weights with a positive sum and points in `s`, `f (t.centerMass w p) ≤ t.centerMass w (f ∘ p)`.
- `ConcaveOn.le_map_sum`: for a concave `f`, nonnegative weights with sum `1` and points in `s`, the mean of the values is at most the value at the mean.
- `ConcaveOn.le_map_centerMass`: the form of `ConcaveOn.le_map_sum` with `Finset.centerMass` and weights with a positive sum.
- `StrictConvexOn.map_sum_lt`: for a strictly convex `f`, positive weights with sum `1` and two different points `p j ≠ p k`, the inequality of Jensen is strict.
- `StrictConcaveOn.lt_map_sum`: the strict inequality for a strictly concave `f` under the same hypotheses.
- `StrictConcaveOn.map_sum_eq_iff`: for a strictly concave `f` and positive weights with sum `1`, equality holds if and only if each `p j` is the mean `∑ i ∈ t, w i • p i`.
- `ConvexOn.exists_ge_of_mem_convexHull`: for a convex `f` with values in a linear order, `t ⊆ s` and `x ∈ convexHull 𝕜 t`, there is `y ∈ t` with `f x ≤ f y`.
- `ConcaveOn.exists_le_of_mem_convexHull`: the same for a concave `f`, with `f y ≤ f x`.

The gluing results ask for `f e = g e` and conclude on `Set.univ`.

- `convexOn_univ_piecewise_Ici_of_monotoneOn_Ici_antitoneOn_Iic`: `f` convex and monotone on `Set.Ici e`, `g` convex and antitone on `Set.Iic e`, and `(Set.Ici e).piecewise f g` is convex.
- `convexOn_univ_piecewise_Iic_of_antitoneOn_Iic_monotoneOn_Ici`: `f` convex and antitone on `Set.Iic e`, `g` convex and monotone on `Set.Ici e`, and `(Set.Iic e).piecewise f g` is convex.
- `concaveOn_univ_piecewise_Ici_of_antitoneOn_Ici_monotoneOn_Iic`: `f` concave and antitone on `Set.Ici e`, `g` concave and monotone on `Set.Iic e`, and `(Set.Ici e).piecewise f g` is concave.
- `concaveOn_univ_piecewise_Iic_of_monotoneOn_Iic_antitoneOn_Ici`: `f` concave and monotone on `Set.Iic e`, `g` concave and antitone on `Set.Ici e`, and `(Set.Iic e).piecewise f g` is concave.

- `Real.concaveOn_rpow`: for `0 ≤ p` and `p ≤ 1`, the function `fun x ↦ x ^ p` is concave on `Set.Ici 0`.
- `NNReal.concaveOn_rpow`: the same on `NNReal`, as `ConcaveOn NNReal Set.univ`.
- `NNReal.strictConcaveOn_rpow`: for `0 < p` and `p < 1`, the function is strictly concave on `NNReal`.
- `ConvexOn.monotoneOn_deriv`: if `f : ℝ → ℝ` is convex on `S` and differentiable at each point of `S`, then `deriv f` is monotone on `S`.
- `ConvexOn.sSup_of_countable_affine_eq`: in a hereditarily Lindelöf locally convex space, a convex `φ`, lower semicontinuous on a closed `s`, is the supremum of a countable set of functions `s.domRestrict (re ∘ l) + const s c` below it.

The form `ConvexOn.real_univ_sSup_of_nat_affine_eq` uses a sequence of affine functions on all of `E`.

### Exercises

1. (A) Deduce `ConvexOn.map_centerMass_le` for the weights $1, 2, 3$ from the inequality of Jensen with weights of sum $1$.
2. (A) Use the gluing proposition to show that $x \mapsto \max(x, 0)$ is convex on $\mathbb{R}$.
3. (A) Show that $(x + y)^p \le x^p + y^p$ for $x, y \ge 0$ and $0 \le p \le 1$, from the concavity of powers.
4. (B) Prove the equality case of the inequality between the weighted geometric and arithmetic means with `StrictConcaveOn.map_sum_eq_iff`.
5. (B) Show that a convex function on $[a, b]$ takes its maximum at $a$ or at $b$.
6. (B) Show that $x \mapsto x^2$ on $\mathbb{R}$ is the supremum of countably many affine functions, but not the maximum of finitely many.
7. (C) Show that a differentiable function on an open interval is convex if and only if its derivative is monotone. Give a convex function on $\mathbb{R}$ whose derivative exists at each point except one.

### Notes and history

The variants of this section are standard companions of the inequality of Jensen in the books on convex analysis. The proof of the countable approximation follows the proof in the book of Bourbaki on topological vector spaces, as the docstring of `Mathlib.Analysis.Convex.Approximation` says.

### Reference

<?reference?>
