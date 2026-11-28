---
title: Convex sets, convex hulls and the inequality of Jensen
kind: theory
modules:
  - Mathlib.Analysis.Convex.Basic
  - Mathlib.Analysis.Convex.Hull
  - Mathlib.Analysis.Convex.Combination
  - Mathlib.Analysis.Convex.Function
  - Mathlib.Analysis.Convex.Jensen
explains:
  E3: [Convex, convexHull, ConvexOn, ConvexOn.map_sum_le]
  E2: []
  E1: auto
families: []
requires: [V07, V16.C01]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Convex sets, convex hulls and the inequality of Jensen

### Overview

Sections 1 and 2 of this chapter list the library on convex sets and convex functions. This section gives the theory behind the four basic names. A convex set contains the segment between any two of its points. The convex hull of a set is the smallest convex set that contains it. A convex function lies below each of its chords. The inequality of Jensen says that a convex function of a weighted mean is at most the weighted mean of its values.

The proofs need only the linear structure, so they hold in a vector space over any ordered field. The main tool is one lemma: a convex set contains each finite convex combination of its points. This lemma gives the description of the hull by convex combinations, and its proof by induction is the model for the proof of the inequality of Jensen.

### Definitions

In this section $\mathbb{K}$ is an ordered field, such as $\mathbb{Q}$ or $\mathbb{R}$, and $E$ is a vector space over $\mathbb{K}$. For $x, y \in E$, the *segment* $[x, y]$ is the set of points $ax + by$ with $a, b \ge 0$ and $a + b = 1$. A *convex combination* of points $p_1, \dots, p_n$ is a point $\sum_i w_i p_i$ with weights $w_i \ge 0$ and $\sum_i w_i = 1$.

**Definition (convex set).** A set $s \subseteq E$ is *convex* if $[x, y] \subseteq s$ for all $x, y \in s$.

::: mathlib
`Convex` · `Mathlib.Analysis.Convex.Basic`

`Convex 𝕜 s` says that `s` is star convex at each of its points, and `StarConvex 𝕜 x s` says that `a • x + b • y ∈ s` for `y ∈ s` and `a, b ≥ 0` with `a + b = 1`. So the two definitions agree. The scalars are an explicit argument, and they need only a semiring with a partial order.

<?decl Convex?>
:::

The definition says that a point can move along a straight line from one point of $s$ to another and not leave $s$. A set in the plane with a dent, such as a crescent, is not convex. The first properties follow at once from the definition.

1. The empty set, a point, a segment, an affine subspace and the whole space are convex.
2. An intersection of convex sets is convex. If $x$ and $y$ are in each set of the family, then $[x, y]$ is in each set.
3. The image and the preimage of a convex set under a linear map, or an affine map, are convex, because such a map sends $ax + by$ to $a\,T(x) + b\,T(y)$ when $a + b = 1$.
4. In a normed space over $\mathbb{R}$, each open or closed ball is convex. For $\|x - c\| \le r$ and $\|y - c\| \le r$, the triangle inequality gives $\|ax + by - c\| = \|a(x - c) + b(y - c)\| \le ar + br = r$.
5. A union of two convex sets need not be convex. In $\mathbb{R}$, the set $\{0, 1\}$ is not convex, since it does not contain $1/2$.

Property 2 makes the next definition possible.

**Definition (convex hull).** The *convex hull* of a set $s \subseteq E$ is the intersection of all convex sets that contain $s$. Write it $\operatorname{conv}(s)$.

::: mathlib
`convexHull` · `Mathlib.Analysis.Convex.Hull`

`convexHull 𝕜 : ClosureOperator (Set E)` is built with `ClosureOperator.ofCompletePred` from the predicate `Convex 𝕜` and the fact that it is closed under intersections. So `convexHull 𝕜 s` is the smallest convex set that contains `s`, and the general lemmas on closure operators apply to it.

<?decl convexHull?>
:::

The hull is convex by property 2, and it contains $s$. A convex set $t$ with $s \subseteq t$ is one of the sets in the intersection, so $\operatorname{conv}(s) \subseteq t$. So the hull is the smallest convex set that contains $s$. Three properties make it a closure operator: $s \subseteq \operatorname{conv}(s)$; $s \subseteq t$ gives $\operatorname{conv}(s) \subseteq \operatorname{conv}(t)$; and $\operatorname{conv}(\operatorname{conv}(s)) = \operatorname{conv}(s)$. A set $s$ is convex if and only if $\operatorname{conv}(s) = s$. The intersection gives the hull from the outside. Theorem 2 below gives it from the inside, by convex combinations.

**Definition (convex function).** Let $s \subseteq E$ be convex. A function $f : s \to \mathbb{R}$ is *convex on $s$* if
$$f(ax + by) \le a f(x) + b f(y)$$
for all $x, y \in s$ and all $a, b \ge 0$ with $a + b = 1$.

::: mathlib
`ConvexOn` · `Mathlib.Analysis.Convex.Function`

`ConvexOn 𝕜 s f` is the conjunction of `Convex 𝕜 s` and the inequality `f (a • x + b • y) ≤ a • f x + b • f y`. The function has type `E → β`, with values in an ordered additive monoid `β` with a scalar action of `𝕜`, so it can take values in $\mathbb{R}$, in an ordered vector space or in a product. The values of `f` outside `s` play no part.

<?decl ConvexOn?>
:::

The inequality says that the graph of $f$ over the segment $[x, y]$ lies below the chord from $(x, f(x))$ to $(y, f(y))$. A *concave* function is one whose negative is convex. The first properties are these.

1. An affine function $x \mapsto \varphi(x) + c$, with $\varphi$ linear, is convex and concave, since the inequality is an equality.
2. A sum of convex functions is convex, and so is a multiple $cf$ with $c \ge 0$. The maximum of two convex functions is convex: $f(ax + by) \le a f(x) + b f(y) \le a \max(f, g)(x) + b \max(f, g)(y)$, and the same for $g$.
3. If $f$ is convex on $s$ and $T$ is an affine map, then $f \circ T$ is convex on the preimage $T^{-1}(s)$.
4. The *epigraph* $\{(x, t) : x \in s,\ f(x) \le t\}$ is a convex subset of $E \times \mathbb{R}$ if and only if $f$ is convex. For points $(x, t)$ and $(y, u)$ of the epigraph, $f(ax + by) \le a f(x) + b f(y) \le at + bu$. Conversely, apply convexity of the epigraph to $(x, f(x))$ and $(y, f(y))$.
5. Each sublevel set $\{x \in s : f(x) \le r\}$ is convex, because $f(x), f(y) \le r$ gives $f(ax + by) \le ar + br = r$. The converse is false: a monotone function on $\mathbb{R}$ has convex sublevel sets, and it need not be convex.
6. In a normed space, the norm is convex: $\|ax + by\| \le a\|x\| + b\|y\|$.

### Theorems and proofs

**Lemma 1 (convex combinations).** Let $s$ be convex, let $p_1, \dots, p_n \in s$ and let $w_1, \dots, w_n \ge 0$ with $\sum_i w_i = 1$. Then $\sum_i w_i p_i \in s$.

*Proof.* Induction on $n$. For $n = 1$, $w_1 = 1$ and the point is $p_1$. Let $n \ge 2$ and put $W = w_1 + \dots + w_{n-1}$, so $W + w_n = 1$. If $W = 0$, then $w_1 = \dots = w_{n-1} = 0$ and the point is $p_n \in s$. If $W > 0$, put $q = \sum_{i < n} (w_i / W) p_i$. The weights $w_i / W$ are nonnegative and have the sum $1$, so $q \in s$ by the induction hypothesis. Then $\sum_i w_i p_i = Wq + w_n p_n$, with $W, w_n \ge 0$ and $W + w_n = 1$. So the point is in $[q, p_n] \subseteq s$. $\square$

The converse holds trivially: the case $n = 2$ of the lemma is the definition. In the library the lemma is `Convex.sum_mem`, and `convex_iff_sum_mem` is the equivalence.

**Theorem 2 (the hull by convex combinations).** For each set $s \subseteq E$, the hull $\operatorname{conv}(s)$ is the set $C$ of all convex combinations of finitely many points of $s$.

*Proof.* First, $C \subseteq \operatorname{conv}(s)$. The hull is convex and contains $s$, so it contains each convex combination of points of $s$ by Lemma 1.

Second, $\operatorname{conv}(s) \subseteq C$. Since the hull is the smallest convex set that contains $s$, it is sufficient to show that $C$ is convex and contains $s$. Each $p \in s$ is the combination $1 \cdot p$. Let $x = \sum_i u_i p_i$ and $y = \sum_j v_j q_j$ be in $C$, and let $a, b \ge 0$ with $a + b = 1$. Then
$$ax + by = \sum_i (a u_i) p_i + \sum_j (b v_j) q_j.$$
The weights $a u_i$ and $b v_j$ are nonnegative, and their sum is $a \cdot 1 + b \cdot 1 = 1$. So $ax + by$ is a convex combination of the points $p_i$ and $q_j$ of $s$, and it is in $C$. $\square$

In the library this is `convexHull_eq`, stated with `Finset.centerMass`. The proof by the two inclusions is also the proof in Mathlib.

**Theorem 3 (inequality of Jensen).** Let $f$ be convex on $s$, let $p_1, \dots, p_n \in s$, and let $w_1, \dots, w_n \ge 0$ with $\sum_i w_i = 1$. Then
$$f\Bigl(\sum_i w_i p_i\Bigr) \le \sum_i w_i f(p_i).$$

::: mathlib
`ConvexOn.map_sum_le` · `Mathlib.Analysis.Convex.Jensen`

`hf.map_sum_le h₀ h₁ hmem : f (∑ i ∈ t, w i • p i) ≤ ∑ i ∈ t, w i • f (p i)` for `hf : ConvexOn 𝕜 s f`, nonnegative weights `h₀`, the sum condition `h₁ : ∑ i ∈ t, w i = 1` and the points `hmem : ∀ i ∈ t, p i ∈ s`. The index set is a `Finset`. The library proof reduces it to `ConvexOn.map_centerMass_le`, the form with weights of any positive sum.

<?decl ConvexOn.map_sum_le?>
:::

*Proof.* Induction on $n$, as in Lemma 1. For $n = 1$ both sides are $f(p_1)$. Let $n \ge 2$ and $W = w_1 + \dots + w_{n-1}$. If $W = 0$, both sides are $f(p_n)$. If $W > 0$, put $q = \sum_{i < n} (w_i / W) p_i$. Lemma 1 gives $q \in s$, and the induction hypothesis gives
$$f(q) \le \sum_{i < n} \frac{w_i}{W} f(p_i).$$
Since $\sum_i w_i p_i = Wq + w_n p_n$ with $W + w_n = 1$, the definition of convexity gives
$$f\Bigl(\sum_i w_i p_i\Bigr) \le W f(q) + w_n f(p_n) \le \sum_{i < n} w_i f(p_i) + w_n f(p_n).$$
The second step multiplies the induction hypothesis by $W > 0$. $\square$

**Corollary 4 (maximum principle).** Let $f$ be convex on a convex set $s$, and let $x$ be in the hull of a set $t \subseteq s$. Then $f(x) \le \sup_{y \in t} f(y)$. If $t$ is finite, then $f(x) \le f(y)$ for some $y \in t$.

*Proof.* By Theorem 2, $x = \sum_i w_i p_i$ for some points $p_i \in t$ and weights $w_i \ge 0$ with sum $1$. By Theorem 3, $f(x) \le \sum_i w_i f(p_i) \le \max_i f(p_i)$, because a weighted mean is at most the largest of the values. $\square$

In the library this is `ConvexOn.exists_ge_of_mem_convexHull`. It says that a convex function on a polytope takes its maximum at a vertex.

### Examples

**Example (the hull of three points).** Let $p, q, r$ be three points of $\mathbb{R}^2$ that are not on a line. By Theorem 2, the hull of $\{p, q, r\}$ is the set of points $ap + bq + cr$ with $a, b, c \ge 0$ and $a + b + c = 1$. This is the closed triangle with the vertices $p, q, r$. For $p = (0, 0)$, $q = (1, 0)$ and $r = (0, 1)$, the hull is $\{(x, y) : x, y \ge 0,\ x + y \le 1\}$, since $(x, y) = (1 - x - y)p + xq + yr$.

**Example (the hull of a circle).** Let $S$ be the unit circle in $\mathbb{R}^2$. The closed unit disc $D$ is convex and contains $S$, so $\operatorname{conv}(S) \subseteq D$. Conversely, a point $z$ with $\|z\| \le 1$ is on a chord of the circle: the line through $z$ in the direction $(1, 0)$ meets $S$ in two points $u$ and $v$, and $z \in [u, v]$. So $\operatorname{conv}(S) = D$. Each point of $D$ is a convex combination of two points of $S$.

**Example (the mean of the squares).** The function $x \mapsto x^2$ is convex on $\mathbb{R}$, since
$$a x^2 + b y^2 - (ax + by)^2 = ab(x - y)^2 \ge 0$$
when $a + b = 1$. Theorem 3 with $w_i = 1/n$ gives $\bigl(\tfrac1n \sum_i x_i\bigr)^2 \le \tfrac1n \sum_i x_i^2$. This is the inequality of the arithmetic and quadratic means.

**Example (the weighted geometric mean).** Section 3 of this chapter shows that the exponential is convex on $\mathbb{R}$. For $x_i > 0$ and weights $w_i \ge 0$ with sum $1$, apply Theorem 3 to $\exp$ and the points $\log x_i$:
$$\prod_i x_i^{w_i} = \exp\Bigl(\sum_i w_i \log x_i\Bigr) \le \sum_i w_i x_i.$$
This is the inequality of the weighted arithmetic and geometric means.

**Counterexample (a function with convex sublevel sets).** The function $f(x) = x^3$ on $\mathbb{R}$ is monotone, so each sublevel set $\{x : x^3 \le r\}$ is the interval $(-\infty, r^{1/3}]$, which is convex. But $f$ is not convex: with $x = -2$, $y = 0$ and $a = b = 1/2$, $f(-1) = -1$, while $\tfrac12 f(-2) + \tfrac12 f(0) = -4$. Such a function is *quasiconvex*, which Section 2 treats.

### The library around it

The file `Mathlib.Analysis.Convex.Basic` has the closure properties of convex sets: `Convex.inter`, `convex_sInter`, `Convex.linear_image`, `Convex.is_linear_preimage`, `Convex.affinity` and `convex_segment`. The forms with strict weights are `convex_iff_forall_pos` and `convexOn_iff_forall_pos`, and they skip the trivial cases $a = 0$ and $b = 0$. Section 4 of this chapter treats the topology of convex sets.

The file `Mathlib.Analysis.Convex.Hull` has `subset_convexHull`, `convex_convexHull` and `convexHull_min`, which are the three facts in the remarks after the definition of the hull. The file `Mathlib.Analysis.Convex.Combination` has `Convex.sum_mem`, which is Lemma 1, and `convexHull_eq`, which is Theorem 2. The version for a finite set of points is `Set.Finite.convexHull_eq`. The theorem of Carathéodory in `Mathlib.Analysis.Convex.Caratheodory` sharpens Theorem 2: in dimension $d$, a convex combination of $d + 1$ points is enough.

The file `Mathlib.Analysis.Convex.Function` has `ConvexOn.add`, `ConvexOn.sup`, `ConvexOn.comp_affineMap`, `ConvexOn.convex_epigraph` and `ConvexOn.convex_le`, which are the properties 2 to 5 after the definition. The file `Mathlib.Analysis.Convex.Jensen` has `ConvexOn.map_centerMass_le` and the concave form `ConcaveOn.le_map_sum`. Section 8 of this chapter proves the form of the inequality of Jensen for integrals.

### Exercises

1. (A) Show that the set of $(x, y) \in \mathbb{R}^2$ with $y \ge x^2$ is convex, and that its complement is not convex.
2. (A) Let $s$ and $t$ be convex subsets of $E$. Show that $s + t = \{x + y : x \in s,\ y \in t\}$ is convex.
3. (A) Show that the hull of $\{(1, 0), (0, 1), (-1, 0), (0, -1)\}$ in $\mathbb{R}^2$ is the closed unit ball of the norm $|x| + |y|$.
4. (A) Let $f$ be convex on $s$. Show that the set of points where $f$ has its minimum on $s$ is convex.
5. (B) Show that $\operatorname{conv}(s + t) = \operatorname{conv}(s) + \operatorname{conv}(t)$ for subsets $s, t$ of $E$.
6. (B) Prove the inequality of Hölder for finite sums from Theorem 3. For $p > 1$ and $1/p + 1/q = 1$, apply the inequality of the weighted means to $x^p$ and $y^q$.
7. (B) Let $f$ be convex on $\mathbb{R}$ and bounded above. Show that $f$ is constant.
8. (C) Let $f$ be convex on a convex set $s$ and let $x, y, z$ be points of $s$ with $y \in [x, z]$ and $y \ne x, z$. Show that $f(y) \ge f(x)$ gives $f(z) \ge f(y)$. Compare with `ConvexOn.le_left_of_right_le`.

### Notes and history

Convex sets and the inequality of Jensen for finite sums are classical. The description of the hull by convex combinations and the maximum principle are the basis of linear programming and of the theory of polytopes. In Mathlib, `Convex` and `ConvexOn` are stated over an ordered semiring of scalars, so the same definitions apply over $\mathbb{Q}$, over $\mathbb{R}$ and over the nonnegative reals. The files `Mathlib.Analysis.Convex.Basic` and `Mathlib.Analysis.Convex.Function` have the authors Alexander Bentkamp, Yury Kudryashov, Yaël Dillies and François Dupuis, the file `Mathlib.Analysis.Convex.Hull` has the authors Yury Kudryashov and Yaël Dillies, and the file `Mathlib.Analysis.Convex.Jensen` has the authors Alexander Bentkamp and Yury Kudryashov.

### Reference

<?reference?>
