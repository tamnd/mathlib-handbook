---
title: Totally bounded hulls, ample sets and convex metric spaces
kind: theory
modules:
  - Mathlib.Analysis.Convex.TotallyBounded
  - Mathlib.Analysis.Convex.AmpleSet
  - Mathlib.Analysis.Convex.MetricSpace
explains:
  E3: [totallyBounded_convexHull]
  E2: [AmpleSet.of_one_lt_codim, AmpleSet.union, AmpleSet.vadd, ampleSet_empty, ampleSet_univ, Convexity.IsConvexDist, Convexity.continuous_convexCombPair]
  E1: auto
lower:
  AmpleSet.of_one_lt_codim: "the basic example of an ample set, the complement of a subspace of codimension at least 2, with a short proof from the connectedness of that complement"
  AmpleSet.union: "a closure property of ample sets with a two line proof, since the components of a union contain the components of each part"
  AmpleSet.vadd: "a closure property of ample sets, the case of a translation of AmpleSet.image"
  ampleSet_empty: "the trivial case of the definition of AmpleSet, with no point to check"
  ampleSet_univ: "a direct consequence of the connectedness of a normed space"
  Convexity.IsConvexDist: "a compatibility class between a metric and an abstract convex structure, with the normed spaces and their convex subsets as the instances"
  Convexity.continuous_convexCombPair: "a continuity lemma that follows from two distance estimates for combinations of two points"
families: []
requires: [V07, V13, V16.C01, V16.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Totally bounded hulls, ample sets and convex metric spaces

### Overview

Section 4 of this chapter lists three short files on the topology of convex sets. This section gives the theory behind them. The three files have one common subject: the interaction of convex combinations with a topology or a metric.

The first file proves that the convex hull of a totally bounded set is totally bounded, in any locally convex space. A consequence is the theorem of Mazur: in a Banach space, the closed convex hull of a compact set is compact. This theorem is the reason that the closed convex hull of a convergent sequence is compact, and it is a standard step in the theory of compact operators and of weak topologies.

The second file defines ample sets. A set is ample when the convex hull of each of its connected components is the whole space. Ample sets come from the method of convex integration in differential topology, where the relation that a solution must satisfy is required to be ample. The main example is the complement of a linear subspace of codimension at least $2$.

The third file treats convex combinations in a metric space with an abstract convex structure. The class `Convexity.IsConvexDist` asks that the distance of two combinations with the same weights is at most the combination of the distances. Under this condition, the combination of two points depends continuously on the weight and on the points.

### Definitions

Let $E$ be a real vector space with a topology that makes the addition and the scalar multiplication continuous. The space is *locally convex* if each neighborhood of $0$ contains a convex neighborhood of $0$. Each normed space is locally convex, since the balls are convex.

A set $s$ in a uniform space is *totally bounded* if, for each entourage, $s$ is covered by finitely many small sets of that entourage. In a topological additive group with its uniform structure, this condition has a simpler form: for each neighborhood $U$ of $0$, there is a finite set $t$ with $s \subseteq t + U$. In a metric space, $s$ is totally bounded if and only if, for each $\varepsilon > 0$, finitely many balls of radius $\varepsilon$ cover $s$.

**Definition (ample set).** A subset $s$ of a real topological vector space $F$ is *ample* if, for each $x \in s$, the convex hull of the connected component of $x$ in $s$ is $F$.

So an ample set is large in a strong sense. Each of its components "surrounds" each point of the space. A nonempty convex set that is not the whole space is never ample, since it is its own hull. The complement of a point in $\mathbb{R}^2$ is ample. The complement of a line in $\mathbb{R}^2$ is not ample: it has two components, the two open half planes, and each half plane is its own convex hull.

**Definition (convex metric space).** Let $X$ be a set with an abstract convex structure, that is, an operation that sends a finite family of points $x_i$ and weights $w_i \ge 0$ with $\sum w_i = 1$ to a point $\sum w_i x_i$ of $X$, with the usual rules of convex combinations. A metric $d$ on $X$ is *convex* if
$$d\Big(\sum_i w_i x_i, \sum_i w_i y_i\Big) \le \sum_i w_i\, d(x_i, y_i)$$
for each such family of weights and each two families of points.

::: mathlib
`Convexity.IsConvexDist` · `Mathlib.Analysis.Convex.MetricSpace`

The class `Convexity.IsConvexDist X` takes `Convexity.ConvexSpace ℝ X` and `MetricSpace X` as arguments. Its field `Convexity.IsConvexDist.dist_iConvexComb_fst_snd_le` states the inequality for a finitely supported family of weights on pairs of points. The instance `Convexity.instIsConvexDistOfIsAffineConvexSpaceReal` covers the normed spaces and their torsors, and `Convexity.IsConvexDist.subtype` covers a convex subset with the induced metric.

<?decl Convexity.IsConvexDist?>
:::

The convex subsets of normed spaces are the main examples, but the abstract setting also covers spaces with no ambient vector space. The proof that a normed space is an example is the triangle inequality with the homogeneity of the norm: $\|\sum w_i x_i - \sum w_i y_i\| \le \sum w_i \|x_i - y_i\|$.

### Theorems and proofs

**Theorem 1 (hulls of totally bounded sets).** Let $E$ be a real locally convex space, and let $s \subseteq E$. Then the convex hull of $s$ is totally bounded if and only if $s$ is totally bounded.

*Proof.* If the hull is totally bounded, then $s$ is totally bounded, since $s$ is a subset of its hull and a subset of a totally bounded set is totally bounded.

For the converse, let $s$ be totally bounded and let $U$ be a neighborhood of $0$. By the continuity of the addition at $(0, 0)$, there is a neighborhood $W$ of $0$ with $W + W \subseteq U$. Since $E$ is locally convex, there is a convex neighborhood $V$ of $0$ with $V \subseteq W$. Since $s$ is totally bounded, there is a finite set $t$ with $s \subseteq t + V$.

The set $t + V$ is not convex in general, but its hull is easy to describe. For two sets $A$ and $B$, the hull of $A + B$ is the sum of the hulls of $A$ and $B$. Since $V$ is convex, its hull is $V$. So
$$\operatorname{conv}(s) \subseteq \operatorname{conv}(t + V) = \operatorname{conv}(t) + V.$$
The hull of a finite set is the image of a standard simplex under a continuous map, so $\operatorname{conv}(t)$ is compact. A compact set is totally bounded, so there is a finite set $t'$ with $\operatorname{conv}(t) \subseteq t' + W$. Then
$$\operatorname{conv}(s) \subseteq t' + W + V \subseteq t' + W + W \subseteq t' + U.$$
Since $U$ is arbitrary, the hull of $s$ is totally bounded. $\square$

::: mathlib
`totallyBounded_convexHull` · `Mathlib.Analysis.Convex.TotallyBounded`

The statement is an equivalence for a real vector space with a uniform structure that makes it a uniform additive group, with `LocallyConvexSpace ℝ E` and `ContinuousSMul ℝ E`. The direction from `s` to its hull is `TotallyBounded.convexHull`. The proof uses `totallyBounded_iff_subset_finite_iUnion_nhds_zero` for the form of total boundedness with neighborhoods of $0$, and `Set.Finite.isCompact_convexHull` for the hull of the finite set.

<?decl totallyBounded_convexHull?>
:::

**Corollary 2 (the theorem of Mazur).** Let $E$ be a complete locally convex space, for example a Banach space, and let $K \subseteq E$ be compact. Then the closed convex hull of $K$ is compact.

*Proof.* The set $K$ is compact, so it is totally bounded. By Theorem 1, its hull is totally bounded. The closure of a totally bounded set is totally bounded, so the closed convex hull, which is the closure of the hull, is totally bounded. A closed subset of a complete space is complete. A complete and totally bounded set is compact. $\square$

The completeness is necessary. In the space $c_{00}$ of finitely supported real sequences with the sup norm, let $K$ consist of $0$ and the points $2^{-n} e_n$ for $n \ge 1$. This set is compact, since the sequence converges to $0$. The points $x_N = \sum_{n \le N} 2^{-n} \cdot 2^{-n} e_n + 2^{-N} \cdot 0$ are convex combinations of points of $K$. They form a Cauchy sequence, and its limit in the completion is $\sum_n 4^{-n} e_n$, which has infinitely many nonzero terms. So the closed convex hull of $K$ in $c_{00}$ is not complete, and it is not compact. Exercise 4 asks for the details.

**Proposition 3 (first ample sets).** Let $F$ be a real topological vector space.

1. The empty set is ample.
2. If $F$ is a normed space, then $F$ itself is ample.
3. The union of two ample sets is ample.
4. A translate $y + s$ of an ample set $s$ is ample.

*Proof.* The empty set has no point, so the condition holds with nothing to check. A normed space is connected, since it is path connected by segments, so the component of each point is $F$, and the hull of $F$ is $F$. For a union, let $x \in s \cup t$, say $x \in s$. The component of $x$ in $s$ is connected and contains $x$, so it is in the component of $x$ in $s \cup t$. The hull of the smaller set is $F$, so the hull of the larger set is $F$. For a translate, the map $z \mapsto y + z$ is an affine homeomorphism. It sends the components of $s$ to the components of $y + s$, and it sends hulls to hulls. The image of $F$ is $F$. $\square$

In Lean, the four parts are `ampleSet_empty`, `ampleSet_univ`, `AmpleSet.union` and `AmpleSet.vadd`. The last one is the case of the translation `ContinuousAffineEquiv.constVAdd` of the general result `AmpleSet.image` for continuous affine equivalences. The converse `AmpleSet.vadd_iff` follows with the inverse translation.

**Theorem 4 (complements of subspaces of codimension at least two).** Let $F$ be a real topological vector space and let $E \subseteq F$ be a linear subspace with $\dim F/E \ge 2$. Then the complement $F \setminus E$ is ample.

*Proof.* The complement $F \setminus E$ is connected. The reason is that the quotient $F/E$ has dimension at least $2$, so the complement of $0$ in $F/E$ is path connected, and a path in it lifts to a path in $F \setminus E$. So the component of each point of $F \setminus E$ is $F \setminus E$ itself, and it remains to show that the hull of $F \setminus E$ is $F$.

A point $y \notin E$ is in its own hull. Let $y \in E$. Since $\dim F/E \ge 2 > 0$, there is a point $x \notin E$. Then $y + x \notin E$, since otherwise $x = (y + x) - y \in E$. In the same way, $y - x \notin E$. The point $y$ is the midpoint of $y + x$ and $y - x$, so $y$ is in the hull of $F \setminus E$. $\square$

In Lean, the theorem is `AmpleSet.of_one_lt_codim`, with the hypothesis `1 < Module.rank ℝ (F ⧸ E)`. The connectedness step is `Submodule.connectedComponentIn_eq_self_of_one_lt_codim`, which rests on `isPathConnected_compl_of_one_lt_codim`. For a subspace of codimension $1$, the complement has two components, the two open half spaces, and the theorem fails.

**Proposition 5 (continuity of combinations of two points).** Let $X$ be a convex metric space. Then the map $[0, 1] \times X \times X \to X$, $(t, x, y) \mapsto t x + (1 - t) y$ is continuous.

*Proof.* Two estimates hold for weights $s, s' \in [0, 1]$ and points $x, y, x', y'$. First, with the same weights, the definition of a convex metric gives
$$d\big(s x + (1 - s) y,\ s x' + (1 - s) y'\big) \le s\, d(x, x') + (1 - s)\, d(y, y') \le d(x, x') + d(y, y').$$
Second, with the same points, $d\big(s x + (1 - s) y,\ s' x + (1 - s') y\big) \le |s - s'|\, d(x, y)$. To see this, assume $s' < s$ and put $r = s - s'$. If $r = 1$, the two points are $x$ and $y$. Otherwise, let $p = (s' x + (1 - s) y)/(1 - r)$, a combination of $x$ and $y$, since $s' + (1 - s) = 1 - r$. Then $s x + (1 - s) y = r x + (1 - r) p$ and $s' x + (1 - s') y = r y + (1 - r) p$. The definition of a convex metric gives the bound $r\, d(x, y) + (1 - r)\, d(p, p) = r\, d(x, y)$. By the triangle inequality,
$$d\big(s x + (1 - s) y,\ s' x' + (1 - s') y'\big) \le |s - s'|\, d(x, y) + d(x, x') + d(y, y').$$
When $(s', x', y')$ tends to $(s, x, y)$, the right side tends to $0$. $\square$

In Lean, the statement is `Convexity.continuous_convexCombPair`, for the map from `unitInterval × X × X`. The two estimates are `Convexity.dist_convexCombPair_convexCombPair_le` and `Convexity.dist_convexCombPair_convexCombPair`. The second one is an equality: the distance is exactly $|s - s'|\, d(x, y)$.

### Examples

**Example 1 (a polygon).** In $\mathbb{R}^2$, let $s = \{(0, 0), (1, 0), (0, 1)\}$. The set $s$ is finite, so it is totally bounded, and Theorem 1 says that its hull, the closed triangle, is totally bounded. Here the hull is compact as the image of a simplex, and Theorem 1 adds nothing. The theorem has content for infinite sets, for example for the sequence of the next example.

**Example 2 (a sequence in $\ell^2$).** In the Hilbert space $\ell^2$, let $x_n = e_n / n$ for $n \ge 1$, where $e_n$ is the $n$-th unit vector. The set $K = \{0\} \cup \{x_n\}$ is compact. By Corollary 2, the closed convex hull of $K$ is compact. It contains the points $\sum_n w_n e_n / n$ with $w_n \ge 0$ and $\sum w_n \le 1$. In contrast, the closed convex hull of the unit vectors $e_n$ is not compact: the $e_n$ have mutual distance $\sqrt2$, so they have no convergent subsequence.

**Example 3 (the complement of a point).** In $\mathbb{R}^n$ with $n \ge 2$, the complement of a point is ample: it is the complement of the subspace $\{0\}$ of codimension $n \ge 2$, translated to the point, and Theorem 4 and Proposition 3 apply. In $\mathbb{R}$, the complement of $0$ has the two components $(-\infty, 0)$ and $(0, \infty)$, and each one is convex, so it is not ample.

**Example 4 (a convex subset as a metric space).** Let $C$ be the closed unit disc in $\mathbb{R}^2$ with the Euclidean metric. Then $C$ with its convex combinations is a convex metric space, by the instance for convex subsets. Proposition 5 shows that the map $(t, x, y) \mapsto t x + (1 - t) y$ is continuous on $[0, 1] \times C \times C$, with no reference to the ambient plane. This is the form in which the result applies to the geodesic homotopies of a convex set.

### The library around it

The library file `Mathlib.Analysis.Convex.MetricSpace` also has the variants `Convexity.continuous_convexCombPair_of_isBounded` and `Convexity.continuous_convexCombPair'`, where the weight is a continuous function and the points are only continuous where the weight is not $0$ or $1$. The basic estimate for many points is `Convexity.dist_iConvexComb_le`, and `Convexity.dist_convexCombPair_left` computes the distance from a combination to one of its two points. For ample sets, `AmpleSet.preimage` and `AmpleSet.image` treat continuous affine equivalences. For compactness, `IsCompact.totallyBounded`, `TotallyBounded.closure` and `TotallyBounded.isCompact_of_isClosed` give the steps of Corollary 2, and `closedConvexHull_eq_closure_convexHull` identifies the closed hull.

### Exercises

1. (A) Show that the convex hull of a bounded subset of a normed space is bounded, with a direct estimate.
2. (A) Show that the complement of a line in $\mathbb{R}^3$ is ample, and that the complement of a plane is not.
3. (A) Show that the union of two parallel lines in $\mathbb{R}^2$ is not ample.
4. (B) Give the details of the example after Corollary 2: show that $(x_N)$ is a Cauchy sequence in $c_{00}$ with no limit in $c_{00}$.
5. (B) In $\mathbb{R}^2$, show that the complement of the closed ray $\{(t, 0) : t \ge 0\}$ and the complement of the closed ray $\{(t, 0) : t \le 0\}$ are ample, and that their intersection is not ample.
6. (B) Let $X$ be a convex metric space. Show that each closed ball of $X$ is convex, that is, it contains each combination of its points.
7. (C) Prove the theorem of Mazur directly in a Banach space: for a compact set $K$ and $\varepsilon > 0$, cover $K$ by finitely many balls of radius $\varepsilon$ and bound the hull with the hull of the centers.

### Notes and history

The theorem of Mazur on the closed convex hull of a compact set is a basic tool of functional analysis, for example in the proof of the theorem of Schauder on compact operators and in the theory of the Bochner integral. Ample sets appear in the method of convex integration of Gromov, which reduces the existence of solutions of some differential relations to a condition on convex hulls. The proof of the theorem of Smale on the eversion of the sphere by convex integration uses this notion. Convex metric spaces in the sense of this section are a version of the convex structures of Takahashi.

### Reference

<?reference?>
