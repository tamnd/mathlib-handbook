---
title: Closed thickenings and the separation of compact sets
kind: theory
modules:
  - Mathlib.Topology.MetricSpace.Thickening
  - Mathlib.Topology.MetricSpace.HausdorffDistance
explains:
  E2: [Metric.cthickening, IsCompact.exists_infEDist_eq_edist, IsCompact.cthickening_eq_biUnion_closedBall, Bornology.IsBounded.cthickening, IsCompact.cthickening, Metric.closure_eq_iInter_cthickening', IsCompact.exists_cthickening_subset_open, Metric.hasBasis_nhdsSet_cthickening, Disjoint.exists_cthickenings, Disjoint.exists_thickenings, IsOpen.exists_iUnion_isClosed, Metric.hausdorffDist, Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded, Metric.hausdorffEDist_closure]
  E1: auto
lower:
  Metric.cthickening: "a set defined by one inequality for the distance to a set, with its main facts in the E2 lemmas of this section"
  IsCompact.exists_infEDist_eq_edist: "the extreme value theorem for the continuous distance function on a compact set"
  IsCompact.cthickening_eq_biUnion_closedBall: "a direct corollary of the attained infimum on a compact set"
  Bornology.IsBounded.cthickening: "a two line estimate with the triangle inequality"
  IsCompact.cthickening: "closed and bounded sets of a proper space are compact, a direct corollary"
  Metric.closure_eq_iInter_cthickening': "the closure criterion by the distance to a set, applied to small radii"
  IsCompact.exists_cthickening_subset_open: "a short argument with the positive minimum of a continuous function on a compact set"
  Metric.hasBasis_nhdsSet_cthickening: "a filter form of IsCompact.exists_cthickening_subset_open"
  Disjoint.exists_cthickenings: "the same positive minimum argument as IsCompact.exists_cthickening_subset_open, for two sets"
  Disjoint.exists_thickenings: "a direct corollary of Disjoint.exists_cthickenings, since open thickenings lie in closed ones"
  IsOpen.exists_iUnion_isClosed: "a short construction with the continuous distance to the complement"
  Metric.hausdorffDist: "the real form of Metric.hausdorffEDist, which has its E3 treatment in Section 9"
  Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded: "a two line estimate with one point of each set"
  Metric.hausdorffEDist_closure: "a corollary of the triangle inequality and the zero criterion for the Hausdorff distance"
families: []
requires: [V13.C01, V13.C02, V13.C03, V13.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Closed thickenings and the separation of compact sets

### Overview

Section 3 of this chapter lists the library of the distance from a point to a set, the thickenings of a set and the Hausdorff distance. This section proves the facts of that library that use compactness or the closed thickening. A compact set has a nearest point to each point of the space. Around a compact set, the closed thickenings form a basis of neighbourhoods. A compact set and a disjoint closed set have disjoint thickenings. Each open set is an increasing union of closed sets. The last part treats the real form of the Hausdorff distance of Section 9 and its finiteness for bounded sets.

All proofs use one tool: the function $x \mapsto d(x, E)$ is $1$-Lipschitz, so it is continuous, and it is $0$ exactly on the closure of $E$ (Section 3). On a compact set, a continuous function has a minimum, by Chapter 5.

### Definitions

Let $X$ be an extended pseudometric space with distance $d$. As in Section 9, $d(x, E) = \inf_{y \in E} d(x, y)$ is the distance from $x$ to a set $E \subseteq X$, with $d(x, \emptyset) = \infty$. For a real number $\delta$, the open thickening is $E_\delta = \{x : d(x, E) < \delta\}$, as in Section 3.

**Definition (Closed thickening).** For $E \subseteq X$ and a real number $\delta$, the closed thickening of $E$ with radius $\delta$ is the set $\{x \in X : d(x, E) \le \delta\}$. For $\delta < 0$, the radius counts as $0$.

The closed thickening is the preimage of $[0, \delta]$ under a continuous function, so it is closed. It contains $E_\delta$ and the closure of $E$. With radius $0$ it is the closure of $E$, since $d(x, E) = 0$ exactly when $x \in \overline{E}$. In general it can be larger than the closure of $E_\delta$ (Example 2).

::: mathlib
`Metric.cthickening` · `Mathlib.Topology.MetricSpace.Thickening`

The closed thickening `Metric.cthickening δ E`, defined as the set of $x$ with `Metric.infEDist x E ≤ ENNReal.ofReal δ`, so that a negative radius gives the closure. The facts above are `Metric.isClosed_cthickening`, `Metric.thickening_subset_cthickening` and `Metric.cthickening_zero`.

<?decl Metric.cthickening?>
:::

**Definition (Real Hausdorff distance).** Let $X$ be a pseudometric space and $s, t \subseteq X$. The real Hausdorff distance of $s$ and $t$ is the real number $d_H(s, t)$ when $d_H(s, t) < \infty$, and $0$ when $d_H(s, t) = \infty$.

The value $0$ for an infinite distance is a convention that makes the function total. So a statement about the real form usually needs the hypothesis $d_H(s, t) < \infty$, and Proposition 9 gives it for nonempty bounded sets.

::: mathlib
`Metric.hausdorffDist` · `Mathlib.Topology.MetricSpace.HausdorffDistance`

The real form of `Metric.hausdorffEDist`, defined with `ENNReal.toReal`. Lemmas such as `Metric.hausdorffDist_triangle` take the hypothesis `Metric.hausdorffEDist s t ≠ ⊤`.

<?decl Metric.hausdorffDist?>
:::

### Theorems and proofs

Let $X$ be an extended pseudometric space, unless the statement says otherwise.

**Proposition 1 (Nearest points).** Let $K \subseteq X$ be compact and nonempty, and let $x \in X$. Then there is $y \in K$ with $d(x, K) = d(x, y)$.

*Proof.* The function $y \mapsto d(x, y)$ is continuous on $K$, with values in $[0, \infty]$. A continuous function on a nonempty compact set has a minimum, by Chapter 5. At a point $y$ of minimum, $d(x, y)$ is the infimum $d(x, K)$. $\square$

- `IsCompact.exists_infEDist_eq_edist`: Proposition 1, with `IsCompact.exists_isMinOn` for the minimum.

**Corollary 2 (Closed thickening of a compact set).** Let $K \subseteq X$ be compact and $\delta \ge 0$. Then the closed thickening of $K$ with radius $\delta$ is the union of the closed balls $\{x : d(x, y) \le \delta\}$ with $y \in K$.

*Proof.* If $d(x, y) \le \delta$ for some $y \in K$, then $d(x, K) \le \delta$. Conversely, let $d(x, K) \le \delta$. Then $K$ is not empty, since $d(x, \emptyset) = \infty$. Proposition 1 gives $y \in K$ with $d(x, y) = d(x, K) \le \delta$. $\square$

- `IsCompact.cthickening_eq_biUnion_closedBall`: Corollary 2, for a pseudometric space. Example 1 shows that compactness is needed.

**Proposition 3 (Bounded and compact thickenings).** Let $X$ be a pseudometric space, $E \subseteq X$ and $\delta$ real. If $E$ is bounded, then each closed thickening of $E$ is bounded. If $X$ is proper and $E$ is compact, then each closed thickening of $E$ is compact.

*Proof.* Let $E$ be bounded, with $E \subseteq \{y : d(x_0, y) \le R\}$. Let $d(x, E) \le \delta$ and $\varepsilon > 0$. There is $y \in E$ with $d(x, y) < \max(\delta, 0) + \varepsilon$, so $d(x_0, x) < R + \max(\delta, 0) + \varepsilon$. So the thickening lies in a closed ball. If $X$ is proper and $E$ is compact, then $E$ is bounded, and its closed thickening is closed and bounded, so compact. $\square$

- `Bornology.IsBounded.cthickening`: the first part of Proposition 3.
- `IsCompact.cthickening`: the second part, under `[ProperSpace α]`.

**Proposition 4 (The closure by small radii).** Let $E \subseteq X$, and let $S$ be a set of real numbers with a point in $(0, \varepsilon]$ for each $\varepsilon > 0$. Then $\overline{E}$ is the intersection of the closed thickenings of $E$ with radius $\delta \in S$.

*Proof.* Each closed thickening contains $\overline{E}$, since $d(x, E) = 0$ for $x \in \overline{E}$. Conversely, let $x$ be in each of these thickenings. For each $\varepsilon > 0$, there is $\delta \in S$ with $0 < \delta \le \varepsilon$, so $d(x, E) \le \varepsilon$. So $d(x, E) = 0$, and $x \in \overline{E}$. $\square$

- `Metric.closure_eq_iInter_cthickening'`: Proposition 4. With $S = (0, \infty)$ it is `Metric.closure_eq_iInter_cthickening`, and with $S = \{1/(n+1) : n \in \mathbb{N}\}$ it gives a countable intersection.

**Theorem 5 (Thickenings inside an open set).** Let $K \subseteq X$ be compact and $U \subseteq X$ open with $K \subseteq U$. Then there is $\delta > 0$ such that the closed thickening of $K$ with radius $\delta$ lies in $U$.

*Proof.* If $K = \emptyset$, then each closed thickening of $K$ is empty, so take $\delta = 1$. Let $K \ne \emptyset$, and let $F = X \setminus U$. The set $F$ is closed. For $y \in K$, the point $y$ is not in $F = \overline{F}$, so $d(y, F) > 0$. The function $y \mapsto d(y, F)$ is continuous, so it has a minimum $m > 0$ on $K$. Choose a real $\delta$ with $0 < 2\delta < m$. Let $d(x, K) \le \delta$. There is $y \in K$ with $d(x, y) < 2\delta$. The Lipschitz property gives $d(y, F) \le d(x, F) + d(x, y)$, so $d(x, F) \ge m - d(x, y) > m - 2\delta > 0$. So $x \notin F$, that is, $x \in U$. $\square$

::: mathlib
`IsCompact.exists_cthickening_subset_open` · `Mathlib.Topology.MetricSpace.Thickening`

Theorem 5 in an extended pseudometric space. The open form `IsCompact.exists_thickening_subset_open` follows, since the open thickening lies in the closed one.

<?decl IsCompact.exists_cthickening_subset_open?>
:::

A set $N$ is a neighbourhood of a set $K$ if it contains an open set that contains $K$. Theorem 5 says that the closed thickenings of a compact set are cofinal among its neighbourhoods.

**Corollary 6 (Basis of neighbourhoods).** Let $K \subseteq X$ be compact. The closed thickenings of $K$ with radius $\delta > 0$ form a basis of the neighbourhoods of $K$.

*Proof.* For $\delta > 0$, the closed thickening contains $K_\delta$, which is open and contains $K$. So it is a neighbourhood of $K$. Conversely, a neighbourhood of $K$ contains an open set $U \supseteq K$, and $U$ contains a closed thickening of $K$ with positive radius, by Theorem 5. $\square$

- `Metric.hasBasis_nhdsSet_cthickening`: Corollary 6, as a basis of the filter `nhdsSet K`. The open form is `Metric.hasBasis_nhdsSet_thickening`.

**Theorem 7 (Separation by thickenings).** Let $K \subseteq X$ be compact and $F \subseteq X$ closed, with $K \cap F = \emptyset$. Then there is $\delta > 0$ such that the closed thickenings of $K$ and of $F$ with radius $\delta$ are disjoint. In particular $K_\delta \cap F_\delta = \emptyset$.

*Proof.* If $K = \emptyset$, take $\delta = 1$. Otherwise, as in the proof of Theorem 5, the function $y \mapsto d(y, F)$ has a minimum $m > 0$ on $K$. Choose a real $\delta$ with $0 < 3\delta < m$. Suppose that $d(x, K) \le \delta$ and $d(x, F) \le \delta$. There is $y \in K$ with $d(x, y) < 2\delta$. Then $d(y, F) \le d(x, F) + d(x, y) < \delta + 2\delta < m$, which is false. The last claim follows, since open thickenings lie in closed ones. $\square$

::: mathlib
`Disjoint.exists_cthickenings` · `Mathlib.Topology.MetricSpace.Thickening`

Theorem 7: from `Disjoint s t`, `IsCompact s` and `IsClosed t`, some $\delta > 0$ gives `Disjoint (Metric.cthickening δ s) (Metric.cthickening δ t)`.

<?decl Disjoint.exists_cthickenings?>
:::

- `Disjoint.exists_thickenings`: the form of Theorem 7 for the open thickenings.

Theorem 7 needs compactness of one set. Two disjoint closed sets can be at distance $0$ (Example 3). In that case no thickenings separate them, but the open sets $\{x : d(x, K) < d(x, F)\}$ and $\{x : d(x, F) < d(x, K)\}$ still separate them. This is the proof that a metric space is normal, in Chapter 4.

**Proposition 8 (Open sets are unions of closed sets).** Let $U \subseteq X$ be open. Then there are closed sets $F_0 \subseteq F_1 \subseteq \dots$ with $\bigcup_n F_n = U$.

*Proof.* Let $C = X \setminus U$, and let $F_n = \{x : d(x, C) \ge 2^{-n}\}$. Each $F_n$ is closed, as the preimage of $[2^{-n}, \infty]$ under a continuous function, and the sequence increases. A point of $C$ has $d(x, C) = 0$, so $F_n \subseteq U$. A point $x \in U$ is not in the closed set $C$, so $d(x, C) > 0$, and then $d(x, C) \ge 2^{-n}$ for some $n$. $\square$

- `IsOpen.exists_iUnion_isClosed`: Proposition 8, with a monotone sequence `F : ℕ → Set α`. The proof in the source uses the powers of a fixed number in $(0, 1)$ in place of $2^{-n}$.

**Proposition 9 (Finite Hausdorff distance).** Let $X$ be a pseudometric space and let $s, t \subseteq X$ be nonempty and bounded. Then $d_H(s, t) < \infty$.

*Proof.* Choose $x_0 \in s$ and $y_0 \in t$, and $R$ with $d(x, x_0) \le R$ for $x \in s$ and $d(y, y_0) \le R$ for $y \in t$. For $x \in s$, $d(x, t) \le d(x, y_0) \le R + d(x_0, y_0)$. For $y \in t$, $d(y, s) \le d(y, x_0) \le R + d(x_0, y_0)$. So $d_H(s, t) \le R + d(x_0, y_0)$. $\square$

- `Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded`: Proposition 9.

**Proposition 10 (Closures do not change the Hausdorff distance).** For $s, t \subseteq X$, $d_H(\overline{s}, \overline{t}) = d_H(s, t)$.

*Proof.* The sets $s$ and $\overline{s}$ have the same closure, so $d_H(s, \overline{s}) = 0$ by the zero criterion of Section 9. In the same way $d_H(t, \overline{t}) = 0$. The triangle inequality gives $d_H(\overline{s}, \overline{t}) \le d_H(\overline{s}, s) + d_H(s, t) + d_H(t, \overline{t}) = d_H(s, t)$. The same argument with the roles of the sets exchanged gives the reverse inequality. $\square$

- `Metric.hausdorffEDist_closure`: Proposition 10. The real forms are `Metric.hausdorffDist_closure`, `Metric.hausdorffDist_closure₁` and `Metric.hausdorffDist_closure₂`.

### Examples

**Example 1 (Compactness in Corollary 2).** In $\mathbb{R}$, let $E = (0, 1]$ and $\delta = 1$. Then $d(x, E) \le 1$ exactly for $x \in [-1, 2]$, so the closed thickening is $[-1, 2]$. The union of the closed balls $[y - 1, y + 1]$ with $y \in (0, 1]$ is $(-1, 2]$. The point $-1$ has distance $1$ to $E$, but no point of $E$ is at distance $1$ from it, since the infimum is not attained. So Corollary 2 needs compactness, or at least a closed set in a proper space.

**Example 2 (A discrete space).** Let $X$ have at least two points, with $d(x, y) = 1$ for $x \ne y$. Let $E = \{a\}$ and $\delta = 1$. The open thickening $E_1$ is $\{a\}$, which is closed. The closed thickening with radius $1$ is all of $X$. So the closed thickening can be larger than the closure of the open thickening. In $\mathbb{R}^n$ the two sets are equal for $\delta > 0$ (Exercise 3).

**Example 3 (Two closed sets at distance $0$).** In $\mathbb{R}$, let $s = \{n : n \ge 2\}$ and $t = \{n + 1/n : n \ge 2\}$. Both sets are closed, since they have no accumulation points, and they are disjoint. For each $\delta > 0$, choose $n$ with $1/n < \delta$. Then $n \in s$ and $d(n, t) \le 1/n < \delta$, so $n \in s_\delta \cap t_\delta$. So no thickenings with positive radius separate $s$ and $t$, and Theorem 7 needs the compactness of one set.

**Example 4 (An open interval).** Let $U = (0, 1)$ in $\mathbb{R}$. The complement $C$ has $d(x, C) = \min(x, 1 - x)$ for $x \in U$. So the sets of the proof of Proposition 8 are $F_n = [2^{-n}, 1 - 2^{-n}]$, with $F_0 = \emptyset$ and $F_1 = \{1/2\}$. Their union is $U$.

**Example 5 (The convention for the real form).** In $\mathbb{R}$, $d_H(\mathbb{N}, \{0\}) = \infty$, since $d(n, \{0\}) = n$ is not bounded. So the real Hausdorff distance of $\mathbb{N}$ and $\{0\}$ is $0$, and the same holds for $\mathbb{N}$ and $\{1\}$. But the real Hausdorff distance of $\{0\}$ and $\{1\}$ is $1 > 0 + 0$. So the real form satisfies the triangle inequality only under the finiteness hypothesis. For bounded sets, as $[0, 1]$ and $[0, 2]$, the real form is the true value $d_H([0, 1], [0, 2]) = 1$.

### The library around it

Section 3 of this chapter lists the other facts on thickenings. The closed thickening is an intersection of open ones, `Metric.cthickening_eq_iInter_thickening`. In a proper space, Corollary 2 holds for the closure of each set, `Metric.cthickening_eq_biUnion_closedBall`, and the infimum of Proposition 1 is attained on each nonempty closed set, `IsClosed.exists_infDist_eq_dist`. The lemma `Metric.cthickening_mem_nhdsSet` says that a closed thickening with positive radius is a neighbourhood of the set, which is the easy half of Corollary 6.

The real Hausdorff distance carries the lemmas of the extended one, with the finiteness hypothesis where it is needed: `Metric.hausdorffDist_comm`, `Metric.hausdorffDist_triangle` and the closure lemmas of Proposition 10. Section 9 of this chapter treats the extended Hausdorff distance, and `Metric.hausdorffEDist_le_of_mem_edist` is its bound by thickenings: if each set lies in the closed thickening of the other with radius $r$, then $d_H \le r$.

The separation of Theorem 7 is a metric form of the separation of a compact set and a closed set in a regular space, Chapter 4. The thickenings give an explicit radius, and the radius is the same for both sets.

### Exercises

1. (A) In Example 1, check that the closed thickening of $(0, 1]$ with radius $1$ is $[-1, 2]$, and find the closed thickening with radius $1$ of $\{1/n : n \ge 1\}$.
2. (A) Let $\delta \ge 0$. Show that the closed thickening of $E$ with radius $\delta$ is the intersection of the open thickenings $E_{\delta'}$ with $\delta' > \delta$.
3. (B) Let $E \subseteq \mathbb{R}^n$ and $\delta > 0$. Show that the closed thickening of $E$ with radius $\delta$ is the closure of $E_\delta$. Use segments from $x$ to points of $E$ close to $x$.
4. (B) In $\mathbb{R}^2$, show that the closed sets $\{(x, 0) : x \in \mathbb{R}\}$ and $\{(x, 1/x) : x > 0\}$ are disjoint and that no thickenings with positive radius separate them.
5. (B) Deduce from Proposition 8 that each closed set of an extended pseudometric space is a countable intersection of open sets. Find these open sets for the set $\{0\}$ in $\mathbb{R}$.
6. (C) Let $X$ be a proper metric space, $E \subseteq X$ and $\delta \ge 0$. Show that the closed thickening of $E$ with radius $\delta$ is the union of the closed balls with radius $\delta$ about the points of $\overline{E}$. Use Proposition 1 for the compact sets $\overline{E} \cap \{y : d(x, y) \le \delta + 1\}$.
7. (L) State Theorem 7 in Lean for the sets `Set.Icc (0 : ℝ) 1` and `Set.Ici (2 : ℝ)`, and prove it with `Disjoint.exists_cthickenings`, `CompactIccSpace.isCompact_Icc` and `isClosed_Ici`.

### Notes and history

The thickenings of a set are also called its $\delta$-neighbourhoods or parallel sets. The Hausdorff distance has a description by thickenings: $d_H(s, t)$ is the infimum of the $r$ such that each set lies in the closed thickening of the other with radius $r$. In measure theory the thickenings of a closed set approximate it from outside, as in the thickened indicators of Section 3. A standard reference is Burago, Burago and Ivanov, *A course in metric geometry*, Chapter 7.

### Reference

<?reference?>
