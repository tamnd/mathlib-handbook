---
title: Distances between sets and spaces, and Hausdorff dimension
kind: theory
modules:
  - Mathlib.Topology.MetricSpace.HausdorffDistance
  - Mathlib.Topology.MetricSpace.GromovHausdorff
  - Mathlib.Topology.MetricSpace.HausdorffDimension
explains:
  E3: [Metric.hausdorffEDist, GromovHausdorff.GHSpace, dimH]
  E2: [IsometryEquiv]
  E1: auto
lower:
  IsometryEquiv: "a bijective isometry, a direct definition whose role here is the notion of sameness for the Gromov-Hausdorff space"
families: []
requires: [V13.C01, V13.C03, V13.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Distances between sets and spaces, and Hausdorff dimension

### Overview

A metric measures the distance between two points. Metric geometry also asks how far apart two sets are, how far apart two whole spaces are, and how large a set is at small scales. This section gives the three standard answers. The Hausdorff distance measures the distance between two subsets of one space. The Gromov-Hausdorff distance measures the distance between two compact metric spaces, with no common space given. The Hausdorff dimension measures the size of a set by covers with small sets.

Sections 3, 4 and 6 of this chapter describe the library around these notions. This section states the definitions in standard notation, proves their first properties, and computes them in simple cases.

### Definitions

Let $X$ be an extended pseudometric space, with distance $d$ and values in $[0, \infty]$. For $x \in X$ and $t \subseteq X$, the distance from $x$ to $t$ is $d(x, t) = \inf_{y \in t} d(x, y)$, with $d(x, \emptyset) = \infty$. Section 3 of this chapter treats this function.

**Definition (Hausdorff distance).** For $s, t \subseteq X$, the Hausdorff distance is

$$d_H(s, t) = \max\Big(\sup_{x \in s} d(x, t), \ \sup_{y \in t} d(y, s)\Big) \in [0, \infty].$$

So $d_H(s, t) \le r$ says that each point of $s$ is within $r$ of $t$ and each point of $t$ is within $r$ of $s$, up to the infimum. One supremum alone is not enough: for $s \subseteq t$ the first supremum is $0$, even if $t$ is much larger than $s$. The definition takes the maximum to make the distance symmetric.

The first properties are these. $d_H(s, t) = d_H(t, s)$, and $d_H(s, s) = 0$. The triangle inequality $d_H(s, u) \le d_H(s, t) + d_H(t, u)$ holds (Section 3, `Metric.hausdorffEDist_triangle`). $d_H(s, t) = 0$ if and only if $\overline{s} = \overline{t}$ (Section 3, `Metric.hausdorffEDist_zero_iff_closure_eq_closure`). If $s$ is not empty, then $d_H(s, \emptyset) = \infty$. So $d_H$ is an extended pseudometric on the subsets of $X$, and an extended metric on the closed subsets.

::: mathlib
`Metric.hausdorffEDist` · `Mathlib.Topology.MetricSpace.HausdorffDistance`

The definition for a `PseudoEMetricSpace`, with values in `ℝ≥0∞`, as `(⨆ x ∈ s, infEDist x t) ⊔ ⨆ y ∈ t, infEDist y s`. The real valued form `Metric.hausdorffDist` takes the value $0$ where the extended distance is $\infty$, so most of its lemmas need a hypothesis that the extended distance is finite.

<?decl Metric.hausdorffEDist?>
:::

**Definition (Isometric equivalence).** Let $X$ and $Y$ be metric spaces. An isometric equivalence $f : X \to Y$ is a bijection with $d(f(x), f(y)) = d(x, y)$ for all $x, y \in X$. The spaces $X$ and $Y$ are *isometric* if there is an isometric equivalence $X \to Y$.

An isometric equivalence keeps all metric data, so isometric spaces are the same for metric geometry. The inverse of an isometric equivalence and the composition of two of them are again isometric equivalences, so to be isometric is an equivalence relation, and its classes are the isometry classes below.

- `IsometryEquiv`: the structure of bijective isometries `X ≃ᵢ Y` between extended pseudometric spaces. It extends `Equiv` with the field `IsometryEquiv.isometry_toFun`, and `IsometryEquiv.symm` is the inverse. Section 1 of this chapter lists its library.

**Definition (Gromov-Hausdorff distance and space).** Let $X$ and $Y$ be nonempty compact metric spaces. Their Gromov-Hausdorff distance is

$$d_{GH}(X, Y) = \inf \, d_H(\varphi(X), \psi(Y)),$$

where the infimum is over all metric spaces $Z$ and all isometric embeddings $\varphi : X \to Z$ and $\psi : Y \to Z$. The Gromov-Hausdorff space is the set of isometry classes of nonempty compact metric spaces, with the distance $d_{GH}$.

Two subsets of one space have a Hausdorff distance. Two spaces have no common space, so the definition puts them in all possible common spaces and takes the best result. Isometric spaces have distance $0$, since they have the same embeddings. So the distance is a function of the isometry classes. The first properties are these: $d_{GH}$ is symmetric, it satisfies the triangle inequality, and $d_{GH}(X, Y) = 0$ only if $X$ and $Y$ are isometric. So the Gromov-Hausdorff space is a metric space. It is also complete and separable. Section 4 of this chapter describes the proofs in the library.

::: mathlib
`GromovHausdorff.GHSpace` · `Mathlib.Topology.MetricSpace.GromovHausdorff`

A quantification over all metric spaces is not a legal definition, so Mathlib uses the Kuratowski embedding of Section 4. Each separable metric space embeds isometrically in the space $\ell^\infty$ of bounded real sequences, so `GromovHausdorff.GHSpace` is the quotient of the nonempty compact subsets of $\ell^\infty$ by isometry. The map `GromovHausdorff.toGHSpace` sends a nonempty compact metric space to its class, and `GromovHausdorff.instMetricSpaceGHSpace`, `GromovHausdorff.instCompleteSpaceGHSpace` and `GromovHausdorff.instSecondCountableTopologyGHSpace` give the structure.

<?decl GromovHausdorff.GHSpace?>
:::

The distance of two classes is `GromovHausdorff.ghDist` of their representatives, by `GromovHausdorff.dist_ghDist`. In the library the infimum is over embeddings in $\ell^\infty$ only. The result is the same as the infimum over all $Z$: each pair of embeddings in a space $Z$ gives an upper bound, by `GromovHausdorff.ghDist_le_hausdorffDist`, and the infimum in $\ell^\infty$ is attained, by `GromovHausdorff.ghDist_eq_hausdorffDist`.

**Definition (Hausdorff measure and Hausdorff dimension).** Let $X$ be an extended metric space, $s \subseteq X$ and $d \ge 0$. For $\delta > 0$, let

$$\mu_{H,\delta}^d(s) = \inf \Big\{ \sum_i (\mathrm{diam}\, U_i)^d : s \subseteq \bigcup_i U_i, \ \mathrm{diam}\, U_i \le \delta \Big\},$$

where the infimum is over the countable covers of $s$. The $d$-dimensional Hausdorff measure is $\mu_H^d(s) = \sup_{\delta > 0} \mu_{H,\delta}^d(s)$. The Hausdorff dimension of $s$ is

$$\mathrm{dimH}(s) = \sup \{ d \ge 0 : \mu_H^d(s) = \infty \} \in [0, \infty].$$

A smaller $\delta$ allows fewer covers, so $\mu_{H,\delta}^d(s)$ grows as $\delta$ decreases, and the supremum is a limit. For $d > 0$, a set with one point has diameter $0$, so it has $\mu_H^d = 0$. The function $d \mapsto \mu_H^d(s)$ is $\infty$ below one value and $0$ above it (the theorem below), and this value is $\mathrm{dimH}(s)$. The first properties are these: $s \subseteq t$ gives $\mathrm{dimH}(s) \le \mathrm{dimH}(t)$, a countable union has the supremum of the dimensions, and a Lipschitz map does not increase the dimension (Section 6 of this chapter). The supremum of the empty set is $0$, so a set with $\mu_H^d(s) < \infty$ for all $d$ has dimension $0$.

::: mathlib
`dimH` · `Mathlib.Topology.MetricSpace.HausdorffDimension`

The definition for an `EMetricSpace`, with values in `ℝ≥0∞`, as the supremum of the `d : ℝ≥0` with `μH[d] s = ∞`. The Hausdorff measure `MeasureTheory.Measure.hausdorffMeasure` needs a Borel measurable structure, and `dimH` builds one inside its definition, so the user does not supply it. The lemma `dimH_def` unfolds the definition for a given Borel structure.

<?decl dimH?>
:::

### Theorems and proofs

**Theorem (Bound for the Hausdorff distance).** Let $s, t \subseteq X$ and $r \in [0, \infty]$. Suppose that each $x \in s$ has some $y \in t$ with $d(x, y) \le r$, and each $y \in t$ has some $x \in s$ with $d(y, x) \le r$. Then $d_H(s, t) \le r$.

*Proof.* Let $x \in s$, and choose $y \in t$ with $d(x, y) \le r$. Then $d(x, t) \le d(x, y) \le r$, since $d(x, t)$ is an infimum over $t$. So $\sup_{x \in s} d(x, t) \le r$. The same argument with the roles of $s$ and $t$ exchanged gives $\sup_{y \in t} d(y, s) \le r$. So the maximum is at most $r$. $\square$

::: mathlib
`Metric.hausdorffEDist_le_of_mem_edist` · `Mathlib.Topology.MetricSpace.HausdorffDistance`

The theorem with `edist` and `r : ℝ≥0∞`. Most computations of a Hausdorff distance use it for the upper bound.

<?decl Metric.hausdorffEDist_le_of_mem_edist?>
:::

**Theorem (Diameter bound for the Gromov-Hausdorff distance).** Let $X$ and $Y$ be nonempty compact metric spaces. Then $|\mathrm{diam}\, X - \mathrm{diam}\, Y| \le 2 \, d_{GH}(X, Y)$.

*Proof.* Let $\varphi : X \to Z$ and $\psi : Y \to Z$ be isometric embeddings, and let $r > d_H(\varphi(X), \psi(Y))$. Let $x_1, x_2 \in X$. By the definition of $d_H$, there are $y_1, y_2 \in Y$ with $d(\varphi(x_i), \psi(y_i)) < r$ for $i = 1, 2$. By the triangle inequality in $Z$, and since $\varphi$ and $\psi$ are isometric,

$$d(x_1, x_2) \le d(\varphi(x_1), \psi(y_1)) + d(y_1, y_2) + d(\psi(y_2), \varphi(x_2)) < \mathrm{diam}\, Y + 2r.$$

This holds for all $x_1, x_2$, so $\mathrm{diam}\, X \le \mathrm{diam}\, Y + 2r$. The same argument with $X$ and $Y$ exchanged gives $\mathrm{diam}\, Y \le \mathrm{diam}\, X + 2r$. So $|\mathrm{diam}\, X - \mathrm{diam}\, Y| \le 2r$. Let $r$ decrease to $d_H(\varphi(X), \psi(Y))$, and then take the infimum over all embeddings. $\square$

**Theorem (Jump of the Hausdorff measures).** Let $s \subseteq X$ and $0 \le d < d'$. If $\mu_H^d(s) < \infty$, then $\mu_H^{d'}(s) = 0$. So for each $s$, either $\mu_H^{d'}(s) = 0$ or $\mu_H^d(s) = \infty$.

*Proof.* Let $\delta > 0$, and let $(U_i)$ be a countable cover of $s$ with $\mathrm{diam}\, U_i \le \delta$. For each $i$, $(\mathrm{diam}\, U_i)^{d'} = (\mathrm{diam}\, U_i)^{d' - d} (\mathrm{diam}\, U_i)^d \le \delta^{d' - d} (\mathrm{diam}\, U_i)^d$, since $d' - d > 0$. Add over $i$, and take the infimum over the covers:

$$\mu_{H,\delta}^{d'}(s) \le \delta^{d' - d} \, \mu_{H,\delta}^d(s) \le \delta^{d' - d} \, \mu_H^d(s).$$

The right side tends to $0$ as $\delta \to 0$, since $\mu_H^d(s)$ is finite. The left side grows as $\delta$ decreases, and its limit is $\mu_H^{d'}(s)$. So $\mu_H^{d'}(s) = 0$. $\square$

::: mathlib
`MeasureTheory.Measure.hausdorffMeasure_zero_or_top` · `Mathlib.MeasureTheory.Measure.Hausdorff`

The second form of the theorem, for `d₁ < d₂` in `ℝ`. The lemmas `hausdorffMeasure_of_lt_dimH` and `hausdorffMeasure_of_dimH_lt` state the consequence for `dimH`: the measure is $\infty$ below the dimension and $0$ above it.

<?decl MeasureTheory.Measure.hausdorffMeasure_zero_or_top?>
:::

So $\mu_H^{d}(s) = 0$ for each $d > \mathrm{dimH}(s)$, and $\mu_H^{d}(s) = \infty$ for each $d < \mathrm{dimH}(s)$. To prove $\mathrm{dimH}(s) \le a$, it is enough to find, for each $d > a$, that $\mu_H^d(s) < \infty$. To prove $\mathrm{dimH}(s) \ge a$, it is enough to find, for each $d < a$, that $\mu_H^d(s) > 0$.

### Examples

**Example (An interval and its end points).** In $\mathbb{R}$, let $s = [0, 1]$ and $t = \{0, 1\}$. Each point of $t$ is in $s$, so $\sup_{y \in t} d(y, s) = 0$. For $x \in [0, 1]$, $d(x, t) = \min(x, 1 - x)$, with the largest value $1/2$ at $x = 1/2$. So $d_H(s, t) = 1/2$. The two sets have the same diameter, but the Hausdorff distance sees the gap in the middle of $t$.

**Example (Distance zero, infinite distance).** In $\mathbb{R}$, $d_H(\mathbb{Q}, \mathbb{R}) = 0$, since $\overline{\mathbb{Q}} = \mathbb{R}$, although the sets differ. So $d_H$ is only a pseudometric on all subsets. Next let $s = \{0\}$ and $t = [0, \infty)$. Then $d(y, s) = y$ for $y \in t$, and $\sup_{y \in t} y = \infty$. So $d_H(s, t) = \infty$, and an extended distance is needed.

**Example (A point and a space).** Let $X$ be a compact metric space with at least two points and let $P$ be a space with one point. Then $d_{GH}(P, X) = \mathrm{diam}\, X / 2$. The diameter bound gives $d_{GH}(P, X) \ge \mathrm{diam}\, X / 2$, since $\mathrm{diam}\, P = 0$. For the other bound, let $D = \mathrm{diam}\, X > 0$, and let $Z = X \sqcup \{p\}$ with the distance of $X$ on $X$ and $d(p, x) = D / 2$ for all $x \in X$. This is a metric: the only new triangle inequalities are $d(x, y) \le d(x, p) + d(p, y) = D$, true since $D$ is the diameter, and $d(x, p) \le d(x, y) + d(y, p)$, true since $d(y, p) = d(x, p)$. In $Z$, each point of $X$ is at distance $D/2$ from $p$, so $d_H(\{p\}, X) = D / 2$.

**Example (Two spaces with two points).** For $a > 0$, let $X_a = \{0, a\} \subseteq \mathbb{R}$. Then $d_{GH}(X_a, X_b) = |a - b| / 2$. The diameter bound gives $\ge$. For $\le$, move the two sets so that their midpoints agree: $X_a$ is isometric to $\{-a/2, a/2\}$, and $X_b$ to $\{-b/2, b/2\}$. In $\mathbb{R}$, each point of one set is within $|a - b|/2$ of a point of the other, so the bound for the Hausdorff distance gives $d_H \le |a - b|/2$. In particular, $X_a$ and $X_b$ are the same point of the Gromov-Hausdorff space only if $a = b$.

**Example (A countable set has dimension $0$).** Let $s = \{x_1, x_2, \dots\}$ be countable. For $d > 0$ and each $\delta > 0$, the sets $U_i = \{x_i\}$ cover $s$ and have diameter $0 \le \delta$. So $\mu_{H,\delta}^d(s) \le \sum_i 0^d = 0$, and $\mu_H^d(s) = 0$. No $d > 0$ has $\mu_H^d(s) = \infty$. So $\mathrm{dimH}(s) = 0$. For example, $\mathrm{dimH}(\mathbb{Q}) = 0$, although $\mathbb{Q}$ is dense in $\mathbb{R}$. Section 6 of this chapter states this as `dimH_countable`.

**Example (The unit interval has dimension $1$).** Let $s = [0, 1]$. First let $d > 1$. For $n \ge 1$, cover $s$ by the $n$ intervals $[k/n, (k+1)/n]$. With $\delta = 1/n$ this gives $\mu_{H,1/n}^d(s) \le n \cdot n^{-d} = n^{1 - d} \le 1$. So $\mu_H^d(s) \le 1 < \infty$ for each $d > 1$, and $\mathrm{dimH}(s) \le 1$.

Next let $d < 1$, and let $(U_i)$ be a countable cover of $s$ with $\mathrm{diam}\, U_i \le \delta$. Each $U_i$ is in a closed interval of length $\mathrm{diam}\, U_i$. A well known fact of measure theory, outside the subject of this volume, says that countably many intervals that cover $[0, 1]$ have total length at least $1$. So $\sum_i \mathrm{diam}\, U_i \ge 1$. Since $d - 1 < 0$ and $\mathrm{diam}\, U_i \le \delta$, $(\mathrm{diam}\, U_i)^d \ge \delta^{d - 1} \mathrm{diam}\, U_i$. So $\mu_{H,\delta}^d(s) \ge \delta^{d - 1}$, and this tends to $\infty$ as $\delta \to 0$. So $\mu_H^d(s) = \infty$ for each $d < 1$, and $\mathrm{dimH}(s) \ge 1$. So $\mathrm{dimH}([0, 1]) = 1$. The library proves the general case: a set with nonempty interior in $\mathbb{R}^n$ has dimension $n$, `Real.dimH_of_nonempty_interior`.

### The library around it

The Hausdorff distance is in `Mathlib.Topology.MetricSpace.HausdorffDistance`, with the distance to a set `Metric.infEDist`, the real forms `Metric.infDist` and `Metric.hausdorffDist`, and the closure criterion `Metric.mem_closure_iff_infEDist_zero`. Section 3 of this chapter describes it, with thickenings and the hyperspaces of closed and compact sets.

The Gromov-Hausdorff space is in `Mathlib.Topology.MetricSpace.GromovHausdorff`. Section 4 of this chapter describes the gluing of metric spaces, the Kuratowski embedding `kuratowskiEmbedding`, and the criterion `GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv`: two spaces have the same class if and only if they are isometric.

The Hausdorff dimension is in `Mathlib.Topology.MetricSpace.HausdorffDimension`, and the Hausdorff measures are in `Mathlib.MeasureTheory.Measure.Hausdorff`. Section 6 of this chapter describes the properties of `dimH`: `dimH_mono`, `dimH_union`, `dimH_countable`, `LipschitzWith.dimH_image_le` and `Real.dimH_univ_eq_finrank`.

The reference table at the end of the section lists the declarations of the modules.

### Exercises

1. (A) In $\mathbb{R}^2$, compute the Hausdorff distance between the closed unit disc and the unit circle, and between the closed unit disc and its centre.
2. (A) Show that $d_H(s, t) = d_H(\overline{s}, \overline{t})$ for all $s, t \subseteq X$.
3. (B) Prove the triangle inequality $d_H(s, u) \le d_H(s, t) + d_H(t, u)$ from the triangle inequality for the distance to a set.
4. (B) Let $X$ be a compact metric space and $\varepsilon > 0$. Show that some finite set $F \subseteq X$ has $d_H(F, X) \le \varepsilon$. Deduce that $d_{GH}(F, X) \le \varepsilon$ for the subspace $F$.
5. (B) Show that $d_{GH}([0, a], [0, b]) = |a - b| / 2$ for $a, b \ge 0$.
6. (B) Show that $\mathrm{dimH}(\mathbb{R}) = 1$, from the example on $[0, 1]$ and the rule for countable unions.
7. (B) Let $C$ be the middle third Cantor set. Cover $C$ by the $2^n$ intervals of length $3^{-n}$ of the $n$-th step of the construction, and show that $\mathrm{dimH}(C) \le \log 2 / \log 3$.
8. (C) Let $X$ and $Y$ be nonempty compact metric spaces with $d_{GH}(X, Y) = 0$. Show that $X$ and $Y$ are isometric. (Build maps $X \to Y$ that distort distances by at most $1/n$, and use the compactness of $Y$ and a diagonal argument on a countable dense subset of $X$.)

### Notes and history

The Hausdorff distance and the Hausdorff measures carry the name of Hausdorff. The Gromov-Hausdorff distance carries the names of Gromov and Hausdorff: it extends the Hausdorff distance from subsets of one space to abstract spaces. The compactness theorem of Gromov describes the totally bounded subsets of the Gromov-Hausdorff space, and it is one of the main tools of metric geometry. Standard references are Burago, Burago and Ivanov, *A course in metric geometry*, Chapter 7, and Falconer, *Fractal geometry*, Chapters 2 and 3.

### Reference

<?reference?>
