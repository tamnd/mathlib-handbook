---
title: The covering theorem of Besicovitch and density points
kind: theory
modules:
  - Mathlib.MeasureTheory.Covering.Besicovitch
explains:
  E3: [Besicovitch.exists_disjoint_closedBall_covering_ae, Besicovitch.ae_tendsto_measure_inter_div]
  E1: auto
families: []
requires: [V13, V18.C02, V18.C03]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The covering theorem of Besicovitch and density points

### Overview

The Vitali covering theorem of Section 6 needs a doubling bound: a ball of radius $2r$ must have measure at most a fixed multiple of the measure of the ball of radius $r$. Lebesgue measure satisfies this bound, but many measures on $\mathbb{R}^n$ do not. A measure with a density that vanishes fast at a point, or a measure on a curve in the plane, can fail it. The covering theorem of Besicovitch removes this hypothesis. It uses only the geometry of the space: balls of comparable size that all meet one ball cannot be too many. It holds for every locally finite measure on a finite dimensional real normed space.

The theorem has two forms. The topological form says that from each family of balls with bounded radii, $N$ disjoint subfamilies cover all the centers, with $N$ fixed by the space. The measurable form says that, if each point of a set $s$ has admissible balls of arbitrarily small radius around it, then countably many disjoint admissible balls cover almost all of $s$. This section proves both forms, and then the density theorem of Lebesgue for every locally finite measure: at almost every point of a set $s$, the proportion of a small ball that lies in $s$ tends to $1$.

The section needs the metric spaces of Volume 13 and the measures of Chapters 2 and 3.

### Definitions

Let $(X, d)$ be a metric space. Write $B(x, r)$ for the open ball and $\bar{B}(x, r)$ for the closed ball with center $x$ and radius $r$.

**Definition (Satellite configuration).** Let $N \ge 0$ and $\tau \ge 1$. A *satellite configuration* with $N + 1$ points and parameter $\tau$ is a family of points $c_0, \dots, c_N$ with radii $r_0, \dots, r_N > 0$ such that:

1. for $i \ne j$, either $r_i \le d(c_i, c_j)$ and $r_j \le \tau r_i$, or $r_j \le d(c_i, c_j)$ and $r_i \le \tau r_j$;
2. for $i < N$, $r_i \le d(c_i, c_N)$ and $r_N \le \tau r_i$;
3. for $i < N$, $d(c_i, c_N) \le r_i + r_N$.

Condition 3 says that the last ball meets all the other balls. Conditions 1 and 2 say that no ball contains the center of a later ball, and that a later ball is not much larger than an earlier one. These are the configurations that a greedy choice of balls produces.

**Definition (Besicovitch covering property).** The space $X$ has the *Besicovitch covering property* if there are $N$ and $\tau > 1$ such that $X$ has no satellite configuration with $N + 1$ points and parameter $\tau$.

A single point with any radius is a satellite configuration with $N = 0$, so $N \ge 1$ in a nonempty space. Every finite dimensional real normed space has the property. The proof, in the file `Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace`, bounds the number of points with pairwise distances at least $1$ in the ball of radius $2$, by a comparison of volumes.

### Theorems and proofs

#### The topological form

**Theorem (Besicovitch, topological form).** Let $X$ have no satellite configuration with $N + 1$ points and parameter $\tau > 1$. Let $(c_b, r_b)_{b \in \beta}$ be a family of points and radii with $0 < r_b \le R_0$ for a constant $R_0$. Then there are $N$ subfamilies $\beta_1, \dots, \beta_N \subseteq \beta$, each with pairwise disjoint closed balls $\bar{B}(c_b, r_b)$, such that each center $c_a$ lies in an open ball $B(c_b, r_b)$ with $b$ in one of the $\beta_k$.

*Proof.* *The greedy choice.* Choose indices $b_0, b_1, \dots$ by transfinite induction. At step $i$, let $Z_i$ be the union of the open balls $B(c_{b_j}, r_{b_j})$ for $j < i$. If every center lies in $Z_i$, stop. Otherwise let $R_i$ be the supremum of the radii $r_b$ with $c_b \notin Z_i$. It is positive and at most $R_0$. Since $\tau > 1$, there is $b_i$ with $c_{b_i} \notin Z_i$ and $R_i \le \tau r_{b_i}$. The centers $c_{b_i}$ are distinct, because $c_{b_i} \in Z_{i+1}$, so the construction stops at an ordinal of cardinality at most that of $\beta$. When it stops, each center lies in a chosen open ball.

*The colors.* Give step $i$ the least color $k \ge 0$ that differs from the colors of all steps $j < i$ with $\bar{B}(c_{b_j}, r_{b_j}) \cap \bar{B}(c_{b_i}, r_{b_i}) \ne \emptyset$. Two chosen balls with the same color are disjoint, since the later one avoids the colors of all earlier balls that it meets.

*At most $N$ colors.* Suppose that step $i$ has color $N$. Then for each $k < N$ there is a step $j_k < i$ with color $k$ whose closed ball meets the ball of step $i$. Put $c'_k = c_{b_{j_k}}$, $r'_k = r_{b_{j_k}}$ for $k < N$, and $c'_N = c_{b_i}$, $r'_N = r_{b_i}$. Consider two steps $j < l$ among $j_0, \dots, j_{N-1}, i$. The center of step $l$ is not in $Z_l$, which contains $B(c_{b_j}, r_{b_j})$. So $r_{b_j} \le d(c_{b_j}, c_{b_l})$. The center of step $l$ is also not in $Z_j \subseteq Z_l$, so $r_{b_l} \le R_j \le \tau r_{b_j}$. This gives conditions 1 and 2 of a satellite configuration, and condition 3 holds because the closed balls meet. This contradicts the hypothesis. So all colors are less than $N$, and the subfamilies $\beta_k$ of the steps with color $k - 1$ have the required properties. $\square$

#### The measurable form

**Lemma (One step).** Let $X$ be second countable with the Besicovitch covering property for $N$, and let $\mu$ be a finite measure on $X$ for which open sets are measurable. Let $s \subseteq X$ and let $0 < r(x) \le 1$ for $x \in s$. There is a finite set $t \subseteq s$ with pairwise disjoint balls $\bar{B}(x, r(x))$, $x \in t$, such that
$$\mu\Bigl(s \setminus \bigcup_{x \in t} \bar{B}(x, r(x))\Bigr) \le \frac{N}{N + 1} \, \mu(s).$$

*Proof.* If $\mu(s) = 0$, take $t = \emptyset$. Otherwise the topological form gives $N$ disjoint subfamilies of the balls $\bar{B}(x, r(x))$ whose open balls cover $s$. Let $U_k$ be the union of the closed balls of the subfamily $k$. Each closed ball contains a nonempty open ball, and $X$ has a countable dense set, so a disjoint family of such balls is countable. Thus $U_k$ is measurable. By subadditivity, $\mu(s) \le \sum_{k} \mu(s \cap U_k)$, so some $k$ has $\mu(s \cap U_k) \ge \mu(s)/N > \mu(s)/(N+1)$. Enumerate the balls of this subfamily. By continuity from below (Chapter 2, Section 1), the union $U$ of the first $n$ balls satisfies $\mu(s \cap U) \ge \mu(s)/(N + 1)$ for some $n$. The set $U$ is closed, so it is measurable, and $\mu(s) = \mu(s \cap U) + \mu(s \setminus U)$. Hence $\mu(s \setminus U) \le \mu(s) - \mu(s)/(N+1) = \frac{N}{N+1} \mu(s)$. $\square$

**Theorem (Besicovitch, measurable form).** Let $X$ be a second countable metric space with the Besicovitch covering property, and let $\mu$ be an s-finite measure on $X$ for which open sets are measurable. Let $s \subseteq X$. For each $x \in s$ let $f(x)$ be a set of radii that contains elements of $(0, \delta)$ for every $\delta > 0$, and let $R(x) > 0$. Then there are a countable set $t \subseteq s$ and radii $r(x) \in f(x) \cap (0, R(x))$ for $x \in t$ such that the balls $\bar{B}(x, r(x))$, $x \in t$, are pairwise disjoint and
$$\mu\Bigl(s \setminus \bigcup_{x \in t} \bar{B}(x, r(x))\Bigr) = 0.$$

*Proof.* *Reductions.* Replace $f(x)$ by $f(x) \cap (0, \min(R(x), 1))$. It still contains arbitrarily small radii, and a radius in it is less than $R(x)$ and at most $1$. Next, an s-finite measure is a sum $\mu = \sum_n \mu_n$ of finite measures. The measure $\nu = \sum_n 2^{-n} \mu_n / (1 + \mu_n(X))$ is finite, and $\nu(A) = 0$ implies $\mu_n(A) = 0$ for each $n$, so $\mu(A) = 0$. A covering that leaves a $\nu$-null set uncovered thus leaves a $\mu$-null set uncovered. So let $\mu$ be finite.

*Iteration.* Let $N$ be as in the definition, and $\theta = N/(N+1) < 1$. Build finite sets $t_0 \subseteq t_1 \subseteq \dots \subseteq s$ with radii $r(x) \in f(x)$, pairwise disjoint balls, and
$$\mu(u_k) \le \theta^k \mu(s), \quad \text{where } u_k = s \setminus \bigcup_{x \in t_k} \bar{B}(x, r(x)).$$
Start with $t_0 = \emptyset$. Given $t_k$, the union $F_k$ of its balls is closed, as a finite union of closed balls. Each $x \in u_k$ has $d(x, F_k) > 0$, so there is a radius $\rho(x) \in f(x)$ with $\rho(x) < d(x, F_k)$. Then $\bar{B}(x, \rho(x))$ does not meet $F_k$. The lemma applied to $u_k$ with the radii $\rho$ gives a finite set $t' \subseteq u_k$ with disjoint balls and $\mu(u_k \setminus \bigcup_{x \in t'} \bar{B}(x, \rho(x))) \le \theta \mu(u_k)$. Put $t_{k+1} = t_k \cup t'$ with $r = \rho$ on $t'$. The new balls avoid $F_k$, so all balls stay disjoint, and $\mu(u_{k+1}) \le \theta \mu(u_k) \le \theta^{k+1} \mu(s)$.

*Conclusion.* The set $t = \bigcup_k t_k$ is countable. The part of $s$ outside its balls lies in each $u_k$, so its measure is at most $\theta^k \mu(s)$ for each $k$. Since $\mu(s) < \infty$ and $\theta < 1$, this measure is $0$. $\square$

The theorem gives no control on the measure of the balls. This is the difference from the Vitali covering theorem of Section 6, where the doubling bound controls enlarged balls. Here the covering is disjoint from the start, so no enlargement is necessary.

::: mathlib
`Besicovitch.exists_disjoint_closedBall_covering_ae` · `Mathlib.MeasureTheory.Covering.Besicovitch`

The space carries the classes `SecondCountableTopology α`, `OpensMeasurableSpace α` and `HasBesicovitchCovering α`, and the measure the class `SFinite μ`. The admissible radii are `f : α → Set ℝ` with `∀ x ∈ s, ∀ δ > 0, (f x ∩ Set.Ioo 0 δ).Nonempty`, and the bound is `R : α → ℝ`. The conclusion gives `t` and `r : α → ℝ` with `t.Countable`, `t ⊆ s`, the radii in `f x ∩ Set.Ioo 0 (R x)`, a null uncovered set and `t.PairwiseDisjoint fun x ↦ Metric.closedBall x (r x)`.

<?decl Besicovitch.exists_disjoint_closedBall_covering_ae?>
:::

#### Density points

**Theorem (Density theorem of Lebesgue).** Let $X$ be a second countable metric space with the Besicovitch covering property and its Borel σ-algebra, and let $\mu$ be a locally finite measure on $X$. Let $s \subseteq X$ be any set. Then for $\mu$-almost every $x \in s$,
$$\lim_{r \to 0^+} \frac{\mu(s \cap \bar{B}(x, r))}{\mu(\bar{B}(x, r))} = 1.$$

*Proof.* *Reduction to a measurable set.* The space is second countable and $\mu$ is locally finite, so $X$ is a countable union of open sets of finite measure, and $\mu$ is σ-finite. Hence $s$ has a measurable hull: a measurable $\tilde{s} \supseteq s$ with $\mu(\tilde{s} \cap A) = \mu(s \cap A)$ for each measurable $A$. To construct it, cut $X$ into disjoint measurable sets $X_n$ of finite measure, choose measurable $\tilde{s}_n \supseteq s \cap X_n$ in $X_n$ with $\mu(\tilde{s}_n) = \mu(s \cap X_n)$, and take their union. Mathlib calls such a set `MeasureTheory.toMeasurable μ s`. The ratios for $s$ and $\tilde{s}$ are the same, and almost every point of $s$ is a point of $\tilde{s}$. So let $s$ be measurable.

*Good radii.* Let $G$ be the set of points $x$ with $0 < \mu(\bar{B}(x, r))$ for each $r > 0$. Its complement is the union of the open balls of measure $0$. By second countability it is a countable union of such balls, so it is a null set. Each $x$ has $\mu(\bar{B}(x, r)) < \infty$ for small $r$, since $\mu$ is locally finite. For such $x \in G$ and small $r$ the ratio is at most $1$. So it is enough to show that, for a fixed $\varepsilon \in (0, 1)$ and a fixed open set $V$ of finite measure, the set
$$A = \{x \in s \cap V \cap G : \mu(s \cap \bar{B}(x, r)) < (1 - \varepsilon) \mu(\bar{B}(x, r)) \text{ for arbitrarily small } r > 0\}$$
is a null set. Countably many $\varepsilon = 1/m$ and countably many sets $V$ then give the theorem.

*The covering.* Let $C = V \setminus s$. It is a Borel set of finite measure. Let $\eta > 0$. The restriction of $\mu$ to $V$ is a finite Borel measure on a metric space, so it is inner regular for closed sets (Chapter 3, Section 1): there is a closed $F \subseteq C$ with $\mu(C \setminus F) < \eta$. A point $x \in A$ lies in $s$, so $x \notin F$ and $d(x, F) > 0$. Let $f(x)$ be the set of radii $r > 0$ with $\bar{B}(x, r) \subseteq V$, $\bar{B}(x, r) \cap F = \emptyset$, $\mu(\bar{B}(x, r)) < \infty$ and $\mu(s \cap \bar{B}(x, r)) < (1 - \varepsilon) \mu(\bar{B}(x, r))$. It contains arbitrarily small radii. For such a ball $B$, $B \setminus s \subseteq C \setminus F$ and
$$\mu(B \cap (C \setminus F)) = \mu(B) - \mu(B \cap s) > \varepsilon \mu(B).$$
The measurable form gives countably many disjoint such balls $B_j$ that cover $A$ up to a null set. Then
$$\mu(A) \le \sum_j \mu(B_j) < \frac{1}{\varepsilon} \sum_j \mu(B_j \cap (C \setminus F)) \le \frac{\mu(C \setminus F)}{\varepsilon} < \frac{\eta}{\varepsilon},$$
where $\mu(A)$ is the outer measure. Since $\eta$ is arbitrary, $A$ is a null set. $\square$

The theorem needs no hypothesis on $s$. For a measurable $s$, the same proof applied to the complement shows that the ratio tends to $0$ at almost every point outside $s$.

::: mathlib
`Besicovitch.ae_tendsto_measure_inter_div` · `Mathlib.MeasureTheory.Covering.Besicovitch`

The statement is `∀ᵐ x ∂μ.restrict s, Tendsto (fun r ↦ μ (s ∩ Metric.closedBall x r) / μ (Metric.closedBall x r)) (𝓝[>] 0) (𝓝 1)`, for any `s` and a measure with `IsLocallyFiniteMeasure μ` on a space with `BorelSpace β`, `SecondCountableTopology β` and `HasBesicovitchCovering β`. The quotient is in $[0, \infty]$. Mathlib proves it from the Vitali family `Besicovitch.vitaliFamily` and the general theorem `VitaliFamily.ae_tendsto_measure_inter_div` in place of the direct argument above.

<?decl Besicovitch.ae_tendsto_measure_inter_div?>
:::

### Examples

**Example (Intervals on the line).** In $\mathbb{R}$, the balls are the intervals $[x - r, x + r]$. Let $s = [0, 1]$ and let $f(x) = \{2^{-k} : k \ge 2\}$ for each $x$. The measurable form gives countably many disjoint intervals $[x_j - 2^{-k_j}, x_j + 2^{-k_j}]$ with centers in $[0, 1]$ that cover $[0, 1]$ up to a null set. A finite family cannot do this. Its union $U$ is closed, so $[0, 1] \setminus U$ is open in $[0, 1]$ and null, hence empty. Then $[0, 1]$ is a union of at least two disjoint closed intervals, since each interval has length at most $\frac{1}{2}$. This is impossible, because $[0, 1]$ is connected.

**Example (A measure with no doubling bound).** Let $\mu$ on $\mathbb{R}$ have the density $e^{-1/|x|}$ for $x \ne 0$. Near $0$ the measure of $[-r, r]$ is at most $2 r e^{-1/r}$, while the measure of $[-2r, 2r]$ is at least $\frac{r}{2} e^{-2/(3r)}$, the minimum of the density on $[\frac{3r}{2}, 2r]$ times the length. The quotient is at least $\frac{1}{4} e^{1/(3r)}$, which is unbounded as $r \to 0$. So the Vitali covering theorem of Section 6 does not apply with balls about $0$. The measure is locally finite, and $\mathbb{R}$ has the Besicovitch property, so the density theorem holds for $\mu$.

**Example (Density at the endpoint of an interval).** Let $\mu$ be Lebesgue measure on $\mathbb{R}$ and $s = [0, 1]$. For $0 < x < 1$ and $r < \min(x, 1 - x)$ the ratio is $1$. At $x = 0$ and small $r$ it is $r/(2r) = \frac{1}{2}$. So $0$ is a point of $s$ where the ratio does not tend to $1$. The theorem allows this, since $\{0, 1\}$ is a null set.

**Example (A set with empty interior and density $1$).** Let $K \subseteq [0, 1]$ be a closed set with no interior point and $\lambda(K) > 0$, such as a Cantor set built by the removal of intervals of total length $\frac{1}{2}$. Every ball about a point of $K$ meets the complement of $K$, so the ratio is less than $1$ for each $r > 0$. But the density theorem says that the ratio tends to $1$ at almost every point of $K$. So at most points of $K$ the complement fills a vanishing part of small balls.

### The library around it

The topological form is `Besicovitch.exist_disjoint_covering_families`, for a family of balls given as a `Besicovitch.BallPackage`, with the hypothesis `IsEmpty (Besicovitch.SatelliteConfig α N τ)`. The class `HasBesicovitchCovering` records the existence of $N$ and $\tau > 1$, and `Besicovitch.instHasBesicovitchCovering` gives it on a finite dimensional real normed space. The lemma of one step is `Besicovitch.exist_finset_disjoint_balls_large_measure`. The lemma `Besicovitch.exists_closedBall_covering_tsum_measure_le` gives a covering of a set by balls whose total measure is close to the measure of the set.

The measurable form makes the closed balls of small radius a Vitali family, `Besicovitch.vitaliFamily`, for every s-finite measure. With it the results of differentiation of Section 2 hold for balls. The lemma `Besicovitch.ae_tendsto_rnDeriv` says that $\rho(\bar{B}(x, r))/\mu(\bar{B}(x, r))$ tends to the derivative of Radon and Nikodym of $\rho$ with respect to $\mu$ almost everywhere. The lemma `Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet` gives, for a measurable set, the limit $1$ at almost every point of $s$ and $0$ at almost every point outside $s$.

### Exercises

1. (A) Show that a single point with a radius $r > 0$ is a satellite configuration with $N = 0$ for each $\tau \ge 1$.
2. (A) Show that a subset of a space with the Besicovitch covering property has the property for the induced metric, with the same $N$ and $\tau$.
3. (B) Let $\mu$ be a finite measure on $\mathbb{R}$ and $s \subseteq \mathbb{R}$. Show that for each $\varepsilon > 0$ there are finitely many disjoint closed intervals with centers in $s$ and length at most $\varepsilon$ that cover $s$ up to a set of measure at most $\varepsilon$.
4. (B) Let $s \subseteq \mathbb{R}^n$ be measurable with $0 < \lambda(s)$. Use the density theorem to show that for each $\varepsilon > 0$ there is a ball $B$ with $\lambda(s \cap B) > (1 - \varepsilon) \lambda(B)$.
5. (B) Deduce from Exercise 4 the theorem of Steinhaus: the set $s - s$ contains an interval about $0$, for a measurable $s \subseteq \mathbb{R}$ of positive measure.
6. (C) Let $\mu$ be locally finite on $\mathbb{R}^n$ and let $\rho \ll \mu$ be locally finite. Use the measurable form to show that $\rho(\bar{B}(x, r))/\mu(\bar{B}(x, r))$ has a finite limit superior at $\mu$-almost every $x$.

### Notes and history

The covering theorem carries the name of Abram Besicovitch. The form with satellite configurations follows the treatment in Mathlib, which reduces the geometric input to the absence of large satellite configurations. In finite dimensional normed spaces this absence comes from a bound on the number of separated points in a ball. The property fails in an infinite dimensional Hilbert space: the vectors $e_1, \dots, e_N$ of an orthonormal family and the point $0$, all with radius $1$, form a satellite configuration for each $N$ and each $\tau \ge 1$.

### Reference

<?reference?>
