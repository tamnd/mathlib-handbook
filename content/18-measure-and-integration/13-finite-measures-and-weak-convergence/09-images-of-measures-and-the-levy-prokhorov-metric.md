---
title: Images of measures and the Lévy-Prokhorov metric
kind: theory
modules:
  - Mathlib.MeasureTheory.Measure.FiniteMeasure
  - Mathlib.MeasureTheory.Measure.ProbabilityMeasure
  - Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
explains:
  E3: [MeasureTheory.ProbabilityMeasure.continuous_map, MeasureTheory.levyProkhorovDist, MeasureTheory.LevyProkhorov.le_convergenceInDistribution]
  E2: [MeasureTheory.FiniteMeasure.map, MeasureTheory.ProbabilityMeasure.map, MeasureTheory.FiniteMeasure.continuous_map, MeasureTheory.FiniteMeasure.mapCLM, MeasureTheory.FiniteMeasure.tendsto_normalize_iff_tendsto, MeasureTheory.LevyProkhorov.instPseudoMetricSpaceFiniteMeasure, MeasureTheory.LevyProkhorov.instPseudoMetricSpaceProbabilityMeasure]
  E1: auto
lower:
  MeasureTheory.FiniteMeasure.map: "the API of MeasureTheory.FiniteMeasure: the image measure MeasureTheory.Measure.map as a finite measure"
  MeasureTheory.ProbabilityMeasure.map: "the form for probability measures of MeasureTheory.FiniteMeasure.map"
  MeasureTheory.FiniteMeasure.continuous_map: "the form for finite measures of the continuous mapping theorem MeasureTheory.ProbabilityMeasure.continuous_map"
  MeasureTheory.FiniteMeasure.mapCLM: "the API of MeasureTheory.FiniteMeasure.map: the image under a continuous map as a continuous linear map, from MeasureTheory.FiniteMeasure.continuous_map"
  MeasureTheory.FiniteMeasure.tendsto_normalize_iff_tendsto: "a reduction of the weak convergence of finite measures to probability measures, through MeasureTheory.FiniteMeasure.normalize"
  MeasureTheory.LevyProkhorov.instPseudoMetricSpaceFiniteMeasure: "the instance that packs the properties of MeasureTheory.levyProkhorovDist on finite measures"
  MeasureTheory.LevyProkhorov.instPseudoMetricSpaceProbabilityMeasure: "the form for probability measures of MeasureTheory.LevyProkhorov.instPseudoMetricSpaceFiniteMeasure"
families: []
requires: [V13, V18.C04, V18.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Images of measures and the Lévy-Prokhorov metric

### Overview

This section treats two tools of the theory of weak convergence. The first one is the image of a measure under a map. In probability, the law of $g(X)$ is the image of the law of $X$ under $g$, and the continuous mapping theorem says that weak convergence is preserved by continuous maps. The image also reduces the convergence of finite measures to the convergence of probability measures and of the masses.

The second tool is the Lévy-Prokhorov metric. The topology of weak convergence is defined by test functions, and it is not clear from the definition that it comes from a metric. The Lévy-Prokhorov distance $d_{LP}$ compares two measures with sets and their thickenings. This section proves that $d_{LP}$ is a pseudometric, and that convergence for $d_{LP}$ implies weak convergence. The proof uses the theorem of Portmanteau of Section 8. On a separable space, the converse also holds, and Section 2 describes it.

In this section, $\Omega$ and $\Omega'$ are topological spaces in which the open sets are measurable. For the metric, $\Omega$ is a pseudometric space, and $B_\varepsilon = \{x : d(x, B) < \varepsilon\}$ is the open $\varepsilon$ thickening of a set $B$.

### Definitions

**Definition (Image of a finite measure).** Let $\mu$ be a finite measure on $\Omega$ and $f : \Omega \to \Omega'$ a measurable map. The *image* of $\mu$ under $f$ is the finite measure $f_* \mu$ on $\Omega'$ with $f_* \mu(A) = \mu(f^{-1}(A))$ for measurable $A \subseteq \Omega'$. It has the same mass as $\mu$, so the image of a probability measure is a probability measure. The integrals satisfy $\int g \, d(f_* \mu) = \int g \circ f \, d\mu$, the change of variables of Chapter 4.

- `MeasureTheory.FiniteMeasure.map`: the image of a finite measure, with the value on measurable sets in `MeasureTheory.FiniteMeasure.map_apply`.
- `MeasureTheory.ProbabilityMeasure.map`: the image of a probability measure, with the value in `MeasureTheory.ProbabilityMeasure.map_apply` for an almost everywhere measurable map.

**Example (Marginals).** Let $\mu$ be a probability measure on $\mathbb{R}^2$ and $p(x, y) = x$. The image $p_* \mu$ is the first marginal of $\mu$: $p_* \mu(A) = \mu(A \times \mathbb{R})$. For the uniform measure on the unit square, the marginal is Lebesgue measure on $[0, 1]$.

**Example (Laws of random variables).** Let $X$ be a random variable on a probability space $(S, P)$. Its law is the image $X_* P$. For $g$ measurable, the law of $g(X)$ is $g_*(X_* P)$, since $(g \circ X)^{-1}(A) = X^{-1}(g^{-1}(A))$.

**Definition (Lévy-Prokhorov distance).** Let $\mu$ and $\nu$ be finite measures on a pseudometric space $\Omega$. The *Lévy-Prokhorov distance* $d_{LP}(\mu, \nu)$ is the infimum of the $\varepsilon > 0$ such that
$$\mu(B) \le \nu(B_\varepsilon) + \varepsilon \quad \text{and} \quad \nu(B) \le \mu(B_\varepsilon) + \varepsilon$$
for every measurable set $B$.

The definition mixes two kinds of error. The thickening $B_\varepsilon$ allows the mass to move by a distance less than $\varepsilon$, and the term $+\varepsilon$ allows an amount $\varepsilon$ of mass to change. Weak convergence permits both: $\delta_{1/n} \to \delta_0$ moves the mass, and $(1 - \frac{1}{n}) \delta_0 + \frac{1}{n} \delta_n \to \delta_0$ changes a small amount of mass. A distance that measures only one kind of error does not give weak convergence.

The first properties follow from the definition. If $\varepsilon$ satisfies the two inequalities, every $\varepsilon' > \varepsilon$ does too, since $B_\varepsilon \subseteq B_{\varepsilon'}$. With $\varepsilon \ge \max(\mu(\Omega), \nu(\Omega))$, the inequalities hold for every $B$, so $d_{LP}(\mu, \nu) \le \max(\mu(\Omega), \nu(\Omega))$ is finite. For probability measures, $d_{LP} \le 1$. The definition is symmetric in $\mu$ and $\nu$, and $d_{LP}(\mu, \mu) = 0$ since $B \subseteq B_\varepsilon$.

::: mathlib
`MeasureTheory.levyProkhorovDist` · `Mathlib.MeasureTheory.Measure.LevyProkhorovMetric`

The real number `(levyProkhorovEDist μ ν).toReal`, for measures on a pseudo extended metric space. The infimum is in `MeasureTheory.levyProkhorovEDist`, which has values in `ℝ≥0∞`, and the real form is useful for finite measures, where the infimum is finite.

<?decl MeasureTheory.levyProkhorovDist?>
:::

**Example (Two point masses).** On $\mathbb{R}$, let $\mu = \delta_x$ and $\nu = \delta_y$ with $r = |x - y|$. For $\varepsilon > r$, $x \in B$ implies $y \in B_\varepsilon$, so both inequalities hold. For $\varepsilon \le r$ and $\varepsilon < 1$, the set $B = \{x\}$ gives $\mu(B) = 1$ and $\nu(B_\varepsilon) + \varepsilon = \varepsilon < 1$. So $d_{LP}(\delta_x, \delta_y) = \min(r, 1)$, and $\delta_{x_n} \to \delta_x$ for $d_{LP}$ if and only if $x_n \to x$.

**Example (A small change of mass).** Let $\mu_n = (1 - \frac{1}{n}) \delta_0 + \frac{1}{n} \delta_n$ and $\mu = \delta_0$, with $n \ge 2$. For a set $B$ and $\varepsilon = \frac{1}{n}$, $\mu_n(B) \le \mu(B) + \frac{1}{n}$ and $\mu(B) \le \mu_n(B) + \frac{1}{n}$, since the two measures differ by at most $\frac{1}{n}$ on every set. So $d_{LP}(\mu_n, \mu) \le \frac{1}{n} \to 0$, though the mass $\frac{1}{n}$ is far from $0$.

### Theorems and proofs

**Theorem (Continuous mapping).** Let $f : \Omega \to \Omega'$ be continuous, and let the σ-algebra of $\Omega'$ be the Borel σ-algebra. If $\mu_i \to \mu$ in $P(\Omega)$ along a filter $L$, then $f_* \mu_i \to f_* \mu$ in $P(\Omega')$. So the map $\mu \mapsto f_* \mu$ is continuous from $P(\Omega)$ to $P(\Omega')$.

*Proof.* The map $f$ is continuous, so the preimage of an open set is open, hence measurable, and $f$ is measurable for the Borel σ-algebra of $\Omega'$. So the images are defined. Let $g \in C_b(\Omega', \mathbb{R}_{\ge 0})$. The composition $g \circ f$ is continuous, and it is bounded by the bound of $g$, so $g \circ f \in C_b(\Omega, \mathbb{R}_{\ge 0})$. The change of variables gives
$$\int g \, d(f_* \mu_i) = \int g \circ f \, d\mu_i \quad \text{and} \quad \int g \, d(f_* \mu) = \int g \circ f \, d\mu.$$
By the definition of the weak topology, the right side of the first equation tends to the right side of the second one along $L$. So $\int g \, d(f_* \mu_i) \to \int g \, d(f_* \mu)$ for every $g$, and this is the convergence $f_* \mu_i \to f_* \mu$ in $M_f(\Omega')$, hence in $P(\Omega')$. A map is continuous if and only if it preserves the limits of all filters, so $\mu \mapsto f_* \mu$ is continuous. $\square$

::: mathlib
`MeasureTheory.ProbabilityMeasure.continuous_map` · `Mathlib.MeasureTheory.Measure.ProbabilityMeasure`

The hypotheses are `Continuous f`, `OpensMeasurableSpace Ω` and `BorelSpace Ω'`, and the conclusion is `Continuous fun ν ↦ ν.map f`. The proof reduces to the same statement for finite measures through the embedding into finite measures.

<?decl MeasureTheory.ProbabilityMeasure.continuous_map?>
:::

In the language of probability: if $X_n \to X$ in distribution and $g$ is continuous, then $g(X_n) \to g(X)$ in distribution. The same proof works for finite measures, and the image is linear in the measure.

- `MeasureTheory.FiniteMeasure.continuous_map`: the continuous mapping theorem for finite measures.
- `MeasureTheory.FiniteMeasure.mapCLM`: for a continuous `f`, the map $\mu \mapsto f_* \mu$ as a continuous map that is linear over `ℝ≥0`, since $f_*(a \mu + b \nu) = a f_* \mu + b f_* \nu$ for $a, b \ge 0$.

**Proposition (Normalization).** Let $\Omega$ be nonempty, let $\mu \ne 0$ be a finite measure on $\Omega$, and let $\bar\mu = \mu / \mu(\Omega)$ be its normalization. Then $\mu_i \to \mu$ along $L$ if and only if $\mu_i(\Omega) \to \mu(\Omega)$ and $\bar\mu_i \to \bar\mu$ along $L$.

*Proof.* Suppose that $\mu_i \to \mu$. The constant $1$ is a test function, so $\mu_i(\Omega) \to \mu(\Omega) > 0$, and $\mu_i(\Omega) > 0$ eventually. Then $\int g \, d\bar\mu_i = \int g \, d\mu_i / \mu_i(\Omega) \to \int g \, d\mu / \mu(\Omega) = \int g \, d\bar\mu$ for each test function $g$. Conversely, $\mu_i = \mu_i(\Omega) \, \bar\mu_i$ for every $i$, also when $\mu_i = 0$. So $\int g \, d\mu_i = \mu_i(\Omega) \int g \, d\bar\mu_i \to \mu(\Omega) \int g \, d\bar\mu = \int g \, d\mu$. $\square$

- `MeasureTheory.FiniteMeasure.tendsto_normalize_iff_tendsto`: for `μ ≠ 0`, the convergence of the normalizations and of the masses is equivalent to the convergence of the finite measures.

**Proposition (Pseudometric).** On the finite measures on a pseudometric space $\Omega$, the distance $d_{LP}$ is a pseudometric: it is finite, $d_{LP}(\mu, \mu) = 0$, $d_{LP}(\mu, \nu) = d_{LP}(\nu, \mu)$ and
$$d_{LP}(\mu, \kappa) \le d_{LP}(\mu, \nu) + d_{LP}(\nu, \kappa).$$
The same holds on the probability measures.

*Proof.* The first three properties are in the definitions part. For the triangle inequality, let $a > d_{LP}(\mu, \nu)$ and $b > d_{LP}(\nu, \kappa)$, so that $a$ and $b$ satisfy the inequalities of the definition. Let $B$ be measurable. The set $B_a$ is open, hence measurable, and $(B_a)_b \subseteq B_{a + b}$ by the triangle inequality of $d$. So $\mu(B) \le \nu(B_a) + a \le \kappa((B_a)_b) + b + a \le \kappa(B_{a + b}) + a + b$, and the same with $\mu$ and $\kappa$ exchanged. So $d_{LP}(\mu, \kappa) \le a + b$, and $a$ and $b$ can be as close to the two distances as necessary. $\square$

- `MeasureTheory.LevyProkhorov.instPseudoMetricSpaceFiniteMeasure`: the pseudometric space structure on `LevyProkhorov (FiniteMeasure Ω)`, with the distance `MeasureTheory.levyProkhorovDist`.
- `MeasureTheory.LevyProkhorov.instPseudoMetricSpaceProbabilityMeasure`: the same structure on `LevyProkhorov (ProbabilityMeasure Ω)`.

**Theorem (Lévy-Prokhorov convergence implies weak convergence).** Let $\Omega$ be a pseudometric space, and let $\mu_n$ and $\mu$ be probability measures on $\Omega$ with $d_{LP}(\mu_n, \mu) \to 0$. Then $\mu_n \to \mu$ weakly. So the topology of $d_{LP}$ on $P(\Omega)$ is finer than the topology of weak convergence.

*Proof.* Let $F$ be a closed set and $\varepsilon > 0$. For $n$ large, $d_{LP}(\mu_n, \mu) < \varepsilon$, so some $\varepsilon' < \varepsilon$ satisfies the inequalities of the definition. Then
$$\mu_n(F) \le \mu(F_{\varepsilon'}) + \varepsilon' \le \mu(F_\varepsilon) + \varepsilon.$$
Hence $\limsup_n \mu_n(F) \le \mu(F_\varepsilon) + \varepsilon$ for every $\varepsilon > 0$. The sets $F_{1/k}$ decrease, and their intersection is the closure of $F$, which is $F$. The measure $\mu$ is finite, so $\mu(F_{1/k}) \to \mu(F)$, and $\limsup_n \mu_n(F) \le \mu(F)$. This is the condition (C) of the theorem of Portmanteau. By Section 8, (C) gives the condition (O) on open sets, and the proposition on open sets of Section 2 gives $\mu_n \to \mu$ weakly.

For the second claim, a pseudometric topology is first countable. So the identity map from $P(\Omega)$ with $d_{LP}$ to $P(\Omega)$ with the weak topology is continuous if it preserves the limits of sequences, and the first part shows that it does. A continuous identity map means that every weakly open set is open for $d_{LP}$. $\square$

::: mathlib
`MeasureTheory.LevyProkhorov.le_convergenceInDistribution` · `Mathlib.MeasureTheory.Measure.LevyProkhorovMetric`

The statement compares two topologies on `ProbabilityMeasure Ω`: the topology coinduced by `MeasureTheory.LevyProkhorov.toMeasure` from the metric is finer. The proof is `MeasureTheory.LevyProkhorov.continuous_toMeasure_probabilityMeasure`, which bounds the integrals of a bounded continuous function with a layer cake formula in place of the theorem of Portmanteau.

<?decl MeasureTheory.LevyProkhorov.le_convergenceInDistribution?>
:::

On a separable space, the converse holds: weak convergence implies convergence for $d_{LP}$, and the identity is a homeomorphism, `MeasureTheory.LevyProkhorov.probabilityMeasureHomeomorph`. Section 2 describes the proof of the converse.

### Examples

**Example (Squares of random variables).** Let $\mu_n$ be the normal law with mean $\frac{1}{n}$ and variance $1$, which tends weakly to the standard normal law $\gamma$. The map $g(x) = x^2$ is continuous, so the laws $g_* \mu_n$ tend to $g_* \gamma$, the law of the square of a standard normal variable. The theorem needs only the continuity of $g$, not its boundedness.

**Example (A discontinuous map).** Let $\mu_n = \delta_{1/n}$, $\mu = \delta_0$, and $h = \mathbf{1}_{(0, \infty)}$ on $\mathbb{R}$. Then $h_* \mu_n = \delta_1$ for every $n$, and $h_* \mu = \delta_0$. So $h_* \mu_n \not\to h_* \mu$, and the continuous mapping theorem fails for this map. The point $0$, where $h$ is not continuous, has the mass $1$ for the limit $\mu$.

**Example (Masses that grow).** Let $\mu_n = (1 + \frac{1}{n}) \delta_{1/n}$ and $\mu = \delta_0$. The masses $1 + \frac{1}{n}$ tend to $1$, and the normalizations $\delta_{1/n}$ tend to $\delta_0$. The proposition on the normalization gives $\mu_n \to \mu$ in $M_f(\mathbb{R})$. The Lévy-Prokhorov distance is small too: for $\varepsilon > \frac{1}{n}$, $\mu_n(B) \le (1 + \frac{1}{n}) \delta_0(B_\varepsilon) \le \delta_0(B_\varepsilon) + \varepsilon$, and $\delta_0(B) \le \mu_n(B_\varepsilon)$. So $d_{LP}(\mu_n, \mu) \le \frac{1}{n}$.

### The library around it

The files `Mathlib.MeasureTheory.Measure.FiniteMeasure` and `Mathlib.MeasureTheory.Measure.ProbabilityMeasure` define the images with `MeasureTheory.Measure.map`, and the normalization is `MeasureTheory.FiniteMeasure.normalize`. The direction from the convergence of the measures to the convergence of the normalizations is also `MeasureTheory.FiniteMeasure.tendsto_normalize_of_tendsto`.

The file `Mathlib.MeasureTheory.Measure.LevyProkhorovMetric` defines `MeasureTheory.levyProkhorovEDist` with values in `ℝ≥0∞` for all measures, and `MeasureTheory.levyProkhorovDist` as its real part. The properties of the proof of the proposition on the pseudometric are `MeasureTheory.levyProkhorovDist_self`, `MeasureTheory.levyProkhorovDist_comm` and `MeasureTheory.levyProkhorovDist_triangle`. The step with a larger $\varepsilon$ is `MeasureTheory.left_measure_le_of_levyProkhorovEDist_lt`. The metric lives on the type synonym `MeasureTheory.LevyProkhorov`, since the types of measures have the weak topology already. For the Borel σ-algebra, two probability measures at distance $0$ agree on closed sets, `MeasureTheory.measure_eq_measure_of_levyProkhorovEDist_eq_zero_of_isClosed`, so the pseudometric is a metric, `MeasureTheory.LevyProkhorov.levyProkhorovDist_metricSpace_probabilityMeasure`.

### Exercises

1. (A) Compute $d_{LP}(\delta_0, \frac{1}{2} \delta_0 + \frac{1}{2} \delta_3)$ on $\mathbb{R}$.
2. (A) Let $p : \mathbb{R}^2 \to \mathbb{R}$ be the first coordinate, and let $\mu_n \to \mu$ in $P(\mathbb{R}^2)$. Show that the first marginals converge.
3. (B) Prove the continuous mapping theorem for finite measures, and show that $\mu \mapsto f_* \mu$ is additive and commutes with the multiplication by numbers $a \ge 0$.
4. (B) Let $X_n \to X$ in distribution with values in $\mathbb{R}$, and let $b_n \to b$ be real numbers. Show that the laws of $X_n + b_n$ and $X_n + b$ have a Lévy-Prokhorov distance at most $|b_n - b|$, and deduce that $X_n + b_n \to X + b$ in distribution.
5. (B) Show that $d_{LP}(\mu, \nu) \le \sup_B |\mu(B) - \nu(B)|$ for finite measures $\mu$ and $\nu$, where $B$ runs over the measurable sets.
6. (B) Show that $d_{LP}(\mu_n, \mu) \to 0$ for $\mu_n = (1 - \frac{1}{n}) \delta_0 + \frac{1}{n} \delta_n$ and $\mu = \delta_0$, but that $\int x \, d\mu_n \not\to \int x \, d\mu$. Explain why this does not contradict the theorem.
7. (C) Show that the conclusion of the proposition on the normalization fails for $\mu = 0$: find $\mu_n \to 0$ with masses tending to $0$ and normalizations with no limit.

### Notes and history

The continuous mapping theorem and the Lévy-Prokhorov metric are in Billingsley, *Convergence of probability measures*, Chapter 1, and in Dudley, *Real analysis and probability*, Chapter 11. On the real line, a simpler metric of Lévy compares distribution functions with a shift and an error, and the metric of this section extends this idea to a metric space. On a complete separable metric space, $P(\Omega)$ with $d_{LP}$ is complete and separable, and the theorem of Prokhorov of Section 6 describes its compact sets. Mathlib proves the comparison of the topologies with a layer cake formula, and does not need the theorem of Portmanteau for it.

### Reference

<?reference?>
