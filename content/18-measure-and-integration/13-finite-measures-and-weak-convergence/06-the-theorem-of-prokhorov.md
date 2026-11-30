---
title: The theorem of Prokhorov
kind: theory
modules:
  - Mathlib.MeasureTheory.Measure.Prokhorov
explains:
  E3: [isCompact_closure_of_isTightMeasureSet, isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le, isCompact_setOfPred_finiteMeasure_mass_eq_compl_isCompact_le, isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le]
  E2: [instCompactSpaceProbabilityMeasure]
  E1: auto
lower:
  instCompactSpaceProbabilityMeasure: "a direct consequence of isCompact_setOfPred_finiteMeasure_le_of_compactSpace, the lemma on a compact space, as an instance"
families: []
requires: [V13, V18.C02, V18.C04, V18.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The theorem of Prokhorov

### Overview

A sequence of real numbers in a bounded interval has a convergent subsequence. The theorem of Prokhorov is the analogue for probability measures: a set of probability measures that does not let mass escape to infinity has a compact closure in the topology of weak convergence. The condition on the mass is tightness. For each $\varepsilon > 0$, one compact set carries all but $\varepsilon$ of the mass of every measure of the set.

Section 3 of this chapter states the theorem and describes the API. This section gives the proof, on any Hausdorff space with the Borel σ-algebra, with no metric and no countability. The proof has three steps. On a compact space, the theorem of Riesz, Markov and Kakutani of Chapter 5, Section 6 constructs a limit measure from the limits of the integrals. On a general space, the measures restricted to a compact set behave as measures on a compact space. A gluing lemma then puts the pieces on a sequence of compact sets together. Since the spaces need not be metrizable, the proofs use ultrafilters in place of subsequences.

### Definitions

Throughout, $E$ is a Hausdorff topological space with the Borel σ-algebra. The sets $M_f(E)$ and $P(E)$ of finite and probability measures have the topology of weak convergence of Section 5. The mass of $\mu$ is $\mu(E)$.

**Definition (Tight set of measures).** A set $S$ of finite measures on $E$ is *tight* if for every $\varepsilon > 0$ there is a compact $K \subseteq E$ with $\mu(E \setminus K) \le \varepsilon$ for every $\mu \in S$.

::: mathlib
`MeasureTheory.isTightMeasureSet_iff_exists_isCompact_measure_compl_le` · `Mathlib.MeasureTheory.Measure.Tight`

The definition `MeasureTheory.IsTightMeasureSet` is a statement on a set of terms of `Measure E`, in the language of filters. This lemma gives the form of the definition above, with `ε : ℝ≥0∞`.

<?decl MeasureTheory.isTightMeasureSet_iff_exists_isCompact_measure_compl_le?>
:::

**Example (Tight and not tight).** On $\mathbb{R}$, the set $\{\delta_a : |a| \le 1\}$ is tight, with $K = [-1, 1]$ for every $\varepsilon$. The set $\{\delta_n : n \in \mathbb{N}\}$ is not tight: a compact $K$ is bounded, so $\delta_n(\mathbb{R} \setminus K) = 1$ for large $n$. On a compact space $E$, every set is tight, with $K = E$.

**Example (Normal laws).** Let $S$ be the set of normal laws on $\mathbb{R}$ with mean $a \in [-1, 1]$ and variance $\sigma^2 \le 1$. The inequality of Chebyshev gives $\mu(\{x : |x - a| \ge s\}) \le \sigma^2 / s^2 \le 1/s^2$. With $K = [-1 - s, 1 + s]$, every $\mu \in S$ has $\mu(\mathbb{R} \setminus K) \le 1/s^2$. So $S$ is tight.

**Definition (Disjointed pieces and restrictions).** Let $K_0, K_1, \dots$ be measurable sets. The *disjointed pieces* are $D_0 = K_0$ and $D_n = K_n \setminus (K_0 \cup \dots \cup K_{n - 1})$. They are pairwise disjoint, and $D_0 \cup \dots \cup D_n = K_0 \cup \dots \cup K_n$. For a measure $\rho$ and a measurable set $A$, the *restriction* $\rho|_A$ is the measure $B \mapsto \rho(A \cap B)$.

::: mathlib
`disjointed` · `Mathlib.Order.Disjointed`

It is defined on any generalized Boolean algebra, here the sets. The finite unions $K_0 \cup \dots \cup K_n$ are `partialSups K n`. The restriction of a finite measure is `MeasureTheory.FiniteMeasure.restrict`.

<?decl disjointed?>
:::

**Example (An increasing sequence).** If $K_0 \subseteq K_1 \subseteq \cdots$, the pieces are $D_n = K_n \setminus K_{n - 1}$ for $n \ge 1$. For $K_n = [-n, n]$ on $\mathbb{R}$, $D_0 = \{0\}$ and $D_n = [-n, -n + 1) \cup (n - 1, n]$. For each finite measure $\rho$, $\rho = \sum_n \rho|_{D_n}$ on $\bigcup_n K_n = \mathbb{R}$.

**Example (A sum of restrictions).** For $\rho = \delta_0 + \delta_{5/2}$ and $K_n = [-n, n]$, the restriction $\rho|_{D_0}$ is $\delta_0$, the restriction $\rho|_{D_3}$ is $\delta_{5/2}$, and the other restrictions are $0$. The partial sums $\rho|_{D_0} + \dots + \rho|_{D_n} = \rho|_{K_n}$ have the masses $1, 1, 1, 2, 2, \dots$.

### Theorems and proofs

The proofs use the criterion of compactness of Volume 13: a set $T$ in a topological space is compact if and only if every ultrafilter that contains $T$ converges to a point of $T$. They also use two facts of Section 5. The mass $\mu \mapsto \mu(E)$ is continuous, since the constant $1$ is a test function. The sum of measures is continuous, since the integral of a test function against $\mu + \nu$ is the sum of the two integrals.

**Lemma (Compact space).** Let $E$ be a compact Hausdorff space and $C \ge 0$. The set of finite measures on $E$ of mass at most $C$ is compact.

*Proof.* Let $T = \{\mu : \mu(E) \le C\}$ and let $U$ be an ultrafilter that contains $T$. Let $g : E \to \mathbb{R}$ be continuous, and $\|g\|$ its maximum of $|g|$. For $\mu \in T$, $|\int g \, d\mu| \le C \|g\|$. So the image of $U$ under $\mu \mapsto \int g \, d\mu$ is an ultrafilter that contains the compact interval $[-C\|g\|, C\|g\|]$, and it converges to a number $\Lambda(g)$ in this interval. Limits along an ultrafilter respect sums, multiples and inequalities, so $\Lambda$ is linear and $\Lambda(g) \ge 0$ for $g \ge 0$. Since $E$ is compact, every continuous function has a compact support. The theorem of Riesz, Markov and Kakutani of Chapter 5, Section 6 gives a measure $\nu$ on the Borel sets with $\int g \, d\nu = \Lambda(g)$ for every continuous $g$. Then $\nu(E) = \int 1 \, d\nu = \Lambda(1)$, and $\Lambda(1) \le C$ since $\int 1 \, d\mu = \mu(E) \le C$ for $\mu \in T$. So $\nu \in T$. For every bounded continuous $g$, $\int g \, d\mu \to \int g \, d\nu$ along $U$. The criterion with real functions of Section 5 gives $U \to \nu$. So $T$ is compact. $\square$

::: mathlib
`isCompact_setOfPred_finiteMeasure_le_of_compactSpace` · `Mathlib.MeasureTheory.Measure.Prokhorov`

The proof follows the lines above, with `isCompact_iff_ultrafilter_le_nhds'` and `RealRMK.rieszMeasure`. The set of mass equal to $C$ is compact too, `isCompact_setOfPred_finiteMeasure_eq_of_compactSpace`, and the probability measures on a compact space form a compact space, `instCompactSpaceProbabilityMeasure`.

<?decl isCompact_setOfPred_finiteMeasure_le_of_compactSpace?>
:::

**Corollary.** Let $E$ be a compact Hausdorff space with the Borel σ-algebra. Then the space $P(E)$ of probability measures on $E$ is compact.

*Proof.* The mass is continuous on $M_f(E)$, so the set of finite measures of mass $1$ is closed. It is a closed subset of the compact set of mass at most $1$, so it is compact. The space $P(E)$ has the subspace topology, so it is homeomorphic to this set and compact. $\square$

**Lemma (Support in a compact set).** Let $K \subseteq E$ be compact and $C \ge 0$. The set of finite measures $\mu$ on $E$ with $\mu(E) \le C$ and $\mu(E \setminus K) = 0$ is compact.

*Proof.* Since $E$ is Hausdorff, $K$ is closed, so it is a Borel set. The subspace $K$ is compact and Hausdorff, and its Borel sets are the sets $K \cap A$ with $A$ a Borel set of $E$. Let $\iota : K \to E$ be the inclusion and $\iota_* \nu$ the image measure, $\iota_* \nu(A) = \nu(K \cap A)$. For a bounded continuous $g$ on $E$, $\int g \, d(\iota_* \nu) = \int g \circ \iota \, d\nu$ and $g \circ \iota$ is bounded and continuous, so $\nu \mapsto \iota_* \nu$ is continuous by the criterion of Section 5. The image measure has $\iota_* \nu(E \setminus K) = 0$ and the same mass as $\nu$. Conversely, if $\mu(E \setminus K) = 0$, let $\nu(K \cap A) = \mu(K \cap A)$; this is a well defined measure on $K$, and $\iota_* \nu(A) = \mu(K \cap A) = \mu(A)$. So the set of the lemma is the image under $\iota_*$ of the set of measures on $K$ of mass at most $C$. That set is compact by the lemma on a compact space, and a continuous image of a compact set is compact. $\square$

::: mathlib
`isCompact_setOfPred_finiteMeasure_le_of_isCompact` · `Mathlib.MeasureTheory.Measure.Prokhorov`

The image measure is `MeasureTheory.FiniteMeasure.map`, and its continuity in the measure is `MeasureTheory.FiniteMeasure.continuous_map`.

<?decl isCompact_setOfPred_finiteMeasure_le_of_isCompact?>
:::

**Lemma (Gluing).** Let $U$ be a filter on $M_f(E)$, let $K_0, K_1, \dots$ be measurable sets with disjointed pieces $D_n$, and let $u_n \to 0$. Suppose that for each $n$, $\rho(E \setminus K_n) \le u_n$ for $\rho$ eventually along $U$, and that $\rho|_{D_n} \to \nu_n$ along $U$. If $\mu = \sum_n \nu_n$ is a finite measure, then $\rho \to \mu$ along $U$.

*Proof.* Let $g$ be bounded and continuous with real values, $\|g\| = \sup |g|$, and $\varepsilon > 0$. Put $P_n = K_0 \cup \dots \cup K_n$. Since $\sum_i \nu_i(E) = \mu(E) < \infty$,
$$\Big| \int g \, d\mu - \int g \, d\Big(\sum_{i \le n} \nu_i\Big) \Big| \le \|g\| \sum_{i > n} \nu_i(E) \to 0.$$
Fix $n$ such that this quantity is less than $\varepsilon / 3$ and $\|g\| u_n < \varepsilon / 3$. The sum of measures is continuous, so $\rho|_{P_n} = \sum_{i \le n} \rho|_{D_i} \to \sum_{i \le n} \nu_i$ along $U$. So for $\rho$ eventually along $U$, $|\int g \, d\rho|_{P_n} - \int g \, d(\sum_{i \le n} \nu_i)| < \varepsilon / 3$ and $\rho(E \setminus K_n) \le u_n$. For such $\rho$,
$$\Big| \int g \, d\rho - \int g \, d\rho|_{P_n} \Big| = \Big| \int_{E \setminus P_n} g \, d\rho \Big| \le \|g\| \rho(E \setminus K_n) \le \|g\| u_n < \frac{\varepsilon}{3},$$
since $E \setminus P_n \subseteq E \setminus K_n$. The three bounds give $|\int g \, d\rho - \int g \, d\mu| < \varepsilon$ eventually along $U$. By the criterion of Section 5, $\rho \to \mu$. $\square$

::: mathlib
`MeasureTheory.FiniteMeasure.tendsto_of_tendsto_restrict_disjointed` · `Mathlib.MeasureTheory.Measure.Prokhorov`

The conclusion is `Tendsto id f (𝓝 μ)`, the convergence of the filter `f` itself. The hypothesis on `μ` is an equality with `Measure.sum` of the limits.

<?decl MeasureTheory.FiniteMeasure.tendsto_of_tendsto_restrict_disjointed?>
:::

**Theorem (Prokhorov, compact sets of measures).** Let $K_0 \subseteq K_1 \subseteq \cdots$ be compact sets in $E$, let $u_n \ge 0$ with $u_n \to 0$, and let $C \ge 0$. The set
$$T = \{\mu \in M_f(E) : \mu(E) \le C \text{ and } \mu(E \setminus K_n) \le u_n \text{ for all } n\}$$
is compact.

::: mathlib
`isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le` · `Mathlib.MeasureTheory.Measure.Prokhorov`

The hypothesis `h : NormalSpace E ∨ Monotone K` allows a sequence that does not increase on a normal space. In that case the proof replaces each limit $\nu_n$ by an inner regular measure with the same integrals, with the theorem of Riesz, Markov and Kakutani, and checks the bound on $\mu(E \setminus K_n)$ with `MeasureTheory.FiniteMeasure.apply_le_of_tendsto_of_isOpen`. The proof below is the case `Monotone K`.

<?decl isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le?>
:::

*Proof.* Let $U$ be an ultrafilter that contains $T$. The sequence increases, so $D_0 = K_0$ and $D_n = K_n \setminus K_{n - 1}$ for $n \ge 1$, and $D_0 \cup \dots \cup D_n = K_n$.

Step 1: the limits of the pieces. For $\rho \in T$, the restriction $\rho|_{D_n}$ has mass at most $C$ and gives the measure $0$ to $E \setminus K_n$. The set of such measures is compact, by the lemma on support in a compact set. The image of $U$ under $\rho \mapsto \rho|_{D_n}$ is an ultrafilter that contains this set, so it converges to a measure $\nu_n$ in the set. So $\nu_n(E \setminus K_n) = 0$.

Step 2: the limit is finite. For each $n$, $\rho|_{K_n} = \sum_{i \le n} \rho|_{D_i} \to \sum_{i \le n} \nu_i$ along $U$, by the continuity of the sum. The masses $\rho(K_n)$ are at most $C$ for $\rho \in T$, and the mass is continuous, so $\sum_{i \le n} \nu_i(E) \le C$. Hence $\mu = \sum_n \nu_n$ is a measure with $\mu(E) \le C$.

Step 3: convergence. Every $\rho \in T$ has $\rho(E \setminus K_n) \le u_n$, and $T \in U$. The gluing lemma gives $U \to \mu$.

Step 4: the tails of the limit. Fix $n$. For $i \le n$, $\nu_i(E \setminus K_n) \le \nu_i(E \setminus K_i) = 0$. For $m > n$, the measures $\sum_{n < i \le m} \rho|_{D_i} = \rho|_{K_m \setminus K_n}$ converge to $\sum_{n < i \le m} \nu_i$ along $U$, and for $\rho \in T$ their masses are $\rho(K_m \setminus K_n) \le \rho(E \setminus K_n) \le u_n$. By the continuity of the mass, $\sum_{n < i \le m} \nu_i(E) \le u_n$. So
$$\mu(E \setminus K_n) = \sum_{i > n} \nu_i(E \setminus K_n) \le \sup_{m > n} \sum_{n < i \le m} \nu_i(E) \le u_n.$$
With Step 2 this gives $\mu \in T$. Every ultrafilter that contains $T$ converges to a point of $T$, so $T$ is compact. $\square$

**Corollary (Fixed mass and probability measures).** With the hypotheses of the theorem, the set of $\mu$ with $\mu(E) = C$ and $\mu(E \setminus K_n) \le u_n$ for all $n$ is compact. The set of probability measures $\mu \in P(E)$ with $\mu(E \setminus K_n) \le u_n$ for all $n$ is compact.

*Proof.* The set $\{\mu : \mu(E) = C\}$ is closed, since the mass is continuous. The first set is the intersection of the compact set $T$ of the theorem with this closed set, so it is compact. For $C = 1$, this set is the image of the second set under the inclusion $P(E) \to M_f(E)$. The inclusion is an embedding, since $P(E)$ has the subspace topology. A set is compact if and only if its image under an embedding is compact. $\square$

::: mathlib
`isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le` · `Mathlib.MeasureTheory.Measure.Prokhorov`

The form for finite measures of mass $C$ is `isCompact_setOfPred_finiteMeasure_mass_eq_compl_isCompact_le`. Both have the hypothesis `NormalSpace E ∨ Monotone K` of the theorem. The embedding is `MeasureTheory.ProbabilityMeasure.toFiniteMeasure_isEmbedding`.

<?decl isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le?>
<?decl isCompact_setOfPred_finiteMeasure_mass_eq_compl_isCompact_le?>
:::

**Theorem (Prokhorov).** Let $S \subseteq P(E)$ be a tight set of probability measures on a Hausdorff space $E$. Then the closure of $S$ in $P(E)$ is compact.

::: mathlib
`isCompact_closure_of_isTightMeasureSet` · `Mathlib.MeasureTheory.Measure.Prokhorov`

The hypothesis is the tightness of the set of the underlying terms of `Measure E`. The last step is `IsCompact.closure_of_subset`, which holds in an `R1Space`; the instance for probability measures is `MeasureTheory.ProbabilityMeasure.R1Space`.

<?decl isCompact_closure_of_isTightMeasureSet?>
:::

*Proof.* Choose numbers $u_n > 0$ with $u_n \to 0$. By tightness, there are compact sets $K_n$ with $\mu(E \setminus K_n) \le u_n$ for all $\mu \in S$. Put $K'_n = K_0 \cup \dots \cup K_n$, a compact set, and the sequence $(K'_n)$ increases. For $\mu \in S$, $\mu(E \setminus K'_n) \le \mu(E \setminus K_n) \le u_n$. So $S$ is a subset of the set $T$ of probability measures with $\mu(E \setminus K'_n) \le u_n$ for all $n$, and $T$ is compact by the corollary.

It remains to see that the closure of a subset of a compact set is compact in $P(E)$. The topology of $P(E)$ is induced by the map $\mu \mapsto (\int f \, d\mu)_f$ into a product of copies of $[0, \infty)$, a Hausdorff space. In such a space, two points either have the same neighborhoods or have disjoint neighborhoods; this is the property R1 of Volume 13. In an R1 space, the closure of a compact set is compact. So $\overline{T}$ is compact, and $\overline{S}$ is a closed subset of $\overline{T}$, so it is compact. $\square$

The space $P(E)$ is Hausdorff on a metric space, by the uniqueness results of Section 2, and then $T$ is closed. On a general Hausdorff space, the proof does not need this.

### Examples

**Example (Lost mass).** On $\mathbb{R}$, the set $S = \{\delta_n : n \in \mathbb{N}\}$ is not tight, and its closure is not compact. Suppose that the closure is compact. Then the sequence $(\delta_n)$ has a cluster point $\mu$ in $P(\mathbb{R})$. For a continuous $f \ge 0$ with compact support, $\int f \, d\mu$ is a cluster point of the sequence $f(n)$, which is eventually $0$, so $\int f \, d\mu = 0$. The argument of the example of Section 5 on mass that escapes then gives $\mu(\mathbb{R}) = 0$, which is false for a probability measure. So tightness cannot be removed from the theorem.

**Example (A tight set that is not closed).** The set $S = \{\delta_{1/n} : n \ge 1\}$ on $\mathbb{R}$ is tight, with $K = [0, 1]$. Its closure contains $\delta_0$, by the example on point masses of Section 5. The space $P(\mathbb{R})$ is Hausdorff, so the sequence has the unique limit $\delta_0 \notin S$, and $S$ is not closed. The closure $S \cup \{\delta_0\}$ is compact, as the theorem says, but $S$ is not compact.

**Example (Normal laws).** For the tight set $S$ of normal laws with mean in $[-1, 1]$ and variance at most $1$, the theorem says that every sequence in $S$ has a cluster point in $P(\mathbb{R})$. For the laws with mean $0$ and variance $\frac{1}{n}$, the limit is $\delta_0$, a measure with variance $0$ that is not a normal law in the strict sense. So the closure of $S$ is larger than $S$.

**Example (The unit interval).** The space $[0, 1]$ is compact, so $P([0, 1])$ is compact, by the lemma on a compact space. The sequence that alternates between $\delta_0$ and $\delta_1$ has the two cluster points $\delta_0$ and $\delta_1$, and no limit.

### The library around it

Section 3 of this chapter describes the converse, `MeasureTheory.isTightMeasureSet_of_isCompact_closure`: on a complete separable metric space, a set of probability measures with a compact closure is tight. With the metric of Lévy and Prokhorov of Section 2, $P(E)$ is then a metric space, and compactness becomes sequential compactness: every tight sequence has a weakly convergent subsequence. Section 7 of this chapter uses the theorem in the proof of the convergence theorem of Lévy, through `MeasureTheory.ProbabilityMeasure.tendsto_of_tight_of_separatesPoints`.

The ultrafilter criterion of compactness is `isCompact_iff_ultrafilter_le_nhds`. The tail bound for limits on normal spaces, `MeasureTheory.FiniteMeasure.apply_le_of_tendsto_of_isOpen`, uses `IsOpen.measure_eq_biSup_integral_continuous` of Chapter 5, Section 6: the measure of an open set is the supremum of the integrals of continuous functions below its indicator. A single finite measure on a complete separable metric space is tight, `MeasureTheory.isTightMeasureSet_singleton`.

Common errors of a learner:

- Expecting a convergent subsequence on a space that is not metrizable. The theorem gives compactness, and the proofs use ultrafilters; sequential compactness needs more.
- Forgetting the closure. A tight set need not be closed, as the example of $\delta_{1/n}$ shows.
- Applying the theorem to finite measures without a bound on the mass. The masses $n \delta_0$ form a tight set with no convergent subsequence.

### Exercises

1. (A) Show that a finite union of tight sets is tight, and that a subset of a tight set is tight.
2. (A) Show that the set of uniform probability measures on the intervals $[a, a + 1]$ with $a \in [0, 5]$ is tight, and describe its closure in $P(\mathbb{R})$.
3. (B) Let $S$ be a set of probability measures on $\mathbb{R}$ with $\int x^2 \, d\mu \le 1$ for all $\mu \in S$. Show that $S$ is tight.
4. (B) Let $K_n$ be compact sets that need not increase, and let $T$ be the set of the theorem for these $K_n$. Show that $T$ is a subset of the set of the theorem for $K'_n = K_0 \cup \dots \cup K_n$ and the same $u_n$, and conclude that the closure of $T$ is compact.
5. (B) Let $E$ be compact. Show that the set of probability measures $\mu$ with $\mu(F) \ge \frac{1}{2}$, for a fixed closed set $F$, is closed in $P(E)$, with the Portmanteau theorem of Section 2. Conclude that it is compact.
6. (B) In the proof of the theorem, show that $\rho(E) \to \mu(E)$ along $U$, and deduce that if $T$ contains only probability measures, then $\mu$ is a probability measure.
7. (C) Let $E = \mathbb{N}$ with the discrete topology. Show that a set $S$ of probability measures is tight if and only if $\sup_{\mu \in S} \mu(\{n, n + 1, \dots\}) \to 0$, and show directly that every sequence in a tight set has a convergent subsequence, with a diagonal argument.

### Notes and history

The theorem carries the name of Prokhorov. Its classical form is on complete separable metric spaces, together with its converse. The form for Hausdorff spaces with compact sets that cover the mass is in the textbooks of measure theory on topological spaces. The proof with the theorem of Riesz, Markov and Kakutani on compact sets, and an ultrafilter in place of a subsequence, avoids every hypothesis of countability.

### Reference

<?reference?>
