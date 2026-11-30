---
title: Bounded convergence and the criterion of weak convergence
kind: theory
modules:
  - Mathlib.MeasureTheory.Measure.FiniteMeasure
  - Mathlib.MeasureTheory.Measure.ProbabilityMeasure
  - Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
explains:
  E3: [MeasureTheory.tendsto_lintegral_nn_filter_of_le_const, MeasureTheory.FiniteMeasure.tendsto_lintegral_nn_of_le_const, MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  E2: [MeasureTheory.ProbabilityMeasure.toFiniteMeasure, MeasureTheory.FiniteMeasure.tendsto_iff_forall_lintegral_tendsto, MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto]
  E1: auto
lower:
  MeasureTheory.ProbabilityMeasure.toFiniteMeasure: "the API of MeasureTheory.ProbabilityMeasure: the inclusion into finite measures, an embedding by MeasureTheory.ProbabilityMeasure.toFiniteMeasure_isEmbedding"
  MeasureTheory.FiniteMeasure.tendsto_iff_forall_lintegral_tendsto: "a restatement of the definition of the weak topology with lower integrals, the step before MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto"
  MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto: "the form for probability measures of MeasureTheory.FiniteMeasure.tendsto_iff_forall_lintegral_tendsto"
families: []
requires: [V13, V18.C02, V18.C04, V18.C05, V18.C11]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Bounded convergence and the criterion of weak convergence

### Overview

Section 1 of this chapter gives the finite measures on a topological space $\Omega$ the topology of weak convergence. Mathlib does not define this topology by the integrals of real bounded continuous functions, as most textbooks do. It uses only the nonnegative bounded continuous functions, and their integrals with values in $[0, \infty)$. This choice puts the topology inside a weak dual space, where the general theory of weak topologies applies. The price is a theorem: the usual definition with real functions gives the same convergence. This section proves that theorem for finite measures and for probability measures.

The section also proves the bounded convergence theorem for a finite measure: if nonnegative bounded continuous functions $f_i$ are bounded by one constant and converge almost everywhere, then their integrals converge. The theorem is a case of dominated convergence, since a constant is integrable for a finite measure. The filter form, with a family indexed along a countably generated filter, needs one more step, which reduces the filter to sequences. The Portmanteau theorem of Section 2 uses the theorem to approximate the measure of a closed set by integrals of continuous functions.

### Definitions

Throughout, $\Omega$ is a topological space with a σ-algebra that contains the open sets, and $C_b(\Omega, \mathbb{R}_{\ge 0})$ is the set of bounded continuous functions $f : \Omega \to [0, \infty)$. Each such $f$ is measurable. For a finite measure $\mu$, the integral $\int f \, d\mu$ is at most $\mu(\Omega) \sup f$, so it is finite.

**Definition (Weak topology on finite measures).** For a finite measure $\mu$ on $\Omega$ and $f \in C_b(\Omega, \mathbb{R}_{\ge 0})$, put $\langle \mu, f \rangle = \int f \, d\mu \in [0, \infty)$. The *topology of weak convergence* on the set $M_f(\Omega)$ of finite measures is the coarsest topology for which each map $\mu \mapsto \langle \mu, f \rangle$ is continuous. So a family $(\mu_i)$ converges to $\mu$ along a filter $L$ if and only if $\langle \mu_i, f \rangle \to \langle \mu, f \rangle$ along $L$ for every $f \in C_b(\Omega, \mathbb{R}_{\ge 0})$.

::: mathlib
`MeasureTheory.FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto` · `Mathlib.MeasureTheory.Measure.FiniteMeasure`

The pairing $\langle \mu, f \rangle$ is `MeasureTheory.FiniteMeasure.testAgainstNN`, with values in `ℝ≥0`. The topology is induced by `MeasureTheory.FiniteMeasure.toWeakDualBCNN` into a weak dual space, and the lemma states the convergence of the definition, along an arbitrary filter.

<?decl MeasureTheory.FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto?>
:::

**Definition (Weak topology on probability measures).** The set $P(\Omega)$ of probability measures is a subset of $M_f(\Omega)$. Its topology of weak convergence is the subspace topology. So $\mu_i \to \mu$ in $P(\Omega)$ if and only if $\mu_i \to \mu$ in $M_f(\Omega)$.

::: mathlib
`MeasureTheory.ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds` · `Mathlib.MeasureTheory.Measure.ProbabilityMeasure`

The map `MeasureTheory.ProbabilityMeasure.toFiniteMeasure` is an embedding, `MeasureTheory.ProbabilityMeasure.toFiniteMeasure_isEmbedding`, and the lemma says that convergence can be checked after this map.

<?decl MeasureTheory.ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds?>
:::

**Definition (Inclusion of probability measures).** The inclusion $P(\Omega) \to M_f(\Omega)$ sends a probability measure to the same measure, as a finite measure of mass $1$. With it, every result on finite measures applies to probability measures, and the lemma above says that it is an embedding of topological spaces.

**Example (Point masses).** Let $a_n \to a$ in $\Omega$. For each $f \in C_b(\Omega, \mathbb{R}_{\ge 0})$, $\langle \delta_{a_n}, f \rangle = f(a_n) \to f(a) = \langle \delta_a, f \rangle$ by continuity. So $\delta_{a_n} \to \delta_a$. On $\mathbb{R}$ this gives $\delta_{1/n} \to \delta_0$, although $\delta_{1/n}(\{0\}) = 0$ for all $n$ and $\delta_0(\{0\}) = 1$. Weak convergence does not give the convergence of the measures of all sets.

**Example (Small masses).** Let $\mu_n = \frac{1}{n} \nu$ for a finite measure $\nu$. Then $\langle \mu_n, f \rangle = \frac{1}{n} \langle \nu, f \rangle \to 0$, so $\mu_n \to 0$, the zero measure. In $P(\Omega)$ no such limit can occur: the constant function $1$ is a test function, so the mass $\mu(\Omega) = \langle \mu, 1 \rangle$ is continuous, and a limit of probability measures in $M_f(\Omega)$ has the mass $1$.

**Example (Mass that escapes).** On $\mathbb{R}$, the sequence $\delta_n$ has no limit in $M_f(\mathbb{R})$. Suppose that $\delta_n \to \mu$. The test function $1$ gives $\mu(\mathbb{R}) = 1$. For a continuous $f \ge 0$ with compact support, $f(n) = 0$ for large $n$, so $\int f \, d\mu = 0$. Let $f_k$ be the continuous function that is $1$ on $[-k, k]$, $0$ outside $[-k - 1, k + 1]$ and linear between. Then $\mu([-k, k]) \le \int f_k \, d\mu = 0$ for all $k$, and continuity from below gives $\mu(\mathbb{R}) = 0$, a contradiction.

### Theorems and proofs

**Theorem (Bounded convergence along a filter).** Let $\mu$ be a finite measure on $\Omega$ and $L$ a countably generated filter on an index set $I$. Let $f_i \in C_b(\Omega, \mathbb{R}_{\ge 0})$ for $i \in I$, let $f : \Omega \to [0, \infty)$, and let $c \ge 0$. Suppose that, for $i$ eventually along $L$, $f_i \le c$ almost everywhere, and that $f_i(\omega) \to f(\omega)$ along $L$ for almost every $\omega$. Then
$$\int f_i \, d\mu \to \int f \, d\mu \quad \text{along } L.$$

::: mathlib
`MeasureTheory.tendsto_lintegral_nn_filter_of_le_const` · `Mathlib.MeasureTheory.Measure.HasOuterApproxClosed`

The integrals are lower integrals with values in `ℝ≥0∞`, and the limit `f` is any function with values in `ℝ≥0`. The instance `L.IsCountablyGenerated` is the hypothesis on the filter. The proof applies `MeasureTheory.tendsto_lintegral_filter_of_dominated_convergence` with the constant bound.

<?decl MeasureTheory.tendsto_lintegral_nn_filter_of_le_const?>
:::

*Proof.* First let $L$ be the filter $\mathrm{atTop}$ on $\mathbb{N}$, so the family is a sequence $(f_n)$. There is $N$ such that, for each $n \ge N$, the set $Z_n = \{f_n > c\}$ is null. The set $Z_\infty$ of the points where $f_n(\omega)$ does not tend to $f(\omega)$ is null. Let $Z = Z_\infty \cup \bigcup_{n \ge N} Z_n$, a countable union of null sets, so a null set. For $n \ge N$ and $\omega \notin Z$, $f_n(\omega) \le c$ and $f_n(\omega) \to f(\omega)$. Each $f_n$ is continuous, so it is measurable, since the σ-algebra contains the open sets. The constant $c$ has the integral $c \, \mu(\Omega) < \infty$. The dominated convergence theorem for nonnegative functions of Chapter 4, applied to the sequence $(f_{N + n})_n$ with the bound $c$, gives $\int f_n \, d\mu \to \int f \, d\mu$.

Now let $L$ be any countably generated filter, with a decreasing basis $B_1 \supseteq B_2 \supseteq \cdots$. Suppose that the conclusion fails. Then there is a neighborhood $V$ of $\int f \, d\mu$ in $[0, \infty]$ such that the set $\{i : \int f_i \, d\mu \notin V\}$ meets every set of $L$. Let $G \in L$ be a set on which $f_i \le c$ almost everywhere, and let $H$ be the set of $\omega$ with $f_i(\omega) \to f(\omega)$ along $L$, which has a null complement. For each $k$, the set $B_k \cap G$ is in $L$, so it contains an index $i_k$ with $\int f_{i_k} \, d\mu \notin V$. The sequence $(i_k)$ tends to $L$, because each set of $L$ contains some $B_m$, and $i_k \in B_m$ for $k \ge m$. So for $\omega \in H$, $f_{i_k}(\omega) \to f(\omega)$, and $f_{i_k} \le c$ almost everywhere for every $k$. The case of sequences gives $\int f_{i_k} \, d\mu \to \int f \, d\mu$, so $\int f_{i_k} \, d\mu \in V$ for large $k$. This contradicts the choice of $i_k$. $\square$

**Corollary (Bounded convergence for sequences).** Let $\mu$ be a finite measure and $f_n \in C_b(\Omega, \mathbb{R}_{\ge 0})$ with $f_n(\omega) \le c$ for all $n$ and $\omega$. If $f_n(\omega) \to f(\omega)$ for every $\omega$, then $\int f_n \, d\mu \to \int f \, d\mu$.

*Proof.* The filter $\mathrm{atTop}$ on $\mathbb{N}$ has the countable basis of the sets $\{n, n + 1, \dots\}$. A bound and a limit at every point hold almost everywhere. The theorem applies. $\square$

::: mathlib
`MeasureTheory.FiniteMeasure.tendsto_lintegral_nn_of_le_const` · `Mathlib.MeasureTheory.Measure.FiniteMeasure`

The measure is a term of `MeasureTheory.FiniteMeasure Ω`, and the hypotheses `∀ n ω, fs n ω ≤ c` and the limit at each `ω` hold everywhere. The form with the pairing in `ℝ≥0` is `MeasureTheory.FiniteMeasure.tendsto_testAgainstNN_of_le_const`.

<?decl MeasureTheory.FiniteMeasure.tendsto_lintegral_nn_of_le_const?>
:::

**Lemma (Criterion with nonnegative functions).** A family of finite measures $\mu_i$ converges to $\mu$ along a filter $L$ if and only if $\int f \, d\mu_i \to \int f \, d\mu$ in $[0, \infty]$ for every $f \in C_b(\Omega, \mathbb{R}_{\ge 0})$. The same holds for probability measures.

*Proof.* By the definition, $\mu_i \to \mu$ if and only if $\langle \mu_i, f \rangle \to \langle \mu, f \rangle$ in $[0, \infty)$ for each $f$. The integral in $[0, \infty]$ is the image of $\langle \mu, f \rangle$ under the inclusion $[0, \infty) \to [0, \infty]$. This inclusion is a homeomorphism onto its image, which contains all the values. So the two convergences are the same. For probability measures, the subspace topology of $P(\Omega)$ reduces the claim to finite measures. $\square$

**Theorem (Criterion with real functions).** Let $\mu_i$ and $\mu$ be finite measures on $\Omega$ and $L$ a filter. Then $\mu_i \to \mu$ along $L$ if and only if
$$\int g \, d\mu_i \to \int g \, d\mu \quad \text{along } L$$
for every bounded continuous $g : \Omega \to \mathbb{R}$. The same holds for probability measures in $P(\Omega)$.

::: mathlib
`MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto` · `Mathlib.MeasureTheory.Measure.ProbabilityMeasure`

The statement for probability measures, along any filter `F` on any index type, with the Bochner integrals of `f : Ω →ᵇ ℝ`. The proof rewrites with `MeasureTheory.ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds` and the version `MeasureTheory.FiniteMeasure.tendsto_iff_forall_integral_tendsto` for finite measures, which Section 1 describes.

<?decl MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto?>
:::

*Proof.* Suppose that $\mu_i \to \mu$, and let $g$ be bounded and continuous with real values. Put $g^+ = \max(g, 0)$ and $g^- = \max(-g, 0)$. They are in $C_b(\Omega, \mathbb{R}_{\ge 0})$, and $g = g^+ - g^-$. For a nonnegative bounded continuous function $h$, the Bochner integral $\int h \, d\nu$ is the real number of the lower integral, which is finite. So the lemma gives $\int g^\pm \, d\mu_i \to \int g^\pm \, d\mu$ in $\mathbb{R}$, since the map from $[0, \infty)$ to $\mathbb{R}$ is continuous. The integral is linear on integrable functions, and bounded continuous functions are integrable for finite measures. Hence
$$\int g \, d\mu_i = \int g^+ \, d\mu_i - \int g^- \, d\mu_i \to \int g^+ \, d\mu - \int g^- \, d\mu = \int g \, d\mu.$$

Conversely, suppose that the integrals of all real $g$ converge. Let $f \in C_b(\Omega, \mathbb{R}_{\ge 0})$, and let $g$ be $f$ as a function with real values. Then $\int g \, d\nu = \langle \nu, f \rangle$ for every finite $\nu$, so $\langle \mu_i, f \rangle \to \langle \mu, f \rangle$ in $\mathbb{R}$, hence in $[0, \infty)$, which has the subspace topology. By the definition, $\mu_i \to \mu$.

For probability measures, $\mu_i \to \mu$ in $P(\Omega)$ if and only if $\mu_i \to \mu$ in $M_f(\Omega)$, by the definition of the subspace topology. The criterion for finite measures applies. $\square$

The proof shows why Mathlib can use the nonnegative functions only: every real bounded continuous function is the difference of two nonnegative ones. With complex values, the same argument applies to the real and the imaginary parts.

### Examples

**Example (Powers on the interval).** Let $\mu$ be Lebesgue measure on $[0, 1]$ and $f_n(x) = x^n$. Then $0 \le f_n \le 1$, and $f_n(x) \to f(x)$, where $f(x) = 0$ for $x < 1$ and $f(1) = 1$. The limit is not continuous, which the theorem allows. The corollary gives $\int_0^1 x^n \, dx \to \int f \, d\mu = \mu(\{1\}) = 0$, in agreement with the value $\frac{1}{n + 1}$.

**Example (The bound is necessary).** On $[0, 1]$ with Lebesgue measure, let $f_n$ be the continuous function with $f_n(0) = 0$, $f_n(\frac{1}{2n}) = 2n$, $f_n = 0$ on $[\frac{1}{n}, 1]$, and linear between. The graph is a triangle with base $\frac{1}{n}$ and height $2n$, so $\int f_n \, d\mu = 1$. For each $x > 0$, $f_n(x) = 0$ once $\frac{1}{n} \le x$, and $f_n(0) = 0$. So $f_n \to 0$ at every point, but the integrals do not tend to $0$. No constant bounds all the $f_n$.

**Example (A filter that is not countably generated).** Let $I$ be the set of finite subsets of $[0, 1]$, ordered by inclusion, and $L$ the filter $\mathrm{atTop}$ on $I$. For $F \in I$ with $m$ points, let $f_F$ be a continuous function with values in $[0, 1]$ that is $0$ on $F$ and $1$ outside the union of the intervals of length $\frac{1}{2m}$ centered at the points of $F$. Then $\int_0^1 f_F \, dx \ge \frac{1}{2}$. For each $x$, the sets $F$ that contain $x$ form a set of $L$, so $f_F(x) = 0$ eventually, and $f_F \to 0$ at every point with the bound $1$. The integrals do not tend to $0$. So the theorem fails for this filter, and by the theorem the filter $L$ is not countably generated.

**Example (Weak convergence of discrete laws).** Let $\mu_n$ be the uniform probability measure on the points $\frac{1}{n}, \frac{2}{n}, \dots, \frac{n}{n}$ of $[0, 1]$. For a bounded continuous real $g$, $\int g \, d\mu_n = \frac{1}{n} \sum_{k = 1}^{n} g(\frac{k}{n})$ is a Riemann sum, and it tends to $\int_0^1 g(x) \, dx$, by the theorem on Riemann sums of Chapter 11, Section 3. By the criterion with real functions, $\mu_n$ converges to Lebesgue measure on $[0, 1]$ in $P([0, 1])$.

### The library around it

The variants of the criterion are in Section 1 of this chapter: `MeasureTheory.FiniteMeasure.tendsto_iff_forall_lintegral_tendsto` is the lemma with nonnegative functions, `MeasureTheory.FiniteMeasure.tendsto_of_forall_integral_tendsto` is the converse half of the theorem, and `MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto` takes functions with values in $\mathbb{R}$ or $\mathbb{C}$. The proof of the forward half uses `BoundedContinuousFunction.integral_eq_integral_nnrealPart_sub` for the split $g = g^+ - g^-$, where `BoundedContinuousFunction.nnrealPart` is $g^+$, and `BoundedContinuousFunction.toReal_lintegral_coe_eq_integral` to compare the two integrals.

- `MeasureTheory.FiniteMeasure.tendsto_iff_forall_lintegral_tendsto`: the lemma with nonnegative functions for finite measures, with the integrals in $[0, \infty]$.
- `MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto`: the same lemma for probability measures.
- `MeasureTheory.ProbabilityMeasure.toFiniteMeasure`: the inclusion of probability measures into finite measures, with the same values on sets.

The file `Mathlib.MeasureTheory.Measure.HasOuterApproxClosed` applies the bounded convergence theorem to functions that tend to the indicator of a measurable set $E$: then the integrals tend to $\mu(E)$, `MeasureTheory.measure_of_cont_bdd_of_tendsto_filter_indicator`. For a closed set, Section 2 constructs such functions, and this is the step that shows that a finite measure is determined by its integrals of bounded continuous functions. The form with the pairing is `MeasureTheory.FiniteMeasure.tendsto_testAgainstNN_filter_of_le_const`. A family with masses that tend to $0$ tends to the zero measure, `MeasureTheory.FiniteMeasure.tendsto_zero_of_tendsto_zero_mass`.

Common errors of a learner:

- Expecting weak convergence from the convergence of $\mu_n(A)$ for all open sets. The Portmanteau theorem of Section 2 gives only an inequality for open sets.
- Using the filter form of bounded convergence without the instance of a countably generated filter. The example above shows that the hypothesis is necessary.
- Reading `testAgainstNN` as a real integral. Its values are in `ℝ≥0`, and its argument is a function with values in `ℝ≥0`.

### Exercises

1. (A) Show that $\delta_{a_n} \to \delta_a$ in $P(\mathbb{R})$ if $a_n \to a$, with the criterion with real functions.
2. (A) Let $\mu_n$ be the normal law with mean $0$ and variance $\frac{1}{n}$ on $\mathbb{R}$. Show that $\mu_n \to \delta_0$. Hint: write $\int g \, d\mu_n = \int g(x / \sqrt{n}) \, d\mu_1(x)$ and use bounded convergence.
3. (B) Show that the mass $\mu \mapsto \mu(\Omega)$ is continuous on $M_f(\Omega)$, and that $P(\Omega)$ is a closed subset of $M_f(\Omega)$.
4. (B) Let $\mu$ be a finite measure on a metric space and $F$ a closed set. Let $f_n(x) = \max(0, 1 - n \, d(x, F))$. Show that $\int f_n \, d\mu \to \mu(F)$.
5. (B) Let $\mu_n \to \mu$ in $M_f(\Omega)$ and let $g_n$ be bounded continuous functions with $g_n \to g$ uniformly, where $g$ is bounded and continuous. Show that $\int g_n \, d\mu_n \to \int g \, d\mu$.
6. (B) Show that the uniform probability measures on $[0, n]$ do not converge in $P(\mathbb{R})$.
7. (C) Let $\Omega$ be a compact metric space and $\mu_n \to \mu$ in $P(\Omega)$. Show that $\sup_g |\int g \, d\mu_n - \int g \, d\mu| \to 0$, where $g$ runs over the functions $\Omega \to [0, 1]$ that are $1$-Lipschitz. Hint: this set of functions is compact for the uniform distance.

### Notes and history

The topology of weak convergence of measures is the weak star topology of the dual of a space of bounded continuous functions, and the name comes from functional analysis. Textbooks of probability define it with real test functions and call it convergence in distribution when the measures are the laws of random variables. The bounded convergence theorem is the case of dominated convergence with a constant as the dominating function, and many textbooks state it before the general theorem.

### Reference

<?reference?>
