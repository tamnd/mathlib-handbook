---
title: The variation and the boundedness of a vector measure
kind: theory
modules:
  - Mathlib.MeasureTheory.VectorMeasure.Variation.Defs
  - Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
  - Mathlib.MeasureTheory.VectorMeasure.Variation.Semivariation
explains:
  E3: [MeasureTheory.VectorMeasure.variation, MeasureTheory.VectorMeasure.eNorm_apply_le_bound]
  E2: [MeasureTheory.VectorMeasure.ennrealVariation, MeasureTheory.VectorMeasure.eNorm_measure_le_variation, MeasureTheory.VectorMeasure.variation_zero, MeasureTheory.VectorMeasure.variation_neg, MeasureTheory.VectorMeasure.ennrealVariation_eq_self, MeasureTheory.VectorMeasure.absolutelyContinuous, MeasureTheory.VectorMeasure.exists_subset_lt_eNorm_apply_of_lt_semivariation]
  E1: auto
lower:
  MeasureTheory.VectorMeasure.ennrealVariation: "the form of MeasureTheory.VectorMeasure.variation as a vector measure with values in [0, ∞], used to state absolute continuity with respect to the variation"
  MeasureTheory.VectorMeasure.eNorm_measure_le_variation: "a first property of the definition MeasureTheory.VectorMeasure.variation, the case of the trivial partition"
  MeasureTheory.VectorMeasure.variation_zero: "a simp lemma of the API of MeasureTheory.VectorMeasure.variation: the variation of the zero vector measure"
  MeasureTheory.VectorMeasure.variation_neg: "a simp lemma of the API of MeasureTheory.VectorMeasure.variation: the variation does not change under negation"
  MeasureTheory.VectorMeasure.ennrealVariation_eq_self: "the API of MeasureTheory.VectorMeasure.ennrealVariation: for values in [0, ∞] the variation is the vector measure itself"
  MeasureTheory.VectorMeasure.absolutelyContinuous: "a first property of MeasureTheory.VectorMeasure.ennrealVariation, a direct consequence of MeasureTheory.VectorMeasure.eNorm_measure_le_variation"
  MeasureTheory.VectorMeasure.exists_subset_lt_eNorm_apply_of_lt_semivariation: "a technical step of the proof of MeasureTheory.VectorMeasure.eNorm_apply_le_bound, from the Hahn decomposition of a signed measure"
families: []
requires: [V16, V18.C02, V18.C04, V18.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The variation and the boundedness of a vector measure

### Overview

A vector measure $\mu$ with values in a normed space $E$ has two natural sizes. The *variation* $|\mu|$ adds the norms of the values on the pieces of a partition. It is a measure, and it is the reference measure for the integral of Section 4. The *semivariation* $\|\mu\|$ of Section 3 first applies a linear form $\ell$ of norm at most $1$ and then takes the variation of the signed measure $\ell \circ \mu$. It is smaller than the variation.

The two sizes behave differently. The variation can be infinite, even when all values $\mu(A)$ lie in a ball. The semivariation is always finite. This section proves the second fact: each vector measure with values in a real normed space is bounded. The proof combines the Hahn decomposition of Section 5, the theorem of Hahn and Banach of Volume 16 and the countable additivity of $\mu$. On the way, the section collects the first properties of the variation: it dominates the norm, it is zero for the zero measure, it does not change under negation, and it is the measure itself for a measure.

### Definitions

Throughout, $(X, \mathcal{A})$ is a measurable space. The values of a vector measure lie in a space $V$ with an extended norm $\|\cdot\|$ with values in $[0, \infty]$. The main cases are a real normed space $E$ and the space $[0, \infty]$ itself, where $\|x\| = x$.

**Definition (Variation).** Let $\mu$ be a vector measure on $X$ with values in $V$. The *variation* of $\mu$ is the function $|\mu|$ on the measurable sets with
$$|\mu|(A) = \sup \sum_{k=1}^{n} \|\mu(A_k)\|,$$
where the supremum is over the finite families $A_1, \dots, A_n$ of pairwise disjoint measurable subsets of $A$.

The norm $\|\mu(A)\|$ does not measure the size of $\mu$ on $A$, because values on the parts of $A$ can cancel. The variation forbids this cancellation: it measures the total mass. The first property is that $|\mu|$ is a measure. The proof is the construction of Section 3 for a σ-subadditive set function. In short, a partition of $\bigcup_i A_i$ meets each $A_i$ in a partition of $A_i$, and the triangle inequality with the countable additivity of $\mu$ gives $|\mu|(\bigcup_i A_i) \le \sum_i |\mu|(A_i)$. Conversely, partitions of finitely many $A_i$ combine to a partition of the union, which gives the other inequality. For a signed measure $s$, the variation is the total variation $s^+ + s^-$ of Section 2, as Section 3 shows.

::: mathlib
`MeasureTheory.VectorMeasure.variation` · `Mathlib.MeasureTheory.VectorMeasure.Variation.Defs`

The variation is a `MeasureTheory.Measure X`, defined for values in a Hausdorff space with an extended norm, `ENormedAddCommMonoid`. It is `MeasureTheory.preVariation` of the function $A \mapsto \|\mu(A)\|_e$, by `MeasureTheory.VectorMeasure.variation_apply`. The lemma `MeasureTheory.VectorMeasure.exists_lt_sum_of_lt_variation` gives a finite family of disjoint subsets with a sum above any number below $|\mu|(A)$.

<?decl MeasureTheory.VectorMeasure.variation?>
:::

**Definition (Variation as a vector measure).** The measure $|\mu|$, seen as a vector measure with values in $[0, \infty]$, is the *variation vector measure* of $\mu$.

This form exists because the relation $\ll$ of Section 1 compares two vector measures. With it, the statement $\mu \ll |\mu|$ below makes sense in the type of vector measures.

The *semivariation* of a vector measure $\mu$ with values in a real normed space $E$ is, as in Section 3,
$$\|\mu\|(A) = \sup_{\|\ell\| \le 1} |\ell \circ \mu|(A),$$
the supremum over the continuous linear forms $\ell$ on $E$ of norm at most $1$. Each $\ell \circ \mu$ is a signed measure. The number $\|\mu\|(X)$ is the *bound* of $\mu$.

### Theorems and proofs

#### First properties of the variation

**Proposition.** Let $\mu$ be a vector measure. Then $\|\mu(A)\| \le |\mu|(A)$ for each set $A$.

*Proof.* If $A$ is measurable, the family with the single set $A$ is admissible in the supremum, so $\|\mu(A)\| \le |\mu|(A)$. If $A$ is not measurable, then $\mu(A) = 0$ and the inequality is trivial. $\square$

**Proposition.** The variation of the zero vector measure is the zero measure.

*Proof.* Each sum $\sum_k \|0(A_k)\|$ is $0$, so each supremum is $0$. $\square$

**Proposition.** Let $\mu$ be a vector measure with values in a normed additive group. Then $|-\mu| = |\mu|$.

*Proof.* For each measurable $A_k$, $\|(-\mu)(A_k)\| = \|-\mu(A_k)\| = \|\mu(A_k)\|$. So the two suprema are over the same sums. $\square$

**Proposition.** Let $\mu$ be a vector measure with values in $[0, \infty]$. Then its variation vector measure is $\mu$.

*Proof.* Let $A$ be measurable. In $[0, \infty]$ the norm of $x$ is $x$. For disjoint measurable $A_1, \dots, A_n \subseteq A$, additivity and monotonicity give $\sum_k \mu(A_k) = \mu(\bigcup_k A_k) \le \mu(A)$. The family with the single set $A$ gives the value $\mu(A)$. So $|\mu|(A) = \mu(A)$. $\square$

**Proposition.** Each vector measure $\mu$ is absolutely continuous with respect to its variation vector measure: $\mu \ll |\mu|$.

*Proof.* Let $A$ be measurable with $|\mu|(A) = 0$. The first proposition gives $\|\mu(A)\| \le 0$, so $\mu(A) = 0$. $\square$

#### Every vector measure is bounded

From now on, $E$ is a real normed space and $\mu$ is a vector measure with values in $E$. The first step is a property of signed measures that the semivariation inherits.

**Lemma.** Let $A$ be measurable and let $a < \|\mu\|(A)$. Then there is a measurable set $T \subseteq A$ with $a < 2 \|\mu(T)\|$.

*Proof.* By the definition of the semivariation, there is a continuous linear form $\ell$ with $\|\ell\| \le 1$ and $a < |s|(A)$ for the signed measure $s = \ell \circ \mu$. Let $(P, N)$ be a Hahn decomposition of $s$ (Section 5). By Section 3, $|s|$ is the total variation $s^+ + s^-$, so
$$|s|(A) = s(A \cap P) - s(A \cap N) \le 2 \max\big(\lvert s(A \cap P) \rvert, \lvert s(A \cap N) \rvert\big).$$
Let $T$ be the one of $A \cap P$ and $A \cap N$ with the larger value of $\lvert s \rvert$. Then $a < 2 \lvert \ell(\mu(T)) \rvert \le 2 \|\ell\| \|\mu(T)\| \le 2 \|\mu(T)\|$. $\square$

**Theorem (Boundedness of vector measures).** Let $\mu$ be a vector measure on $X$ with values in a real normed space $E$. Then $\|\mu\|(X) < \infty$, and
$$\|\mu(A)\| \le \|\mu\|(X)$$
for each set $A \subseteq X$. In particular, the values of $\mu$ lie in a ball of $E$.

::: mathlib
`MeasureTheory.VectorMeasure.eNorm_apply_le_bound` · `Mathlib.MeasureTheory.VectorMeasure.Variation.Semivariation`

The bound `MeasureTheory.VectorMeasure.bound μ` is the semivariation of `Set.univ` as an element of `ℝ≥0`, so its finiteness is part of the definition. The theorem states `‖μ s‖ₑ ≤ μ.bound` for each set `s`, with no measurability hypothesis. The form with the real norm is `MeasureTheory.VectorMeasure.norm_apply_le_bound`.

<?decl MeasureTheory.VectorMeasure.eNorm_apply_le_bound?>
:::

The idea of the proof is this. If the semivariation is infinite, the lemma gives a piece with a large value. Repeating the argument gives infinitely many disjoint pieces with values of norm at least $1$. This contradicts the convergence of the series $\sum_n \mu(U_n)$.

*Proof.* Step 1: three properties of the semivariation. Let $A$ be measurable. By the theorem of Hahn and Banach (Volume 16), there is a continuous linear form $\ell$ with $\|\ell\| \le 1$ and $\ell(\mu(A)) = \|\mu(A)\|$. Then $\|\mu(A)\| = \lvert (\ell \circ \mu)(A) \rvert \le |\ell \circ \mu|(A) \le \|\mu\|(A)$, by the first proposition. Each $|\ell \circ \mu|$ is a measure, so it is monotone and subadditive. A supremum keeps these properties: $\|\mu\|(A) \le \|\mu\|(B)$ for $A \subseteq B$, and $\|\mu\|(A \cup B) \le \|\mu\|(A) + \|\mu\|(B)$.

Step 2: a splitting. Let $S$ be measurable with $\|\mu\|(S) = \infty$. The claim is that there is a measurable $T \subseteq S$ with $\|\mu\|(T) = \infty$ and $\|\mu(S \setminus T)\| \ge 1$. Apply the lemma to $S$ with $a = 2 \|\mu(S)\| + 2$. It gives a measurable $U \subseteq S$ with $\|\mu(U)\| > \|\mu(S)\| + 1$. Since $\mu(S \setminus U) = \mu(S) - \mu(U)$, the triangle inequality gives $\|\mu(S \setminus U)\| \ge \|\mu(U)\| - \|\mu(S)\| > 1$. By Step 1, $\infty = \|\mu\|(S) \le \|\mu\|(U) + \|\mu\|(S \setminus U)$, so one of the two terms is infinite. If $\|\mu\|(U) = \infty$, take $T = U$: then $\|\mu(S \setminus T)\| > 1$. Otherwise take $T = S \setminus U$: then $S \setminus T = U$ and $\|\mu(U)\| > 1$.

Step 3: a contradiction. Suppose that $\|\mu\|(X) = \infty$. Put $S_0 = X$, and let $S_{n+1}$ be the set $T$ of Step 2 for $S = S_n$. Then $S_0 \supseteq S_1 \supseteq \dots$, each $\|\mu\|(S_n)$ is infinite, and the sets $U_n = S_n \setminus S_{n+1}$ satisfy $\|\mu(U_n)\| \ge 1$. The sets $U_n$ are measurable and pairwise disjoint. By countable additivity, the series $\sum_n \mu(U_n)$ converges in $E$. So $\mu(U_n) \to 0$, which contradicts $\|\mu(U_n)\| \ge 1$. So $\|\mu\|(X) < \infty$.

Step 4: the bound. For a measurable $A$, Step 1 gives $\|\mu(A)\| \le \|\mu\|(A) \le \|\mu\|(X)$. For a set $A$ that is not measurable, $\mu(A) = 0$. $\square$

The proof does not bound the variation. The variation can be infinite, and the last example below shows this. In finite dimension the variation is finite, by Exercise 5.

### Examples

**Example (A signed measure with a density).** Let $\lambda$ be Lebesgue measure on $[0, 1]$, let $f$ be integrable and real, and let $s(A) = \int_A f \, d\lambda$. The claim is $|s|(A) = \int_A \lvert f \rvert \, d\lambda$. For disjoint measurable $A_k \subseteq A$, $\sum_k \lvert s(A_k) \rvert \le \sum_k \int_{A_k} \lvert f \rvert \, d\lambda \le \int_A \lvert f \rvert \, d\lambda$. The two sets $A \cap \{f \ge 0\}$ and $A \cap \{f < 0\}$ give the sum $\int_{A \cap \{f \ge 0\}} f \, d\lambda - \int_{A \cap \{f < 0\}} f \, d\lambda = \int_A \lvert f \rvert \, d\lambda$. So the supremum is attained. For $f(x) = x - \frac{1}{2}$, $s([0, 1]) = 0$ but $|s|([0, 1]) = \frac{1}{4}$.

**Example (Point masses).** Let $x_1, \dots, x_m$ be distinct points of $X$, with $\{x_j\}$ measurable, and let $v_1, \dots, v_m \in E$. Put $\mu(A) = \sum_{x_j \in A} v_j$. A family of disjoint sets $A_k \subseteq A$ gives $\sum_k \|\mu(A_k)\| \le \sum_k \sum_{x_j \in A_k} \|v_j\| \le \sum_{x_j \in A} \|v_j\|$. The family of the sets $\{x_j\}$ with $x_j \in A$ attains this value. So $|\mu| = \sum_j \|v_j\| \, \delta_{x_j}$. With $v_1 = 1$ and $v_2 = -1$ in $\mathbb{R}$, $\mu(X) = 0$ and $|\mu|(X) = 2$.

**Example (A bounded vector measure with infinite variation).** Let $X = \mathbb{N}$ with all subsets measurable, and let $E = \ell^2$ with the unit vectors $e_n$. Put $\mu(A) = \sum_{n \in A} \frac{1}{n + 1} e_n$. The vectors are orthogonal and $\sum_n \frac{1}{(n + 1)^2} < \infty$, so the series converges unconditionally, and $\mu$ is a vector measure. Each value satisfies $\|\mu(A)\|^2 = \sum_{n \in A} \frac{1}{(n + 1)^2} \le \frac{\pi^2}{6}$, as the theorem predicts. But the family $\{0\}, \dots, \{n\}$ gives $|\mu|(\mathbb{N}) \ge \sum_{k=0}^{n} \frac{1}{k + 1}$ for each $n$, so $|\mu|(\mathbb{N}) = \infty$.

### The library around it

- `MeasureTheory.VectorMeasure.ennrealVariation`: the variation of `μ` as a vector measure with values in `ℝ≥0∞`.
- `MeasureTheory.VectorMeasure.eNorm_measure_le_variation`: the inequality `‖μ E‖ₑ ≤ μ.variation E` for each set `E`.
- `MeasureTheory.VectorMeasure.variation_zero`: the variation of `0` is `0`.
- `MeasureTheory.VectorMeasure.variation_neg`: the equality `(-μ).variation = μ.variation`, for values in a normed additive group.
- `MeasureTheory.VectorMeasure.ennrealVariation_eq_self`: for `μ` with values in `ℝ≥0∞`, the equality `μ.ennrealVariation = μ`. The form with measures is `MeasureTheory.VectorMeasure.variation_eq_ennrealToMeasure`.
- `MeasureTheory.VectorMeasure.absolutelyContinuous`: the relation `μ ≪ᵥ μ.ennrealVariation`.
- `MeasureTheory.VectorMeasure.exists_subset_lt_eNorm_apply_of_lt_semivariation`: the lemma of this section. The case of a signed measure and its variation is `MeasureTheory.SignedMeasure.exists_subset_lt_eNorm_apply_of_lt_variation`.
- `MeasureTheory.VectorMeasure.semivariation_le_variation` and `MeasureTheory.VectorMeasure.eNorm_apply_le_semivariation`: the semivariation lies between the norm and the variation.
- `MeasureTheory.VectorMeasure.variation_add_le` and `MeasureTheory.VectorMeasure.variation_smul`: the variation is subadditive and homogeneous.

### Exercises

1. (A) Let $\mu$ and $\nu$ be vector measures with values in $E$. Show that $|\mu + \nu| \le |\mu| + |\nu|$ and that $|c \mu| = \lvert c \rvert \, |\mu|$ for $c \in \mathbb{R}$.
2. (A) Show that $|\mu| = 0$ implies $\mu = 0$.
3. (B) Let $m$ be a measure with $\|\mu(A)\| \le m(A)$ for each measurable $A$. Show that $|\mu| \le m$. Deduce that $|\mu|$ is the smallest measure with this property.
4. (B) Let $f : X \to \mathbb{R}^2$ be integrable for a measure $\lambda$, and let $\mu(A) = \int_A f \, d\lambda$. Show that $|\mu|(A) = \int_A \|f\| \, d\lambda$ for the Euclidean norm. Hint: approximate the direction $f / \|f\|$ by finitely many unit vectors.
5. (B) Let $E$ be finite dimensional. Show that each vector measure with values in $E$ has finite variation. Hint: use a basis, the signed measures of the coordinates and the equivalence of norms.
6. (B) Show that $\|\mu\|(A) \le 2 \sup \{ \|\mu(B)\| : B \subseteq A, \ B \text{ measurable} \}$. Deduce that $\|\mu\|(X) < \infty$ holds if and only if the values of $\mu$ lie in a ball of $E$.
7. (C) Let $\mu$ be the vector measure of the last example. Compute $\|\mu\|(\mathbb{N})$. Hint: for $\ell$ given by a unit vector $c \in \ell^2$, the variation of $\ell \circ \mu$ on $\mathbb{N}$ is $\sum_n \frac{\lvert c_n \rvert}{n + 1}$.

### Notes and history

The variation of a vector measure is the analogue of the total variation of a function on an interval, and it appears in the books on vector measures as the first tool. For a Banach space of infinite dimension, the variation can be infinite, and the semivariation takes its place. The boundedness of vector measures is a classical theorem of the theory, and the proof here follows the one through the semivariation and the property of signed measures. The book of Diestel and Uhl, *Vector Measures*, Chapter 1, treats these notions, and Mathlib cites it.

### Reference

<?reference?>
