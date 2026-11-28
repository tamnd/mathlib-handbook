---
title: The measure of a σ-subadditive content
kind: theory
modules:
  - Mathlib.MeasureTheory.OuterMeasure.OfAddContent
explains:
  E3: [MeasureTheory.AddContent.measure, MeasureTheory.AddContent.measure_eq]
  E2: []
  E1: auto
families: []
requires: [V03, V04, V13, V18.C01]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The measure of a σ-subadditive content

### Overview

Section 2 extends a countably additive function from a ring of sets to a measure. The natural families of sets in practice are smaller than rings: the half open intervals $(u, v]$ of the line, the boxes of $\mathbb{R}^n$, the measurable rectangles of a product, the cylinders of an infinite product. The union of two intervals is not an interval, but the difference of two intervals is a finite disjoint union of intervals. Such a family is a semiring of sets. Section 6 gives the language of semirings and additive contents. This section proves the extension theorem on a semiring: a content that is σ-subadditive on the semiring is the restriction of a measure on the generated σ-algebra.

The proof follows the proof for rings of Section 2. The outer measure of the content agrees with the content on the semiring, and every member of the semiring is Carathéodory measurable. The new point is that the pieces of a difference are only finite disjoint unions of members of the semiring, so each step must split them.

### Definitions

The definitions of Section 6 are recalled here in the form that the proofs use.

A *semiring of sets* on $X$ is a family $C$ of subsets with three properties: $\emptyset \in C$; $s \cap t \in C$ for $s, t \in C$; and for $s, t \in C$ there are finitely many pairwise disjoint $p_1, \dots, p_k \in C$ with $s \setminus t = p_1 \cup \dots \cup p_k$. An *additive content* on $C$ is a map $m : C \to [0, \infty]$ with $m(\emptyset) = 0$ and $m(p_1 \cup \dots \cup p_k) = \sum_j m(p_j)$ for pairwise disjoint $p_j \in C$ whose union is in $C$. It is *σ-subadditive* if $m\big(\bigcup_i f_i\big) \le \sum_i m(f_i)$ for every sequence $(f_i)$ in $C$ whose union is in $C$.

The *outer measure of $m$* is the outer measure of Section 2 for the covers by members of $C$:
$$\mu^*(A) = \inf\Big\{\sum_i m(u_i) : u_i \in C, \ A \subseteq \bigcup_i u_i\Big\},$$
with $\inf \emptyset = \infty$. By the proposition of Section 2 it is an outer measure, with $\mu^*(s) \le m(s)$ for $s \in C$.

**Definition (the measure of a content).** Let $C$ be a semiring on $X$, $m$ a σ-subadditive content on $C$, and $\Sigma$ a σ-algebra on $X$ with $\Sigma \subseteq \sigma(C)$. The *measure of $m$* on $\Sigma$ is the restriction of $\mu^*$ to $\Sigma$. Theorem 4 below shows that it is a measure. Corollary 5 shows that it extends $m$ when $\Sigma = \sigma(C)$.

The motivation is the construction of the measures of the volume from elementary data. The length of the intervals $(u, v]$ gives the Lebesgue measure, the products of side lengths give the volume of $\mathbb{R}^n$, and the products $\mu(A) \nu(B)$ on rectangles give the product measure. In each case the content is easy to define and to check for finite additivity. The hard step is σ-subadditivity, and after that step the theorem of this section does the rest.

Its first properties are the following.

- For each $A \subseteq X$ in $\Sigma$, the value is the infimum of the sums $\sum_i m(u_i)$ over the covers of $A$ by members of $C$.
- The measure is monotone in the content: if $m \le m'$ on $C$, then the measure of $m$ is at most the measure of $m'$, because each cover gives a smaller sum for $m$.
- A set $A \in \Sigma$ that is not covered by countably many members of $C$ has the measure $\infty$.

::: mathlib
`MeasureTheory.AddContent.measure` · `Mathlib.MeasureTheory.OuterMeasure.OfAddContent`

The arguments are `m : AddContent ℝ≥0∞ C`, `hC : IsSetSemiring C`, `hC_gen : mα ≤ MeasurableSpace.generateFrom C` and `m_sigma_subadd : m.IsSigmaSubadditive`. It is the trim to `mα` of `MeasureTheory.AddContent.measureCaratheodory`, the measure on the Carathéodory σ-algebra of the induced outer measure.

<?decl MeasureTheory.AddContent.measure?>
:::

### Theorems and proofs

Throughout, $C$ is a semiring on $X$ and $m$ is an additive content on $C$.

**Lemma 1 (Monotonicity).** If $s, t \in C$ and $t \subseteq s$, then $m(t) \le m(s)$. More generally, if $t_1, \dots, t_n \in C$ are pairwise disjoint subsets of $s \in C$, then $\sum_j m(t_j) \le m(s)$.

*Proof.* For one set, write $s \setminus t = p_1 \cup \dots \cup p_k$ with pairwise disjoint $p_j \in C$. Then $s$ is the disjoint union of $t, p_1, \dots, p_k$, all in $C$, and additivity gives $m(s) = m(t) + \sum_j m(p_j) \ge m(t)$. For $n$ sets, Lemma 2 below writes $s \setminus (t_1 \cup \dots \cup t_n)$ as a finite disjoint union of members $q_1, \dots, q_l$ of $C$. Then $s$ is the disjoint union of the $t_j$ and the $q_i$, and additivity gives $m(s) = \sum_j m(t_j) + \sum_i m(q_i)$. $\square$

**Lemma 2 (Differences of finite unions).** For $s, t_1, \dots, t_n \in C$, the set $s \setminus (t_1 \cup \dots \cup t_n)$ is the union of finitely many pairwise disjoint members of $C$.

*Proof.* Induction on $n$. For $n = 0$ the set is $s$. Assume that $s \setminus (t_1 \cup \dots \cup t_{n-1}) = q_1 \cup \dots \cup q_l$ with pairwise disjoint $q_i \in C$. Then
$$s \setminus (t_1 \cup \dots \cup t_n) = \bigcup_{i=1}^{l} (q_i \setminus t_n).$$
Each $q_i \setminus t_n$ is a finite disjoint union of members of $C$, by the axiom of a semiring, and these pieces lie in $q_i$. The sets $q_i$ are pairwise disjoint, so all pieces together are pairwise disjoint. $\square$

**Theorem 3 (The outer measure on $C$).** Let $m$ be σ-subadditive. Then $\mu^*(s) = m(s)$ for each $s \in C$.

*Proof.* The cover of $s$ by $s$ itself gives $\mu^*(s) \le m(s)$. For the other inequality, let $(u_i)$ be a sequence in $C$ with $s \subseteq \bigcup_i u_i$. The sets $s \cap u_i$ are in $C$, and their union is $s$, which is in $C$. By σ-subadditivity and Lemma 1,
$$m(s) \le \sum_i m(s \cap u_i) \le \sum_i m(u_i).$$
Take the infimum over the covers: $m(s) \le \mu^*(s)$. $\square$

In this proof σ-subadditivity applies directly, because the definition asks only that the union be in $C$, not that the sets be disjoint. On a ring, the proof of Section 2 makes the sets disjoint first. On a semiring the pieces of that step would not be in $C$.

::: mathlib
`MeasureTheory.AddContent.inducedOuterMeasure_eq` · `Mathlib.MeasureTheory.OuterMeasure.OfAddContent`

Theorem 3: for `s ∈ C` and a σ-subadditive `m`, the value of `inducedOuterMeasure (fun x _ ↦ m x) _ _` at `s` is `m s`.

<?decl MeasureTheory.AddContent.inducedOuterMeasure_eq?>
:::

**Theorem 4 (Members of $C$ are measurable).** Each $A \in C$ is Carathéodory measurable for $\mu^*$. So $\sigma(C)$ is contained in the Carathéodory σ-algebra $\mathcal{M}$ of $\mu^*$, and for each σ-algebra $\Sigma \subseteq \sigma(C)$, the restriction of $\mu^*$ to $\Sigma$ is a measure.

*Proof.* Let $A \in C$ and $T \subseteq X$. It suffices to show $\mu^*(T \cap A) + \mu^*(T \setminus A) \le \mu^*(T)$, by the criterion of Section 2. If $\mu^*(T) = \infty$ there is nothing to prove. Otherwise let $(u_i)$ be a sequence in $C$ that covers $T$. For each $i$, the set $u_i \cap A$ is in $C$, and by the axiom of a semiring $u_i \setminus A = v_{i1} \cup \dots \cup v_{ik_i}$ with pairwise disjoint $v_{ij} \in C$. The set $u_i$ is the disjoint union of $u_i \cap A$ and the $v_{ij}$, so additivity gives
$$m(u_i) = m(u_i \cap A) + \sum_{j=1}^{k_i} m(v_{ij}).$$
The sets $u_i \cap A$ cover $T \cap A$, and the countable family of all $v_{ij}$ covers $T \setminus A$. Thus
$$\sum_i m(u_i) = \sum_i m(u_i \cap A) + \sum_{i, j} m(v_{ij}) \ge \mu^*(T \cap A) + \mu^*(T \setminus A).$$
Take the infimum over the covers of $T$. Then $C \subseteq \mathcal{M}$. The theorem of Carathéodory of Section 2 says that $\mathcal{M}$ is a σ-algebra and that $\mu^*$ is a measure on $\mathcal{M}$. So $\sigma(C) \subseteq \mathcal{M}$, and the restriction of a measure to a smaller σ-algebra is a measure. $\square$

The theorem does not need σ-subadditivity. It is Theorem 3 that needs it, and without Theorem 3 the measure need not extend $m$.

::: mathlib
`MeasureTheory.AddContent.isCaratheodory_inducedOuterMeasure_of_mem` · `Mathlib.MeasureTheory.OuterMeasure.OfAddContent`

Theorem 4 for one member `s ∈ C`. The form for all sets of `MeasurableSpace.generateFrom C` is `MeasureTheory.AddContent.isCaratheodory_inducedOuterMeasure`.

<?decl MeasureTheory.AddContent.isCaratheodory_inducedOuterMeasure_of_mem?>
:::

**Corollary 5 (The measure extends the content).** Let $m$ be σ-subadditive and $\Sigma = \sigma(C)$. Let $\mu$ be the measure of $m$ on $\Sigma$. Then $\mu(s) = m(s)$ for each $s \in C$.

*Proof.* Each $s \in C$ is in $\sigma(C) = \Sigma$, so $\mu(s) = \mu^*(s)$ by the definition. Theorem 3 gives $\mu^*(s) = m(s)$. $\square$

The hypothesis $\Sigma = \sigma(C)$ makes each member of $C$ measurable. For a smaller $\Sigma$, the value $\mu(s)$ of a measure at a set $s \notin \Sigma$ is the infimum of $\mu(t)$ over the measurable $t \supseteq s$, by Section 1, and it can be larger than $m(s)$.

::: mathlib
`MeasureTheory.AddContent.measure_eq` · `Mathlib.MeasureTheory.OuterMeasure.OfAddContent`

Corollary 5: with `hC_gen : mα = MeasurableSpace.generateFrom C` and `s ∈ C`, the measure `m.measure hC _ m_sigma_subadd` takes the value `m s` at `s`.

<?decl MeasureTheory.AddContent.measure_eq?>
:::

**Corollary 6 (Uniqueness).** Let $m$ be σ-subadditive, and assume that $X = \bigcup_n s_n$ with $s_n \in C$ and $m(s_n) < \infty$. Each measure $\nu$ on $\sigma(C)$ with $\nu(s) = m(s)$ for all $s \in C$ is the measure of $m$.

*Proof.* A semiring is closed under finite intersections, so it is a π-system. The measure $\mu$ of $m$ and $\nu$ agree on this π-system by Corollary 5, and $X$ is a countable union of members of the π-system with finite measure. Section 3 proves that two such measures are equal on the generated σ-algebra. $\square$

### Examples

**Example (weights on the points).** On $X = \mathbb{N}$ let $C$ consist of $\emptyset$ and the singletons $\{n\}$. It is a semiring: $\{n\} \cap \{k\}$ is $\{n\}$ or $\emptyset$, and $\{n\} \setminus \{k\}$ is $\{n\}$ or $\emptyset$. Let $w_n \in [0, \infty]$ and put $m(\{n\}) = w_n$, $m(\emptyset) = 0$. A disjoint family in $C$ with union in $C$ has at most one nonempty member, so $m$ is additive, and the same argument gives σ-subadditivity. The σ-algebra $\sigma(C)$ is the family of all subsets, because each subset is a countable union of singletons. The measure of $m$ is $\mu(A) = \sum_{n \in A} w_n$: the cover of $A$ by its own singletons gives $\le$, and a cover by members of $C$ must contain $\{n\}$ for each $n \in A$, which gives $\ge$. For $w_n = 1$ it is the counting measure of Section 1, and for $w_n = 2^{-n-1}$ it is the probability measure $\sum_n 2^{-n-1} \delta_n$ there.

**Example (the length of intervals).** On $\mathbb{R}$ let $C$ consist of the intervals $(u, v]$ with $u \le v$. It is a semiring: the intersection of two such intervals is such an interval, and $(u, v] \setminus (u', v']$ is the union of at most two disjoint such intervals. The length $m((u, v]) = v - u$ is additive, because a finite disjoint union of intervals $(u_j, v_j]$ that is an interval $(u, v]$ comes from a subdivision $u = c_0 < c_1 < \dots < c_k = v$. Chapter 3, Section 1 proves that $m$ is σ-subadditive with the compactness of closed intervals. The Borel σ-algebra of $\mathbb{R}$ is generated by $C$, and Corollary 5 gives a measure $\lambda$ with $\lambda((u, v]) = v - u$, the Lebesgue measure. Corollary 6 applies with $s_n = (-n, n]$ and gives its uniqueness.

**Counterexample (σ-subadditivity is necessary).** On $X = \mathbb{Q}$ let $C$ consist of the sets $(u, v] \cap \mathbb{Q}$ with $u \le v$ real, and put $m((u, v] \cap \mathbb{Q}) = v - u$. It is a semiring and an additive content, by the argument of the previous example. List the rationals of $(0, 1]$ as $q_0, q_1, \dots$, and let $f_i = (\max(0, q_i - 4^{-i-1}), q_i] \cap \mathbb{Q}$. Each $f_i$ is in $C$, and $\bigcup_i f_i = (0, 1] \cap \mathbb{Q}$, which is in $C$. But $\sum_i m(f_i) \le \sum_i 4^{-i-1} = \tfrac13 < 1$. So $m$ is not σ-subadditive. No measure on $\sigma(C)$ extends $m$: such a measure would give each singleton $\{q\}$ a measure at most $m((q - \delta, q] \cap \mathbb{Q}) = \delta$ for each $\delta > 0$, so the measure $0$, and the countable set $(0, 1] \cap \mathbb{Q}$ would then have the measure $0 \ne 1$.

### The library around it

Section 6 lists the API around these results: the semirings of `MeasureTheory.IsSetSemiring`, the contents of `MeasureTheory.AddContent`, the predicate `MeasureTheory.AddContent.IsSigmaSubadditive`, and the criteria for σ-additivity from continuity at the empty set and from compact systems. On a semiring, a σ-subadditive content is σ-additive, by `MeasureTheory.addContent_iUnion_eq_tsum_of_disjoint_of_IsSigmaSubadditive`.

The measure on the Carathéodory σ-algebra is `MeasureTheory.AddContent.measureCaratheodory`. Its σ-algebra is in general larger than $\sigma(C)$: for the length of intervals it is the σ-algebra of the Lebesgue measurable sets.

::: mathlib
`MeasureTheory.AddContent.measureCaratheodory` · `Mathlib.MeasureTheory.OuterMeasure.OfAddContent`

The measure of Theorem 4 on the Carathéodory σ-algebra of the induced outer measure. Its type is a `Measure α` for the σ-algebra `(inducedOuterMeasure _ _ _).caratheodory`, not for an instance on `α`.

<?decl MeasureTheory.AddContent.measureCaratheodory?>
:::

Common errors of a learner:

- Giving `hC_gen` as `generateFrom C ≤ mα`. The definition needs the other inclusion, `mα ≤ generateFrom C`, and `MeasureTheory.AddContent.measure_eq` needs the equality.
- Proving σ-additivity on disjoint sequences and expecting σ-subadditivity. On a semiring the converse direction needs more work; on a ring `MeasureTheory.isSigmaSubadditive_of_addContent_iUnion_eq_tsum` gives it.
- Reading `m s` for `s ∉ C`. The coercion of the content is defined on all sets, but no lemma relates it to the measure there.

### Exercises

1. (A) Show that the family of the sets $(u, v] \times (u', v']$ with $u \le v$ and $u' \le v'$ is a semiring on $\mathbb{R}^2$. *Hint:* write the difference of two rectangles as at most four disjoint rectangles.
2. (A) Show that each ring of sets is a semiring.
3. (A) In the example of weights on the points, let $w_0 = \infty$ and $w_n = 0$ for $n \ge 1$. Compute $\mu(\{0, 1\})$ and $\mu(\{1, 2, 3, \dots\})$.
4. (B) Let $C$ be a semiring and $m$ an additive content on $C$. Show that $m(t_1 \cup \dots \cup t_n) \le \sum_j m(t_j)$ when $t_1, \dots, t_n \in C$ and their union is in $C$. *Hint:* make the sets disjoint with Lemma 2 and use Lemma 1.
5. (B) Let $m$ be σ-subadditive on a semiring $C$. Show that $m\big(\bigcup_i f_i\big) = \sum_i m(f_i)$ for each disjoint sequence in $C$ whose union is in $C$.
6. (B) Show that the counterexample on $\mathbb{Q}$ satisfies all hypotheses of Theorem 4, and compute the measure on $\sigma(C)$ that Theorem 4 gives.
7. (C) Let $\Sigma \subsetneq \sigma(C)$. Give an example in which the measure of $m$ on $\Sigma$ has a value larger than $m(s)$ at some $s \in C$. *Hint:* take $\Sigma = \{\emptyset, X\}$.

### Notes and history

The theorem is the extension theorem of Carathéodory in the form for semirings, which is the form most textbooks of measure theory give for the construction of the Lebesgue measure and the product measures. In Mathlib the files on semirings, contents and the measure of a content are by Rémy Degenne and Peter Pfaffelhuber.

### Reference

<?reference?>
