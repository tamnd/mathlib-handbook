---
title: The method of exhaustion and finite equivalent measures
kind: theory
modules:
  - Mathlib.MeasureTheory.Measure.Decomposition.Exhaustion
  - Mathlib.MeasureTheory.Measure.WithDensityFinite
explains:
  E3: []
  E2: [MeasureTheory.Measure.toFinite, MeasureTheory.absolutelyContinuous_toFinite, MeasureTheory.toFinite_absolutelyContinuous, MeasureTheory.ae_toFinite, MeasureTheory.Measure.sigmaFiniteSetWRT, MeasureTheory.Measure.sigmaFiniteSet, MeasureTheory.measure_eq_top_of_subset_compl_sigmaFiniteSetWRT, MeasureTheory.restrict_compl_sigmaFiniteSetWRT, MeasureTheory.restrict_compl_sigmaFiniteSet_eq_zero_or_top, MeasureTheory.measure_compl_sigmaFiniteSet_eq_zero_iff_sigmaFinite]
  E1: auto
lower:
  MeasureTheory.Measure.toFinite: "a technical device: a finite measure with the same null sets, used to reduce results on s-finite measures to finite ones"
  MeasureTheory.absolutelyContinuous_toFinite: "one half of the defining property of MeasureTheory.Measure.toFinite, the form of MeasureTheory.toFinite_apply_eq_zero_iff with absolute continuity"
  MeasureTheory.toFinite_absolutelyContinuous: "the other half of the defining property of MeasureTheory.Measure.toFinite"
  MeasureTheory.ae_toFinite: "the form of MeasureTheory.toFinite_apply_eq_zero_iff for the filters of almost everywhere"
  MeasureTheory.Measure.sigmaFiniteSetWRT: "an auxiliary set of the method of exhaustion, the step to the Radon-Nikodym theorem for s-finite measures"
  MeasureTheory.Measure.sigmaFiniteSet: "the special case of MeasureTheory.Measure.sigmaFiniteSetWRT with the two measures equal"
  MeasureTheory.measure_eq_top_of_subset_compl_sigmaFiniteSetWRT: "the defining property of MeasureTheory.Measure.sigmaFiniteSetWRT, a technical step of the extension of the Radon-Nikodym theorem to s-finite measures"
  MeasureTheory.restrict_compl_sigmaFiniteSetWRT: "a direct consequence of MeasureTheory.measure_eq_top_of_subset_compl_sigmaFiniteSetWRT for absolutely continuous measures"
  MeasureTheory.restrict_compl_sigmaFiniteSet_eq_zero_or_top: "the form of MeasureTheory.measure_eq_zero_or_top_of_subset_compl_sigmaFiniteSet for the restricted measure"
  MeasureTheory.measure_compl_sigmaFiniteSet_eq_zero_iff_sigmaFinite: "a characterization of the class MeasureTheory.SigmaFinite by the set MeasureTheory.Measure.sigmaFiniteSet, a corollary of the dichotomy on its complement"
families: []
requires: [V13, V18.C02, V18.C04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The method of exhaustion and finite equivalent measures

### Overview

Many theorems of measure theory need a σ-finite measure. The theorem of Radon and Nikodym in Chapter 4, Section 3 and the theorem of Fubini in Chapter 6 are the main examples. Some natural measures are only s-finite: they are countable sums of finite measures. The measure $\infty \cdot \lambda$, which gives the value $\infty$ to each set of positive Lebesgue measure, is the sum of countably many copies of $\lambda$, but no set of positive measure has finite measure. This section gives two tools that reduce questions on s-finite measures to questions on finite or σ-finite measures.

The first tool replaces an s-finite measure $\mu$ by a finite measure with the same null sets. Almost everywhere statements do not see the difference, so a proof can work with a finite measure. The second tool is the method of exhaustion. It splits the space into a set $S$ on which $\mu$ is σ-finite and a complement on which $\mu$ takes only the values $0$ and $\infty$. The first tool is a step in the proof of the second. Together they extend the theorem of Radon and Nikodym from σ-finite to s-finite measures. Section 4 of this chapter lists these modules with the rest of their API.

Throughout, $(X, \mathcal{A})$ is a measurable space, and a measure gives a value to every subset of $X$ through its outer measure, as in Chapter 2. Recall from Chapter 2 that $\mu$ is *s-finite* if $\mu = \sum_n \mu_n$ for finite measures $\mu_n$, and from Chapter 4, Section 3 that $\nu \ll \mu$ means that each $\mu$-null set is $\nu$-null.

### Definitions

**Definition (Finite equivalent measure).** Let $\mu$ be s-finite. A *finite equivalent measure* of $\mu$ is a finite measure $\mu'$ with $\mu \ll \mu'$ and $\mu' \ll \mu$, so that $\mu$ and $\mu'$ have the same null sets. When $\mu \ne 0$, it can be a probability measure.

The motivation is simple: the filter of almost everywhere depends only on the null sets. A statement of the form "for $\mu$ almost every $x$" is the same statement for $\mu'$, and $\mu'$ is finite.

::: mathlib
`MeasureTheory.Measure.toFinite` · `Mathlib.MeasureTheory.Measure.WithDensityFinite`

For `[SFinite μ]`, `μ.toFinite` is a chosen finite equivalent measure. If `μ` is already finite, Mathlib takes `μ` itself, and in all cases it divides by the total mass. So `μ.toFinite` is a probability measure when `μ ≠ 0`, and `MeasureTheory.toFinite_eq_self` says that a probability measure does not change.

<?decl MeasureTheory.Measure.toFinite?>
:::

**Definition (σ-finite part relative to a measure).** Let $\mu$ and $\nu$ be measures on $X$. A measurable set $S$ is a *σ-finite part of $\mu$ relative to $\nu$* if $\mu$ restricted to $S$ is σ-finite and every $t \subseteq X \setminus S$ with $\nu(t) \ne 0$ has $\mu(t) = \infty$. When $\nu = \mu$, the condition on the complement says that every $t \subseteq X \setminus S$ has $\mu(t) = 0$ or $\mu(t) = \infty$, and $S$ is a *σ-finite part of $\mu$*.

The set $S$ separates the two behaviours of $\mu$. On $S$, the measure is as good as a σ-finite measure. Outside $S$, $\mu$ sees only the null sets of $\nu$, and it gives the value $\infty$ to all the other sets. A σ-finite part is not unique: a $\mu$-null set can move between $S$ and its complement. Theorem 2 below shows that a σ-finite part exists when $\nu$ is s-finite.

::: mathlib
`MeasureTheory.Measure.sigmaFiniteSetWRT` · `Mathlib.MeasureTheory.Measure.Decomposition.Exhaustion`

`μ.sigmaFiniteSetWRT ν` is a chosen σ-finite part of `μ` relative to `ν` if one exists, and the empty set otherwise. The set is measurable by `MeasureTheory.measurableSet_sigmaFiniteSetWRT`, and an instance gives `SigmaFinite (μ.restrict (μ.sigmaFiniteSetWRT ν))` in all cases. The set `μ.sigmaFiniteSet` is `μ.sigmaFiniteSetWRT μ`, with `MeasureTheory.measurableSet_sigmaFiniteSet`.

<?decl MeasureTheory.Measure.sigmaFiniteSetWRT?>
<?decl MeasureTheory.Measure.sigmaFiniteSet?>
:::

### Theorems and proofs

**Proposition 1 (A finite equivalent measure exists).** Every s-finite measure $\mu$ has a finite equivalent measure. If $\mu \ne 0$, it has an equivalent probability measure.

*Proof.* Write $\mu = \sum_n \mu_n$ with finite measures $\mu_n$, and put
$$\mu'(A) = \sum_{n \ge 0} \frac{2^{-n-1}}{1 + \mu_n(X)} \, \mu_n(A).$$
A countable sum of measures with nonnegative coefficients is a measure, and $\mu'(X) \le \sum_n 2^{-n-1} = 1$. A set $A$ is $\mu$-null if and only if $\mu_n(A) = 0$ for every $n$, since a sum of terms in $[0, \infty]$ is $0$ only when each term is $0$. The same holds for $\mu'$, because each coefficient is positive. So $\mu$ and $\mu'$ have the same null sets. If $\mu \ne 0$, then $\mu(X) > 0$, so $\mu'(X) > 0$, and $\mu' / \mu'(X)$ is an equivalent probability measure. $\square$

::: mathlib
`MeasureTheory.absolutelyContinuous_toFinite` · `Mathlib.MeasureTheory.Measure.WithDensityFinite`

The two halves of the equivalence are `MeasureTheory.absolutelyContinuous_toFinite`, `μ ≪ μ.toFinite`, and `MeasureTheory.toFinite_absolutelyContinuous`, `μ.toFinite ≪ μ`. The equality of filters `ae μ.toFinite = ae μ` is `MeasureTheory.ae_toFinite`. All three ask `[SFinite μ]`.

<?decl MeasureTheory.absolutelyContinuous_toFinite?>
<?decl MeasureTheory.toFinite_absolutelyContinuous?>
<?decl MeasureTheory.ae_toFinite?>
:::

The next theorem is the method of exhaustion. The idea is to take a σ-finite part as large as possible. A size is needed to compare sets, and $\mu$ itself cannot measure them, since it can take the value $\infty$ everywhere. A finite measure with the same null sets as $\nu$ does this job.

**Theorem 2 (Exhaustion).** Let $\mu$ be a measure and $\nu$ an s-finite measure on $X$. There is a measurable set $S$ such that $\mu$ restricted to $S$ is σ-finite, and every $t \subseteq X \setminus S$ with $\nu(t) \ne 0$ has $\mu(t) = \infty$.

*Proof.* By Proposition 1, $\nu$ has a finite equivalent measure $\nu'$. A set has $\nu$-measure $0$ if and only if it has $\nu'$-measure $0$, so it suffices to prove the theorem for $\nu'$. Call a measurable set $s$ *good* if $\mu$ restricted to $s$ is σ-finite. The empty set is good. Put
$$c = \sup \{\nu'(s) : s \text{ good}\} \le \nu'(X) < \infty.$$
Choose good sets $s_n$ with $\nu'(s_n) > c - 1/n$, and put $S = \bigcup_n s_n$. Each $s_n$ is covered by countably many measurable sets of finite $\mu$-measure, and the union of these countably many covers covers $S$. So $S$ is good, and $c \ge \nu'(S) \ge \nu'(s_n)$ for all $n$ gives $\nu'(S) = c$.

Let $t \subseteq X \setminus S$ be measurable with $\mu(t) < \infty$. Then $S \cup t$ is good, so $c \ge \nu'(S \cup t) = \nu'(S) + \nu'(t) = c + \nu'(t)$. Since $c$ is finite, $\nu'(t) = 0$. Thus every measurable $t \subseteq X \setminus S$ with $\nu'(t) \ne 0$ has $\mu(t) = \infty$.

Now let $t \subseteq X \setminus S$ be any set with $\nu'(t) \ne 0$. Chapter 2 gives a measurable set $u \supseteq t$ with $\mu(u) = \mu(t)$. The set $u' = u \cap (X \setminus S)$ is measurable, and $t \subseteq u' \subseteq u$ gives $\mu(u') = \mu(t)$. Also $\nu'(u') \ge \nu'(t) > 0$. The measurable case gives $\mu(u') = \infty$, so $\mu(t) = \infty$. $\square$

::: mathlib
`MeasureTheory.measure_eq_top_of_subset_compl_sigmaFiniteSetWRT` · `Mathlib.MeasureTheory.Measure.Decomposition.Exhaustion`

For `[SFinite ν]`: `s ⊆ (μ.sigmaFiniteSetWRT ν)ᶜ → ν s ≠ 0 → μ s = ⊤`. The set `s` need not be measurable. The Mathlib proof follows Theorem 2, with the auxiliary sets `μ.sigmaFiniteSetGE ν n` in the role of the sets $s_n$.

<?decl MeasureTheory.measure_eq_top_of_subset_compl_sigmaFiniteSetWRT?>
:::

When $\mu \ll \nu$, Theorem 2 describes $\mu$ outside $S$ completely: it is the measure $\infty \cdot \nu$, which gives $0$ to the $\nu$-null sets and $\infty$ to all other sets, with the convention $\infty \cdot 0 = 0$.

**Corollary 3 (The complement of the σ-finite part).** Let $\nu$ be s-finite, $\mu \ll \nu$, and $S$ as in Theorem 2. Then $\mu(A \setminus S) = \infty \cdot \nu(A \setminus S)$ for every set $A$.

*Proof.* Put $t = A \setminus S$. If $\nu(t) = 0$, then $\mu(t) = 0$ by $\mu \ll \nu$, and both sides are $0$. If $\nu(t) \ne 0$, then $\mu(t) = \infty$ by Theorem 2, and the right side is $\infty$ too. $\square$

**Corollary 4 (Only the values 0 and ∞).** Let $\mu$ be s-finite, and let $S$ be a σ-finite part of $\mu$. Then each set $t \subseteq X \setminus S$ has $\mu(t) = 0$ or $\mu(t) = \infty$.

*Proof.* Apply Theorem 2 with $\nu = \mu$: if $\mu(t) \ne 0$, then $\mu(t) = \infty$. $\square$

::: mathlib
`MeasureTheory.restrict_compl_sigmaFiniteSetWRT` · `Mathlib.MeasureTheory.Measure.Decomposition.Exhaustion`

Corollary 3 is the equality of measures `μ.restrict (μ.sigmaFiniteSetWRT ν)ᶜ = ⊤ • ν.restrict (μ.sigmaFiniteSetWRT ν)ᶜ`, for `[SFinite ν]` and `μ ≪ ν`. Corollary 4 is `MeasureTheory.restrict_compl_sigmaFiniteSet_eq_zero_or_top`, which says that `μ.restrict μ.sigmaFiniteSetᶜ` takes only the values `0` and `⊤`, for `[SFinite μ]`.

<?decl MeasureTheory.restrict_compl_sigmaFiniteSetWRT?>
<?decl MeasureTheory.restrict_compl_sigmaFiniteSet_eq_zero_or_top?>
:::

The σ-finite part gives a test for σ-finiteness.

**Theorem 5 (A test for σ-finiteness).** Let $\mu$ be s-finite with a σ-finite part $S$. Then $\mu$ is σ-finite if and only if $\mu(X \setminus S) = 0$.

*Proof.* Suppose that $\mu(X \setminus S) = 0$. Cover $S$ by measurable sets $A_n$ of finite measure, which exist because $\mu$ restricted to $S$ is σ-finite. The sets $A_n \cap S$ and $X \setminus S$ have finite measure and cover $X$, so $\mu$ is σ-finite.

Conversely, let $\mu$ be σ-finite, with $X = \bigcup_n B_n$ and $\mu(B_n) < \infty$. Then $X \setminus S = \bigcup_n (B_n \setminus S)$. Each $B_n \setminus S$ lies outside $S$, so it has measure $0$ or $\infty$ by Corollary 4, and its measure is at most $\mu(B_n) < \infty$. So $\mu(B_n \setminus S) = 0$ for all $n$, and countable subadditivity gives $\mu(X \setminus S) = 0$. $\square$

::: mathlib
`MeasureTheory.measure_compl_sigmaFiniteSet_eq_zero_iff_sigmaFinite` · `Mathlib.MeasureTheory.Measure.Decomposition.Exhaustion`

`μ μ.sigmaFiniteSetᶜ = 0 ↔ SigmaFinite μ`, with no hypothesis on `μ`. When `μ` is not s-finite, the first argument of the proof still works, because `μ.restrict μ.sigmaFiniteSet` is σ-finite in all cases. The second direction uses that a σ-finite measure is s-finite.

<?decl MeasureTheory.measure_compl_sigmaFiniteSet_eq_zero_iff_sigmaFinite?>
:::

### Examples

**Example (A σ-finite measure).** Let $\lambda$ be the Lebesgue measure on $\mathbb{R}$. It is σ-finite, so by Theorem 5 the complement of each σ-finite part is $\lambda$-null. One can take $S = \mathbb{R}$. A finite equivalent measure is $\lambda'(A) = \int_A \frac12 e^{-|x|} \, d\lambda(x)$: the density is positive at every point, so $\lambda'(A) = 0$ if and only if $\lambda(A) = 0$, and $\lambda'(\mathbb{R}) = 1$.

**Example (The measure ∞ · λ).** Let $\mu = \infty \cdot \lambda$ on $\mathbb{R}$, so $\mu(A) = 0$ if $\lambda(A) = 0$ and $\mu(A) = \infty$ otherwise. It is s-finite, since $\mu = \sum_n \lambda$, and the sum of countably many copies of a σ-finite measure is a sum of countably many finite measures. A good set $s$ in the proof of Theorem 2 must be covered by sets of finite $\mu$-measure, which are $\lambda$-null, so $\lambda(s) = 0$. Thus every σ-finite part $S$ is $\lambda$-null, and $\mu(\mathbb{R} \setminus S) = \infty$. By Theorem 5, $\mu$ is not σ-finite. The measure $\lambda'$ of the first example is a finite equivalent measure of $\mu$.

**Example (A mixed measure).** Let $\mu = \lambda|_{(-\infty, 0)} + \infty \cdot \lambda|_{[0, \infty)}$ on $\mathbb{R}$. On $(-\infty, 0)$ the measure is σ-finite. A set $t \subseteq [0, \infty)$ has $\mu(t) = 0$ if $\lambda(t) = 0$ and $\mu(t) = \infty$ otherwise. So $S = (-\infty, 0)$ is a σ-finite part of $\mu$, and Corollary 4 is visible: outside $S$, only the values $0$ and $\infty$ occur.

**Counterexample (Not s-finite).** Let $\kappa$ be the counting measure on $\mathbb{R}$, with the Borel sets. A finite measure $\kappa_n$ has at most countably many points $x$ with $\kappa_n(\{x\}) > 0$. So a countable sum of finite measures gives positive measure to at most countably many points, and $\kappa$ is not s-finite. Proposition 1 fails for $\kappa$: if $\kappa'$ is finite, only countably many points have positive $\kappa'$-measure, so some point is $\kappa'$-null and not $\kappa$-null.

### The library around it

Section 4 of this chapter lists these modules with the rest of their API. The dichotomy for sets outside `μ.sigmaFiniteSet` is `MeasureTheory.measure_eq_zero_or_top_of_subset_compl_sigmaFiniteSet`, and the equivalence of null sets is `MeasureTheory.toFinite_apply_eq_zero_iff`. When $\mu$ is σ-finite, $\nu$ is s-finite and $\mu \ll \nu$, `MeasureTheory.measure_compl_sigmaFiniteSetWRT` says that the complement of `μ.sigmaFiniteSetWRT ν` is $\nu$-null.

The main use is the theorem of Radon and Nikodym for s-finite measures. If $\mu \ll \nu$ with $\nu$ s-finite, Corollary 3 gives the density $\infty$ outside the σ-finite part, and the σ-finite theorem of Chapter 4, Section 3 gives the density on the σ-finite part. The equality `MeasureTheory.Measure.withDensity_rnDeriv_eq` and `MeasureTheory.absolutelyContinuous_toFinite` together write an s-finite measure as a measure with a density with respect to `μ.toFinite`.

Common errors of a learner:

- Expecting `μ.toFinite` to agree with $\mu$ on some sets. It keeps only the null sets of $\mu$, not its values.
- Forgetting that `μ.sigmaFiniteSetWRT ν` is the empty set when no σ-finite part exists. The results about its complement then need `[SFinite ν]`.

### Exercises

1. (A) Let $\mu$ be a finite measure. Show that $S = X$ is a σ-finite part of $\mu$ relative to every measure $\nu$.
2. (A) Let $\mu = \delta_0 + \infty \cdot \delta_1$ on $\mathbb{R}$. Find a σ-finite part of $\mu$ and a finite equivalent measure.
3. (B) Let $S$ and $S'$ be two σ-finite parts of an s-finite measure $\mu$. Show that $\mu(S \setminus S') = 0$. Hint: Corollary 4 for $S'$, and the σ-finite cover of $S$.
4. (B) Let $\mu$ be s-finite and $f \ge 0$ measurable. Show that $f = 0$ $\mu$-almost everywhere if and only if $\int f \, d\mu' = 0$ for a finite equivalent measure $\mu'$.
5. (B) Show that a countable sum of σ-finite measures is s-finite, and give an example where it is not σ-finite.
6. (C) Let $\nu$ be s-finite and $\mu \ll \nu$. Use Theorem 2 and the theorem of Radon and Nikodym of Chapter 4, Section 3 to find a measurable $f : X \to [0, \infty]$ with $\mu(A) = \int_A f \, d\nu$ for all measurable $A$. Hint: first replace $\nu$ by a finite equivalent measure on $S$.

### Notes and history

The method of exhaustion is a standard argument of measure theory: it takes a supremum over a family of sets, and a sequence that approaches the supremum. The book of Halmos on measure theory uses it for the decomposition of a measure into a σ-finite part and a rest. The Mathlib files have Rémy Degenne as author.

### Reference

<?reference?>
