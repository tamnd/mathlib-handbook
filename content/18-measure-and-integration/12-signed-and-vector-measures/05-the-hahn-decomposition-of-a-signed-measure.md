---
title: The Hahn decomposition of a signed measure
kind: theory
modules:
  - Mathlib.MeasureTheory.VectorMeasure.Decomposition.Hahn
explains:
  E3: [MeasureTheory.SignedMeasure.exists_isCompl_positive_negative]
  E1: auto
families: []
requires: [V18.C02, V18.C04, V18.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The Hahn decomposition of a signed measure

### Overview

Let $f$ be an integrable function on $[0, 1]$ and put $s(E) = \int_E f \, d\lambda$. The set function $s$ is countably additive, but it can take negative values. The set $P = \{f \ge 0\}$ splits the interval in two: every measurable subset of $P$ has $s \ge 0$, and every measurable subset of the complement has $s \le 0$. The theorem of Hahn says that such a split exists for every signed measure, even when no density $f$ is available.

The proof is a careful exhaustion. A first lemma finds, inside a set of negative value, a subset on which $s$ is negative everywhere. It removes pieces of positive value in a greedy order, and the convergence of a series controls the pieces. The theorem then takes a negative set of the least possible value, and the lemma shows that its complement is positive. Section 2 of this chapter describes the Mathlib API of the decompositions of Hahn and Jordan. This section gives the proofs in full.

### Definitions

Throughout, $(X, \mathcal{A})$ is a measurable space.

**Definition (Signed measure).** A *signed measure* on $X$ is a function $s : \mathcal{A} \to \mathbb{R}$ with $s(\emptyset) = 0$ such that for each sequence $E_1, E_2, \dots$ of pairwise disjoint measurable sets, the series $\sum_k s(E_k)$ converges and its sum is $s\big(\bigcup_k E_k\big)$.

The union does not depend on the order of the sets, so the series converges in every order, and therefore it converges absolutely. A signed measure is finitely additive, and $s(A \setminus B) = s(A) - s(B)$ for $B \subseteq A$. The difference $\mu - \nu$ of two finite measures is a signed measure, and so is $E \mapsto \int_E f \, d\mu$ for an integrable $f$.

**Definition (Positive and negative sets).** A measurable set $A$ is *positive* for $s$ if $s(E) \ge 0$ for every measurable $E \subseteq A$, and *negative* if $s(E) \le 0$ for every measurable $E \subseteq A$.

A measurable subset of a positive set is positive, and the same holds for negative sets. A set can have $s(A) \ge 0$ without being positive: for $s = \delta_0 - \delta_1$ on $\mathbb{R}$, the set $\{0, 1\}$ has value $0$ but contains $\{1\}$ of value $-1$.

### Theorems and proofs

**Lemma (Unions of negative sets).** A countable union of negative sets is negative.

*Proof.* Let $B_1, B_2, \dots$ be negative and $B = \bigcup_k B_k$. Put $C_k = B_k \setminus (B_1 \cup \dots \cup B_{k - 1})$. The $C_k$ are pairwise disjoint and measurable, with union $B$, and $C_k \subseteq B_k$. Let $E \subseteq B$ be measurable. Then $E$ is the disjoint union of the sets $E \cap C_k$, and $E \cap C_k \subseteq B_k$ gives $s(E \cap C_k) \le 0$. By countable additivity, $s(E) = \sum_k s(E \cap C_k) \le 0$. $\square$

**Lemma (A negative subset).** Let $A$ be measurable with $s(A) < 0$. Then there is a negative set $B \subseteq A$ with $s(B) \le s(A) < 0$.

*Proof.* The idea is to remove from $A$ pieces of positive value, always one of almost the largest possible size. Build disjoint measurable sets $E_1, E_2, \dots \subseteq A$ by recursion. Put $A_0 = A$. At step $k \ge 1$, let $A_{k - 1} = A \setminus (E_1 \cup \dots \cup E_{k - 1})$.

- If $A_{k - 1}$ is negative, stop, and put $B = A_{k - 1}$.
- Otherwise some measurable $E \subseteq A_{k - 1}$ has $s(E) > 0$. Let $n_k$ be the least integer $n \ge 1$ such that some measurable $E \subseteq A_{k - 1}$ has $s(E) > \frac{1}{n}$. Choose such a set $E_k$, with $s(E_k) > \frac{1}{n_k}$.

Each $E_j$ has $s(E_j) > 0$. If the recursion stops at step $k$, then $s(B) = s(A) - \sum_{j < k} s(E_j) \le s(A)$, and $B$ is negative.

Suppose that the recursion never stops. The sets $E_k$ are pairwise disjoint, so the series $\sum_k s(E_k)$ converges. Its terms tend to $0$, and $\frac{1}{n_k} < s(E_k)$ gives $n_k \to \infty$. Put $B = A \setminus \bigcup_k E_k$. By countable additivity,
$$s(B) = s(A) - \sum_k s(E_k) \le s(A) < 0.$$
It remains to show that $B$ is negative. Let $E \subseteq B$ be measurable, and suppose that $s(E) > 0$. Since $n_k \to \infty$, there is $k$ with $n_k \ge 2$ and $\frac{1}{n_k - 1} < s(E)$. The set $E$ lies in $B \subseteq A_{k - 1}$. So at step $k$ the integer $n = n_k - 1 \ge 1$ already had a set $E \subseteq A_{k - 1}$ with $s(E) > \frac{1}{n}$. This contradicts the choice of $n_k$ as the least such integer. Hence $s(E) \le 0$, and $B$ is negative. $\square$

The minimal choice of $n_k$ is the key point. It forces each removed piece to be nearly as large as possible, so a piece of positive value that is left behind would have been removed.

::: mathlib
`MeasureTheory.SignedMeasure.exists_subset_restrict_nonpos` · `Mathlib.MeasureTheory.VectorMeasure.Decomposition.Hahn`

It takes `s i < 0` and gives a measurable `j ⊆ i` with `s ≤[j] 0` and `s j < 0`. The notation `s ≤[j] 0` is `VectorMeasure.restrict s j ≤ VectorMeasure.restrict 0 j`: the inequality on every measurable subset of `j`.

<?decl MeasureTheory.SignedMeasure.exists_subset_restrict_nonpos?>
:::

**Theorem (Hahn decomposition).** Let $s$ be a signed measure on $X$. There are measurable sets $P$ and $N$ with $P \cap N = \emptyset$ and $P \cup N = X$ such that $P$ is positive and $N$ is negative.

*Proof.* Let $c = \inf\{s(B) : B \text{ negative}\}$. The empty set is negative, so $c \le 0$, and a priori $c$ may be $-\infty$. Choose negative sets $B_1, B_2, \dots$ with $s(B_k) \to c$. Let $N = \bigcup_k B_k$. It is negative by the lemma on unions. For each $k$, the set $N \setminus B_k$ is a measurable subset of $N$, so $s(N \setminus B_k) \le 0$ and
$$s(N) = s(B_k) + s(N \setminus B_k) \le s(B_k).$$
Letting $k \to \infty$ gives $s(N) \le c$. Since $N$ is negative, $c \le s(N)$. So $c = s(N)$, a real number.

Let $P = X \setminus N$. Suppose that $P$ is not positive. Then some measurable $A \subseteq P$ has $s(A) < 0$. The lemma on negative subsets gives a negative $B \subseteq A$ with $s(B) < 0$. The set $N \cup B$ is negative, by the lemma on unions, and it is a disjoint union, so
$$s(N \cup B) = s(N) + s(B) < c.$$
This contradicts the definition of $c$. So $P$ is positive. $\square$

The finiteness of the values of $s$ enters twice: in the lemma, where a convergent series has terms that tend to $0$, and in the theorem, where $s(N)$ is a real number and the strict inequality $c + s(B) < c$ makes sense.

::: mathlib
`MeasureTheory.SignedMeasure.exists_isCompl_positive_negative` · `Mathlib.MeasureTheory.VectorMeasure.Decomposition.Hahn`

For `s : SignedMeasure α` it gives sets `i` and `j` that are measurable, with `0 ≤[i] s`, `s ≤[j] 0` and `IsCompl i j`. The predicate `IsCompl i j` says that `i ∩ j = ∅` and `i ∪ j = univ`, in the language of lattices. The form with a set and its complement is `MeasureTheory.SignedMeasure.exists_compl_positive_negative`. A signed measure in Mathlib is a `VectorMeasure α ℝ`, so its values are real numbers, as in the definition above.

<?decl MeasureTheory.SignedMeasure.exists_isCompl_positive_negative?>
<?decl MeasureTheory.SignedMeasure.exists_compl_positive_negative?>
:::

**Proposition (Uniqueness up to null sets).** Let $(P, N)$ and $(P', N')$ be two Hahn decompositions of $s$. Then $s(E) = 0$ for each measurable $E \subseteq P \mathbin{\triangle} P'$.

*Proof.* The set $E \cap (P \setminus P')$ lies in $P$ and in $N' = X \setminus P'$. It is a subset of a positive set and of a negative set, so its value is both $\ge 0$ and $\le 0$. The same holds for $E \cap (P' \setminus P)$. The value $s(E)$ is the sum of these two values, so it is $0$. $\square$

::: mathlib
`MeasureTheory.SignedMeasure.of_symmDiff_compl_positive_negative` · `Mathlib.MeasureTheory.VectorMeasure.Decomposition.Hahn`

It gives `s (symmDiff i j) = 0` and the same for the complements. The proposition above, for every subset of the symmetric difference, follows from it applied to the restrictions.

<?decl MeasureTheory.SignedMeasure.of_symmDiff_compl_positive_negative?>
:::

**Corollary (Jordan decomposition).** Let $(P, N)$ be a Hahn decomposition of $s$. Then $s^+(E) = s(E \cap P)$ and $s^-(E) = -s(E \cap N)$ define finite measures with $s = s^+ - s^-$. They are mutually singular: $s^+(N) = 0$ and $s^-(P) = 0$. In particular $|s(E)| \le s^+(X) + s^-(X)$ for all $E$, so $s$ is bounded.

*Proof.* The function $s^+$ is nonnegative, since $E \cap P$ is a subset of the positive set $P$. It is countably additive because $s$ is, and $s^+(\emptyset) = 0$. So $s^+$ is a measure, finite since its values are real. The same argument works for $s^-$. For each $E$, $s(E) = s(E \cap P) + s(E \cap N) = s^+(E) - s^-(E)$. The values $s^+(N) = s(N \cap P) = 0$ and $s^-(P) = 0$ give the mutual singularity. Finally $|s(E)| \le s^+(E) + s^-(E) \le s^+(X) + s^-(X)$. $\square$

### Examples

**Example (A density).** On $[0, 1]$ let $s(E) = \int_E (x - \frac{1}{2}) \, dx$. The set $P = [\frac{1}{2}, 1]$ is positive, since the integrand is nonnegative there, and $N = [0, \frac{1}{2})$ is negative. So $(P, N)$ is a Hahn decomposition. The parts are $s^+(E) = \int_{E \cap P} (x - \frac{1}{2}) \, dx$ and $s^-(E) = \int_{E \cap N} (\frac{1}{2} - x) \, dx$, with total masses
$$s^+([0, 1]) = \int_{1/2}^1 \Big(x - \frac{1}{2}\Big) dx = \frac{1}{8}, \qquad s^-([0, 1]) = \frac{1}{8}.$$
The number $c$ of the proof is $s(N) = -\frac{1}{8}$, the least value of $s$ on any measurable set. The decomposition is not unique: $P' = (\frac{1}{2}, 1]$ also works, and $P \mathbin{\triangle} P' = \{\frac{1}{2}\}$ is a null set.

**Example (Two point masses).** On $\mathbb{R}$ with the Borel sets let $s = \delta_0 - \delta_1$, so $s(E) = \mathbf{1}_E(0) - \mathbf{1}_E(1)$. A measurable set $P$ is positive if and only if $1 \notin P$, and $N = \mathbb{R} \setminus P$ is negative if and only if $0 \notin N$. So the Hahn decompositions are the pairs with $0 \in P$ and $1 \in N$. For instance $P = \{0\}$ works, and so does $P = (-\infty, \frac{1}{2})$. Their symmetric difference does not contain $0$ or $1$, so every subset of it has value $0$, as the proposition on uniqueness says. The Jordan parts are $s^+ = \delta_0$ and $s^- = \delta_1$ for each choice.

**Example (The difference of two measures).** Let $\mu, \nu$ be finite measures and $s = \mu - \nu$. A Hahn decomposition $(P, N)$ of $s$ gives $\nu(T) \le \mu(T)$ for $T \subseteq P$ and $\mu(T) \le \nu(T)$ for $T \subseteq N$. This is the Hahn decomposition for two measures of Chapter 4, Section 3, `MeasureTheory.hahn_decomposition`. For $\mu = \lambda|_{[0, 2]}$ and $\nu = 2 \lambda|_{[1, 3]}$ on $\mathbb{R}$, one can take $P = (-\infty, 1)$: on $[0, 1)$ only $\mu$ has mass, and on $[1, \infty)$ the density of $\nu$ is at least that of $\mu$.

### The library around it

Section 2 of this chapter describes the rest of the file: the set of values of negative sets, `MeasureTheory.SignedMeasure.measureOfNegatives`, the Jordan decomposition `MeasureTheory.SignedMeasure.toJordanDecomposition`, and the total variation. A finite measure becomes a signed measure through `MeasureTheory.Measure.toSignedMeasure`. The restriction `MeasureTheory.VectorMeasure.restrict` and the lemma `MeasureTheory.VectorMeasure.restrict_le_restrict_iff` turn the notation `v ≤[i] w` into an inequality on each measurable subset. The lemma on unions of negative sets is a case of `MeasureTheory.VectorMeasure.restrict_le_restrict_iUnion`.

Common errors of a learner:

- Reading `0 ≤[i] s` as $0 \le s(i)$. It is the inequality on every measurable subset of `i`.
- Expecting a unique Hahn decomposition. Only the Jordan parts are unique, and the sets are unique up to sets on which $s$ vanishes.
- Using the theorem for set functions with infinite values. A `SignedMeasure` in Mathlib has real values. The textbook signed measures that take the value $+\infty$ or $-\infty$ are not covered.

### Exercises

1. (A) Find a Hahn decomposition and the Jordan parts of $s = 2 \delta_0 - 3 \delta_1 + \delta_2$ on $\mathbb{R}$.
2. (A) Show that a measurable subset of a positive set is positive, and that a countable union of positive sets is positive.
3. (B) Let $f$ be integrable for a measure $\mu$ and $s(E) = \int_E f \, d\mu$. Show that $P = \{f \ge 0\}$ and $N = \{f < 0\}$ form a Hahn decomposition, and that $s^+(E) = \int_E f^+ \, d\mu$.
4. (B) Show that $s^+(E) = \sup\{s(F) : F \subseteq E \text{ measurable}\}$ for each measurable $E$.
5. (B) Let $s = \mu - \nu$ with $\mu, \nu$ finite measures and $\mu \perp \nu$. Show that $s^+ = \mu$ and $s^- = \nu$. Hint: a set $S$ with $\mu(S) = 0$ and $\nu(X \setminus S) = 0$ gives a Hahn decomposition.
6. (B) In the lemma on negative subsets, replace the least integer $n_k$ by any choice of a set $E_k \subseteq A_{k - 1}$ with $s(E_k) > 0$. Show by an example on $[0, 1]$ that the set $A \setminus \bigcup_k E_k$ need not be negative.
7. (C) Let $s$ be a signed measure. Show that $\sup_E |s(E)| = \max(s^+(X), s^-(X))$ and that $\sup \sum_k |s(E_k)|$ over finite measurable partitions of $X$ is $s^+(X) + s^-(X)$.

### Notes and history

The decomposition into a positive and a negative set is named after Hahn, and the decomposition of the signed measure into two mutually singular measures is named after Jordan, by analogy with the decomposition of a function of bounded variation into two increasing functions. The proof by a greedy exhaustion with least integers is the proof of most textbooks.

### Reference

<?reference?>
