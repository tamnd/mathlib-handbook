---
title: The uncountability of the reals and the hyperreal numbers
kind: theory
modules:
  - Mathlib.Analysis.Real.Cardinality
  - Mathlib.Analysis.Real.Hyperreal
explains:
  E3: [Cardinal.not_countable_real, Hyperreal]
  E1: auto
families: []
requires: [V02, V13, V31]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The uncountability of the reals and the hyperreal numbers

### Overview

This section treats two facts about the set $\mathbb{R}$ itself. The first fact is that $\mathbb{R}$ is not countable: no sequence $x_0, x_1, x_2, \ldots$ contains every real number. The proof here uses only nested intervals and the monotone convergence theorem of Section 2, so it is a direct consequence of the completeness of $\mathbb{R}$. Section 5 of this chapter gives the stronger statement $\#\mathbb{R} = \mathfrak{c}$ with cardinal arithmetic.

The second fact is a construction. The hyperreal numbers $\mathbb{R}^*$ form an ordered field that contains $\mathbb{R}$ and also an element larger than every real number. They are the classes of real sequences, where two sequences are equal when they agree on a "large" set of indices. The large sets are the sets of a fixed ultrafilter on $\mathbb{N}$. Section 5 lists the lemmas of Mathlib about $\mathbb{R}^*$. This section gives the definition with its motivation, proves the first properties, and computes examples.

### Definitions

An ultrafilter decides which sets of indices are large. Volume 13 treats filters and ultrafilters.

**Definition (Free ultrafilter on $\mathbb{N}$).** A *free ultrafilter* on $\mathbb{N}$ is a family $\mathcal{U}$ of subsets of $\mathbb{N}$ with these properties: $\mathbb{N} \in \mathcal{U}$ and $\emptyset \notin \mathcal{U}$; if $A \in \mathcal{U}$ and $A \subseteq B$, then $B \in \mathcal{U}$; if $A, B \in \mathcal{U}$, then $A \cap B \in \mathcal{U}$; for each $A \subseteq \mathbb{N}$, exactly one of $A$ and $\mathbb{N} \setminus A$ is in $\mathcal{U}$; and each set with a finite complement is in $\mathcal{U}$.

A free ultrafilter exists by Zorn's lemma: extend the filter of the sets with a finite complement to a maximal filter. This result of Volume 13 is outside the subject of this volume, and no explicit free ultrafilter can be written down. Fix one, $\mathcal{U}$. A finite set is never in $\mathcal{U}$, because its complement is in $\mathcal{U}$.

**Definition (Hyperreal numbers).** Two real sequences $f, g : \mathbb{N} \to \mathbb{R}$ are *equivalent*, $f \approx g$, if $\{n : f(n) = g(n)\} \in \mathcal{U}$. The set $\mathbb{R}^*$ of *hyperreal numbers* is the set of the classes $[f]$ of this relation. The operations and the order are defined termwise:
$$[f] + [g] = [f + g], \qquad [f] \cdot [g] = [f g], \qquad [f] < [g] \iff \{n : f(n) < g(n)\} \in \mathcal{U}.$$
A real number $r$ is identified with the class of the constant sequence $(r, r, r, \ldots)$.

The motivation is the old idea of infinitely small and infinitely large quantities. A sequence that tends to $0$ is a model of an infinitely small number, and the ultrafilter turns the set of all sequences into a field. The relation $\approx$ is an equivalence relation: it is reflexive because $\mathbb{N} \in \mathcal{U}$, symmetric by its form, and transitive because $\{f = g\} \cap \{g = h\} \subseteq \{f = h\}$ and $\mathcal{U}$ is closed under intersections and supersets. The operations do not depend on the choice of the sequences: if $f \approx f'$ and $g \approx g'$, then $f + g$ and $f' + g'$ agree on $\{f = f'\} \cap \{g = g'\} \in \mathcal{U}$, and the same argument works for the product and the order.

::: mathlib
`Hyperreal` · `Mathlib.Analysis.Real.Hyperreal`

The definition `Hyperreal := Germ (hyperfilter ℕ : Filter ℕ) ℝ`, the germs of real sequences along the ultrafilter `Filter.hyperfilter ℕ`, with the notation `ℝ*`. Mathlib does not fix the ultrafilter by a hypothesis: `Filter.hyperfilter` is a free ultrafilter chosen once with the axiom of choice, and `Filter.mem_hyperfilter_of_finite_compl` says that it contains each cofinite set. The map `Hyperreal.ofSeq` sends a sequence to its class, and `Hyperreal.ofReal` is the coercion of a real number.

<?decl Hyperreal?>
:::

### Theorems and proofs

**Theorem (The reals are uncountable).** The set $\mathbb{R}$ is not countable.

The idea: given a sequence of reals, build a nested sequence of closed intervals such that the $n$-th interval avoids the $n$-th term. A common point of all the intervals exists by completeness, and it is not a term of the sequence.

*Proof.* A countable nonempty set is the set of values of a sequence. So assume that $\mathbb{R} = \{x_0, x_1, x_2, \ldots\}$, and derive a contradiction.

Put $[a_0, b_0] = [0, 1]$. Let $[a_n, b_n]$ be given with $b_n - a_n = 3^{-n}$. Cut it into three closed intervals of length $3^{-n-1}$. The left and the right thirds are disjoint, so $x_n$ is not in at least one of them. Let $[a_{n+1}, b_{n+1}]$ be such a third. Then
$$a_n \le a_{n+1} \le b_{n+1} \le b_n, \qquad b_{n+1} - a_{n+1} = 3^{-n-1}, \qquad x_n \notin [a_{n+1}, b_{n+1}].$$

The sequence $(a_n)$ is increasing and bounded above by $b_0 = 1$. By the monotone convergence theorem of Section 2, it has a limit $c$, and $c$ is its supremum, so $a_n \le c$ for each $n$. For fixed $m$, $a_n \le b_n \le b_m$ for $n \ge m$, so $c \le b_m$. So $c \in [a_m, b_m]$ for each $m$.

Since $\mathbb{R} = \{x_0, x_1, \ldots\}$, there is $n$ with $c = x_n$. But $c \in [a_{n+1}, b_{n+1}]$ and $x_n \notin [a_{n+1}, b_{n+1}]$. This is a contradiction. $\square$

The completeness of $\mathbb{R}$ is necessary: the same construction in $\mathbb{Q}$ gives intervals whose common point can be irrational, and $\mathbb{Q}$ is countable.

::: mathlib
`Cardinal.not_countable_real` · `Mathlib.Analysis.Real.Cardinality`

The statement `¬(Set.univ : Set ℝ).Countable`. `Set.Countable s` means that `s` injects into `ℕ`, and `Set.countable_iff_exists_surjective` turns this into a surjection from `ℕ` for a nonempty set, as in the first line of the proof. Mathlib proves the theorem from `Cardinal.mk_real` and `Cardinal.aleph0_lt_continuum` through the instance `Cardinal.instUncountableReal`, not by the nested intervals above.

<?decl Cardinal.not_countable_real?>
:::

**Theorem (First properties of $\mathbb{R}^*$).** The set $\mathbb{R}^*$ with the termwise operations and order is a linearly ordered field. The map $r \mapsto [(r, r, \ldots)]$ is an injective ring homomorphism from $\mathbb{R}$ to $\mathbb{R}^*$ that keeps the order. The element $\omega = [(0, 1, 2, 3, \ldots)]$ satisfies $r < \omega$ for each real $r$, so $\mathbb{R}^*$ is not Archimedean.

*Proof.* Each identity of a commutative ring, such as $f(g + h) = fg + fh$, holds for all indices, so it holds in $\mathbb{R}^*$. The class $[0]$ is the zero and $[1]$ is the one, and $[0] \ne [1]$ because $\{n : 0 = 1\} = \emptyset \notin \mathcal{U}$.

Inverses. Let $[f] \ne 0$. Then $Z = \{n : f(n) = 0\} \notin \mathcal{U}$, so its complement $\{n : f(n) \ne 0\}$ is in $\mathcal{U}$. Define $g(n) = 1/f(n)$ for $f(n) \ne 0$ and $g(n) = 0$ otherwise. Then $f(n) g(n) = 1$ on the complement of $Z$, so $[f][g] = 1$.

Order. The relation $<$ is irreflexive and transitive by the same argument with intersections. It is total: for $f$ and $g$, the three sets $\{f < g\}$, $\{f = g\}$ and $\{f > g\}$ cover $\mathbb{N}$ and are disjoint. Exactly one of them is in $\mathcal{U}$: if none is, then the complements of all three are in $\mathcal{U}$, and their intersection is empty. If $[f] < [g]$, then $f + h < g + h$ on the same set, and if also $0 < [h]$, then $fh < gh$ on an intersection of two sets of $\mathcal{U}$. So $\mathbb{R}^*$ is a linearly ordered field.

The embedding. The constant sequences add and multiply as real numbers. If $r < s$, then $r < s$ at every index, so $[r] < [s]$. In particular $r \ne s$ gives $[r] \ne [s]$, and the map is injective.

The element $\omega$. Let $r$ be real, and choose a natural number $N > r$ by the Archimedean property of $\mathbb{R}$. Then $r < n$ for each $n \ge N$. The set $\{n : n \ge N\}$ has a finite complement, so it is in $\mathcal{U}$. So $[r] < \omega$. $\square$

The theorem uses that $\mathcal{U}$ is an ultrafilter, and not only a filter, in one place: the total order. It uses that $\mathcal{U}$ is free in one place: the bound $r < \omega$. With the ultrafilter of the sets that contain $0$, which is not free, $\mathbb{R}^*$ would be $\mathbb{R}$ again.

In Mathlib, the field structure is the instance `Hyperreal.instField`, the order is `Hyperreal.instLinearOrder`, and the bound is `Hyperreal.coe_lt_omega`.

### Examples

**Example (An infinitesimal).** Let $\varepsilon = [(0, 1, \frac12, \frac13, \ldots)]$, the class of $f(n) = 1/n$ with $f(0) = 0$. Then $\varepsilon \cdot \omega = 1$, because $\frac1n \cdot n = 1$ on the cofinite set $\{n \ge 1\}$. Let $r > 0$ be real. Then $0 < \frac1n < r$ for all $n > 1/r$, a cofinite set, so $0 < \varepsilon < r$. So $\varepsilon$ is positive and smaller than each positive real: it is infinitesimal. In Mathlib these are `Hyperreal.epsilon_mul_omega` and `Hyperreal.epsilon_pos`.

**Example (A sequence that does not converge).** Let $s = [((-1)^n)_n] = [(1, -1, 1, -1, \ldots)]$. Then $s^2 = 1$ at every index, so $s^2 = 1$ in $\mathbb{R}^*$, and $s = 1$ or $s = -1$ because $\mathbb{R}^*$ is a field. The set $E$ of even numbers and its complement, the set of odd numbers, are both infinite. Exactly one of them is in $\mathcal{U}$. If $E \in \mathcal{U}$, then $s = 1$; otherwise $s = -1$. The value depends on the ultrafilter. So the hyperreal of a sequence carries less information than the sequence: it chooses one of the limit points, here $1$ or $-1$.

**Example (Different sizes of infinity).** The hyperreal numbers $\omega$, $\omega^2 = [(n^2)]$ and $2^\omega = [(2^n)]$ are all larger than every real. They are ordered: $n < n^2$ for $n \ge 2$ and $n^2 < 2^n$ for $n \ge 5$, both cofinite sets, so $\omega < \omega^2 < 2^\omega$. The quotient $\omega^2 / \omega = \omega$ is again infinite, while $\omega / \omega^2 = \varepsilon$ is infinitesimal.

**Example (A countable set of reals).** The set $\mathbb{Q}$ is countable, so by the theorem $\mathbb{R} \ne \mathbb{Q}$, and an irrational number exists. For a concrete instance of the proof, let $x_0 = \frac12$, $x_1 = \frac13$ and $x_2 = \frac23$. The first step avoids $\frac12$, which is in the middle third, so either outer third works; take $[0, \frac13]$. The second step must avoid $x_1 = \frac13$: the right third $[\frac29, \frac13]$ contains it, so take the left third $[0, \frac19]$. The third step avoids $\frac23$ with either third. The common point $c$ is in $[0, \frac19]$ and differs from the three terms.

### The library around it

Section 5 of this chapter lists the rest of the two modules: the Cantor function, the cardinality $\#\mathbb{R} = \mathfrak{c}$ (`Cardinal.mk_real`), the cardinality of each interval (`Cardinal.mk_Ioo_real` and its seven companions), the coercion lemmas of `Hyperreal`, the order lemma `Hyperreal.ofSeq_lt_ofSeq`, and the standard part `ArchimedeanClass.stdPart`. The general theory of germs along a filter is `Filter.Germ` of Volume 13, and `Filter.hyperfilter` is the free ultrafilter on an infinite type. The type class `Uncountable` holds for `ℝ` by `Cardinal.instUncountableReal`.

Common errors of a learner:

- `Hyperreal` has no parameter for the ultrafilter. Statements that depend on the choice, such as the sign of the class of $((-1)^n)$, cannot be proved in Mathlib.
- `Set.Countable` allows finite sets. The theorem says that $\mathbb{R}$ is neither finite nor countably infinite.

### Exercises

1. (A) Show that the interval $(0, 1)$ is not countable. Hint: $x \mapsto 2x - 1$ maps it onto $(-1, 1)$, and $x \mapsto x / (1 - |x|)$ maps $(-1, 1)$ onto $\mathbb{R}$.
2. (A) Show that $[(n)] - [(n - 1)] = 1$ and that $[(\sqrt{n})]^2 = \omega$ in $\mathbb{R}^*$.
3. (B) Adapt the proof of the uncountability to show that every interval $[a, b]$ with $a < b$ is uncountable, without a bijection with $\mathbb{R}$.
4. (B) Show that the class of the sequence $(\sin n)$ is a hyperreal $x$ with $-1 \le x \le 1$. Show that $x$ is not always a real number: if $x = r$ for a real $r$, then $\{n : \sin n = r\} \in \mathcal{U}$, and this set has at most one element because $\pi$ is irrational.
5. (B) Let $f(n) \to L$ in the usual sense. Show that $[f] - L$ is infinitesimal: $|[f] - L| < r$ for each real $r > 0$.
6. (C) Show that the subset $\mathbb{R}$ of $\mathbb{R}^*$ is bounded above and has no least upper bound in $\mathbb{R}^*$. Deduce that $\mathbb{R}^*$ does not have the least upper bound property. Hint: if $s$ is an upper bound, then $s$ is infinite, and $s - 1$ is also an upper bound.

### Notes and history

Textbooks give the nested interval argument and the diagonal argument for the uncountability of $\mathbb{R}$ the name of Cantor. The hyperreal numbers belong to the nonstandard analysis of Abraham Robinson. The construction by an ultrapower is the standard one in textbooks of nonstandard analysis.

### Reference

<?reference?>
