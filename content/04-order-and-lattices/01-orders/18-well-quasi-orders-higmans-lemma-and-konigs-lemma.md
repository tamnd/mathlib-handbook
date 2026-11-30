---
title: Well-quasi-orders, Higman's lemma and Kőnig's lemma
kind: theory
modules:
  - Mathlib.Order.WellQuasiOrder
  - Mathlib.Order.WellFoundedSet
  - Mathlib.Order.KonigLemma
  - Mathlib.Order.OrderIsoNat
explains:
  E3: [WellQuasiOrdered, Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂, exists_seq_covby_of_forall_covby_finite]
  E2: [WellQuasiOrderedLE, Infinite.exists_strictMono_or_strictAnti, exists_orderEmbedding_covby_of_forall_covby_finite, exists_orderEmbedding_covby_of_forall_covby_finite_of_bot]
  E1: auto
lower:
  WellQuasiOrderedLE: "the class form of WellQuasiOrdered for the relation of a preorder, equivalent to it by wellQuasiOrderedLE_def"
  Infinite.exists_strictMono_or_strictAnti: "a consequence of the Ramsey type lemma exists_increasing_or_nonincreasing_subseq for linear orders; its main use is Finite.of_wellFoundedLT_of_wellFoundedGT"
  exists_orderEmbedding_covby_of_forall_covby_finite: "a corollary of exists_seq_covby_of_forall_covby_finite that packages the sequence as an order embedding of the natural numbers"
  exists_orderEmbedding_covby_of_forall_covby_finite_of_bot: "the case of exists_orderEmbedding_covby_of_forall_covby_finite that starts at the bottom element of an infinite order"
families: []
requires: [V01]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Well-quasi-orders, Higman's lemma and Kőnig's lemma

### Overview

A well-founded order has no infinite strictly descending sequence. A well-quasi-order asks more: each infinite sequence has two terms in the right order. This condition is stable under the usual constructions of combinatorics. Finite products of well-quasi-orders are well-quasi-orders, by Dickson's lemma, and the finite words over a well-quasi-ordered alphabet are well-quasi-ordered by the subword order, by Higman's lemma. These two results give the termination of many algorithms, for example the algorithm of Buchberger for Gröbner bases.

The section on well-founded sets gave the API of `Mathlib.Order.WellQuasiOrder` and proved Dickson's lemma. This section gives the definition with its first properties, the full proof of Higman's lemma by the minimal bad sequence argument of Nash-Williams, and the full proof of Kőnig's lemma on infinite chains of covers. It also proves that an infinite linear order contains a strictly monotone or a strictly antitone sequence, with the same kind of argument.

The section needs the well-founded relations of the section on well-founded orders and the covering relation $a \lessdot b$ of the section on covering relations.

### Definitions

In this section a *sequence* in $\alpha$ is a function $f : \mathbb{N} \to \alpha$, and a *subsequence* of $f$ is $f \circ g$ for a strictly increasing $g : \mathbb{N} \to \mathbb{N}$.

**Definition (Well-quasi-order).** A relation $r$ on $\alpha$ is a *well-quasi-order* if for each sequence $f$ in $\alpha$ there are indices $m < n$ with $r(f(m), f(n))$. A pair $m < n$ with this property is *good* for $f$, and a sequence with no good pair is *bad*. A relation $r$ is a well-quasi-order on a set $s \subseteq \alpha$ if each sequence with values in $s$ has a good pair.

::: mathlib
`WellQuasiOrdered` · `Mathlib.Order.WellQuasiOrder`

The definition `WellQuasiOrdered r` is the formula of the text, `∀ f : ℕ → α, ∃ m n, m < n ∧ r (f m) (f n)`, for an arbitrary relation `r`. The relative form is `Set.PartiallyWellOrderedOn s r`, and `Set.partiallyWellOrderedOn_univ_iff` says that the two forms agree for the whole type.

<?decl WellQuasiOrdered?>
:::

The motivation is the comparison with well-founded orders. In a preorder, a strictly descending sequence is bad, and an infinite antichain gives a bad sequence. So a well-quasi-order is well-founded and has no infinite antichain. For a preorder the converse is also true. The definition by sequences is the form that is easy to use in proofs, because a bad sequence is the object that a proof by contradiction builds. The first properties are these.

1. In a preorder, a well-quasi-order has a well-founded strict relation and only finite antichains (`WellQuasiOrdered.wellFounded`, `IsAntichain.finite_of_wellQuasiOrdered`). The section on well-founded sets proves both.
2. If $r$ is a well-quasi-order on $s$ and $t \subseteq s$, then $r$ is a well-quasi-order on $t$, since a sequence in $t$ is a sequence in $s$.
3. If $r(a, b)$ gives $r'(a, b)$, then a well-quasi-order $r$ makes $r'$ a well-quasi-order, since a good pair for $r$ is good for $r'$.
4. Each reflexive relation is a well-quasi-order on a finite set. A sequence in a finite set has $m < n$ with $f(m) = f(n)$, by the pigeonhole principle.
5. A linear order is a well-quasi-order for $\le$ exactly when it is well-founded. If $f$ has no good pair, then $f(n) < f(m)$ for all $m < n$, and $f$ is strictly descending.

**Definition (Well-quasi-ordered type).** A preorder $\alpha$ is *well-quasi-ordered* if its relation $\le$ is a well-quasi-order.

::: mathlib
`WellQuasiOrderedLE` · `Mathlib.Order.WellQuasiOrder`

The class `WellQuasiOrderedLE α` records the property for the relation `≤` of the type, and `wellQuasiOrderedLE_def` unfolds it to `WellQuasiOrdered (· ≤ ·)`. The instances give it for each finite preorder, for each well-founded linear order and for finite products, by `Pi.wellQuasiOrderedLE`.

<?decl WellQuasiOrderedLE?>
:::

**Definition (Embedding of words).** Let $r$ be a relation on $\alpha$. For finite lists $u = (a_1, \dots, a_k)$ and $v = (b_1, \dots, b_l)$ of elements of $\alpha$, write $u \preceq v$ if there are indices $j_1 < j_2 < \cdots < j_k$ in $\{1, \dots, l\}$ with $r(a_i, b_{j_i})$ for each $i$.

So $u \preceq v$ when $v$ has a sublist of the length of $u$ whose entries dominate the entries of $u$ in order. For $\alpha$ a finite alphabet and $r$ the equality, this is the subword order: $abc \preceq xaybzc$. Three facts follow from the definition. The empty list satisfies $() \preceq v$ for each $v$. If $u \preceq v$, then $u \preceq (b) \cdot v$ for each $b$, so in particular a list $v$ satisfies $v \preceq (b) \cdot v$ when $r$ is reflexive. If $r(a, b)$ and $u \preceq v$, then $(a) \cdot u \preceq (b) \cdot v$. Here $(b) \cdot v$ is the list $v$ with $b$ added in front. If $r$ is transitive, so is $\preceq$: compose the two choices of indices. In Mathlib the relation is `List.SublistForall₂ r`, and the three facts are its constructors `List.SublistForall₂.nil`, `List.SublistForall₂.cons_right` and `List.SublistForall₂.cons`.

### Theorems and proofs

#### Monotone subsequences

**Lemma (Monotone subsequence).** Let $r$ be a preorder on $\alpha$ that is a well-quasi-order on $s$, and let $f$ be a sequence in $s$. Then $f$ has a subsequence $f \circ g$ with $r(f(g(i)), f(g(j)))$ for all $i \le j$.

*Proof.* Call an index $n$ *terminal* if no $m > n$ satisfies $r(f(n), f(m))$. The set of terminal indices is finite. Otherwise list them as $t_0 < t_1 < \cdots$. The sequence $k \mapsto f(t_k)$ lies in $s$, so it has a good pair $i < j$, and $r(f(t_i), f(t_j))$ contradicts the terminality of $t_i$. Let $N$ be larger than each terminal index. Put $g(0) = N$, and let $g(k + 1)$ be an index $m > g(k)$ with $r(f(g(k)), f(m))$. It exists because $g(k) \ge N$ is not terminal. Then $g$ is strictly increasing, and transitivity and reflexivity of $r$ give $r(f(g(i)), f(g(j)))$ for $i \le j$. $\square$

This is `WellQuasiOrdered.exists_monotone_subseq`, and its converse is `wellQuasiOrdered_iff_exists_monotone_subseq`. The same idea of terminal indices proves the next result, with no hypothesis of well-quasi-order.

**Proposition (Sequences in an infinite linear order).** An infinite linear order $\alpha$ has a sequence that is strictly increasing or strictly decreasing.

*Proof.* Since $\alpha$ is infinite, it has an injective sequence $f$. Call $n$ a *peak* if $f(m) < f(n)$ for each $m > n$. If the set of peaks is infinite, list it as $t_0 < t_1 < \cdots$. Then $f(t_{k+1}) < f(t_k)$ for each $k$, and $k \mapsto f(t_k)$ is strictly decreasing. Otherwise let $N$ be larger than each peak. Each $n \ge N$ is not a peak, so there is $m > n$ with $f(n) \le f(m)$, and $f(n) < f(m)$ by injectivity. As in the lemma, this gives a strictly increasing subsequence that starts at $N$. $\square$

In Mathlib this is `Infinite.exists_strictMono_or_strictAnti`. The Lean proof applies the Ramsey type lemma `exists_increasing_or_nonincreasing_subseq` to an injective sequence. Its main corollary is `Finite.of_wellFoundedLT_of_wellFoundedGT`: a linear order that is well-founded for $<$ and for $>$ is finite.

#### Higman's lemma

**Theorem (Higman).** Let $r$ be a preorder on $\alpha$ that is a well-quasi-order on $s \subseteq \alpha$. Then the embedding $\preceq$ of words is a well-quasi-order on the set $s^*$ of finite lists with all entries in $s$.

*Proof.* Assume that a bad sequence in $s^*$ exists. Write $|w|$ for the length of a list $w$.

*Step 1: a minimal bad sequence.* Choose $w_0$ of least length among the first terms of bad sequences. When $w_0, \dots, w_{n-1}$ are chosen, choose $w_n$ of least length among the terms at place $n$ of the bad sequences that start with $w_0, \dots, w_{n-1}$. By construction such bad sequences exist at each step. The sequence $(w_n)$ is bad: a pair $i < j$ lies in the bad sequence that the choice of $w_j$ used, and that sequence starts with $w_0, \dots, w_j$. It is also minimal: if a bad sequence starts with $w_0, \dots, w_{n-1}$, then its term at place $n$ has length at least $|w_n|$.

*Step 2: the tails.* No $w_n$ is empty, because the empty list satisfies $() \preceq w_{n+1}$, and the pair $n < n + 1$ would be good. So $w_n = (a_n) \cdot v_n$ with $a_n \in s$ and $v_n \in s^*$. By the lemma on monotone subsequences, applied to $(a_n)$, there is a strictly increasing $g$ with $r(a_{g(i)}, a_{g(j)})$ for all $i \le j$.

*Step 3: a shorter bad sequence.* Let $p = g(0)$, and define
$$u = (w_0, \dots, w_{p-1}, v_{g(0)}, v_{g(1)}, v_{g(2)}, \dots).$$
It starts with $w_0, \dots, w_{p-1}$, and its term at place $p$ is $v_{g(0)}$, with $|v_{g(0)}| < |w_p|$. By minimality, $u$ is not bad, so it has a good pair $i < j$. There are three cases.

1. If $j < p$, then $w_i \preceq w_j$, and $(w_n)$ is not bad.
2. If $i < p \le j$, let $j = p + k$. Then $w_i \preceq v_{g(k)}$, and $v_{g(k)} \preceq w_{g(k)}$ because a tail embeds in the list. By transitivity $w_i \preceq w_{g(k)}$, with $i < p \le g(k)$.
3. If $p \le i$, let $i = p + k$ and $j = p + l$ with $k < l$. Then $v_{g(k)} \preceq v_{g(l)}$ and $r(a_{g(k)}, a_{g(l)})$, so $w_{g(k)} = (a_{g(k)}) \cdot v_{g(k)} \preceq (a_{g(l)}) \cdot v_{g(l)} = w_{g(l)}$, with $g(k) < g(l)$.

Each case gives a good pair for $(w_n)$, which contradicts Step 1. So no bad sequence exists in $s^*$. $\square$

The proof uses each hypothesis. Transitivity of $r$ gives the transitivity of $\preceq$ in case 2 and the monotone subsequence in Step 2, and reflexivity gives $v \preceq (a) \cdot v$. The choice in Step 1 uses the axiom of dependent choice.

::: mathlib
`Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂` · `Mathlib.Order.WellFoundedSet`

The theorem takes `[IsPreorder α r]` and `s.PartiallyWellOrderedOn r`, and it concludes that the set `{l | ∀ x ∈ l, x ∈ s}` of lists is partially well-ordered for `List.SublistForall₂ r`. The minimal bad sequence of Step 1 is `Set.PartiallyWellOrderedOn.exists_min_bad_of_exists_bad`, with the length of a list as the rank function.

<?decl Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂?>
:::

#### Kőnig's lemma

A partial order is *strongly atomic* if for all $a < b$ there is a $c$ with $a \lessdot c \le b$. A rooted tree, ordered by "$u$ lies on the path from the root to $v$", is strongly atomic: the next vertex after $u$ on the path to $v$ covers $u$. Its covers of a vertex are the children of the vertex.

**Theorem (Kőnig).** Let $\alpha$ be a strongly atomic partial order in which each element has finitely many covers. Let $b \in \alpha$ have infinitely many elements above it. Then there is a sequence $f$ with $f(0) = b$ and $f(i) \lessdot f(i + 1)$ for each $i$.

*Proof.* Call $a$ *large* if the set $\{x : a \le x\}$ is infinite. First, each large $a$ has a large cover. Let $C$ be the finite set of covers of $a$. Then
$$\{x : a \le x\} = \{a\} \cup \bigcup_{c \in C} \{x : c \le x\}.$$
The inclusion $\supseteq$ holds because $a \le c$. For $\subseteq$, let $a \le x$ and $x \ne a$. Then $a < x$, and strong atomicity gives $c$ with $a \lessdot c \le x$, so $c \in C$. The left side is infinite, and a finite union of finite sets is finite. So one of the sets $\{x : c \le x\}$ is infinite, and that $c$ is a large cover of $a$.

By the axiom of choice, choose a large cover $\gamma(a)$ for each large $a$. Define $f(0) = b$ and $f(i + 1) = \gamma(f(i))$. By induction on $i$, each $f(i)$ is large, so the definition makes sense, and $f(i) \lessdot f(i + 1)$. $\square$

::: mathlib
`exists_seq_covby_of_forall_covby_finite` · `Mathlib.Order.KonigLemma`

The theorem takes `[IsStronglyAtomic α]`, the hypothesis `∀ a, {x | a ⋖ x}.Finite` and `(Set.Ici b).Infinite`, and it gives `∃ f : ℕ → α, f 0 = b ∧ ∀ i, f i ⋖ f (i + 1)`. The proof in Mathlib follows the proof above.

<?decl exists_seq_covby_of_forall_covby_finite?>
:::

**Corollary (Infinite chains of covers as embeddings).** Under the hypotheses of the theorem, the sequence $f$ is an order embedding of $\mathbb{N}$ into $\alpha$: $m \le n$ if and only if $f(m) \le f(n)$. If $\alpha$ is infinite and has a least element $\bot$, such an $f$ exists with $f(0) = \bot$.

*Proof.* A cover is strict, so $f(i) < f(i + 1)$ for each $i$, and $f$ is strictly monotone by induction on $n - m$ and transitivity (`strictMono_nat_of_lt_succ`). A strictly monotone map from a linear order to a partial order is an order embedding: if $m \le n$ fails, then $n < m$ and $f(n) < f(m)$, so $f(m) \le f(n)$ fails. For the second claim, $\{x : \bot \le x\}$ is all of $\alpha$, an infinite set. $\square$

The two claims are `exists_orderEmbedding_covby_of_forall_covby_finite` and `exists_orderEmbedding_covby_of_forall_covby_finite_of_bot`, with the sequence as `f : ℕ ↪o α`.

### Examples

**Example (The natural numbers and their powers).** The order $(\mathbb{N}, \le)$ is a well-quasi-order. A sequence $f$ has a least value $f(m)$, and then $f(m) \le f(m + 1)$. By Dickson's lemma, $\mathbb{N}^k$ with the product order is a well-quasi-order. So each set $S \subseteq \mathbb{N}^2$ has finitely many minimal elements: for $S = \{(a, b) : ab \ge 6\}$ they are $(1, 6)$, $(2, 3)$, $(3, 2)$ and $(6, 1)$.

**Example (Words over a finite alphabet).** Let $s = \{a, b\}$ with the equality relation, a well-quasi-order on the finite set $s$. By Higman's lemma, each infinite sequence of words in $a$ and $b$ has two words $u_i \preceq u_j$ with $i < j$, where $\preceq$ is the subword order. For the sequence $ab, ba, aab, \dots$, the pair $ab \preceq aab$ is good. An infinite set of words that are pairwise incomparable for the subword order does not exist.

**Counterexample (Divisibility).** The relation $m \mid n$ on the positive integers is well-founded for its strict part, since a proper divisor is smaller. It is not a well-quasi-order: the primes $2, 3, 5, 7, \dots$ form a bad sequence, an infinite antichain.

**Counterexample (The integers).** The order $(\mathbb{Z}, \le)$ has no infinite antichain, but the sequence $0, -1, -2, \dots$ is bad. So both conditions of property 1 are necessary.

**Example (A finitely branching tree).** Let the vertices be the finite lists of $0$ and $1$ that contain no two consecutive $1$, ordered by "is an initial part of". Each vertex has at most two children, and there are infinitely many vertices above the empty list. Kőnig's lemma gives an infinite branch, for example $(), (0), (0, 0), (0, 0, 0), \dots$.

**Counterexample (Infinitely many covers).** Let $\alpha$ have a least element $\bot$ and, for each $n \ge 1$, a chain $c_{n,1} < c_{n,2} < \cdots < c_{n,n}$ above $\bot$, with no other comparisons. Then $\alpha$ is infinite and strongly atomic, but $\bot$ has the infinitely many covers $c_{n,1}$. Each chain of covers from $\bot$ is finite, so the hypothesis on covers is necessary. The order $[0, 1] \cap \mathbb{Q}$ has no covers at all, so it is not strongly atomic, and it has no chain of covers either.

### The library around it

- `WellQuasiOrderedLE`: the class for the relation `≤` of a preorder, with `wellQuasiOrderedLE_def` and `wellQuasiOrdered_le` to pass to `WellQuasiOrdered`.
- `Infinite.exists_strictMono_or_strictAnti`: an infinite linear order has a strictly monotone or a strictly antitone sequence.
- `exists_orderEmbedding_covby_of_forall_covby_finite`: the sequence of Kőnig's lemma as an order embedding `ℕ ↪o α`.
- `exists_orderEmbedding_covby_of_forall_covby_finite_of_bot`: the same for an infinite order with a least element, starting at `⊥`.

The test of a preorder by antichains is `wellQuasiOrderedLE_iff`, and the products are `WellQuasiOrdered.prod` and `Pi.wellQuasiOrderedLE`; the section on well-founded sets describes them. The module `Mathlib.Order.KonigLemma` also has `exists_seq_forall_proj_of_forall_finite`, the form of Kőnig's lemma for an inverse system of nonempty finite sets, and `GradeMinOrder.exists_nat_orderEmbedding_of_forall_covby_finite`, which adds that the grade of $f(i)$ is $i$ in a graded order. The class `IsStronglyAtomic` is in `Mathlib.Order.Atoms`.

### Exercises

1. (A) Show that each reflexive relation on a finite set is a well-quasi-order, and that the relation $<$ on a nonempty set is never one.
2. (A) Find the minimal elements of $\{(a, b) \in \mathbb{N}^2 : a + 2b \ge 5\}$ for the product order.
3. (B) Let $\alpha$ be a well-quasi-ordered preorder and $S \subseteq \alpha$ nonempty. Show that $S$ has a finite subset $F$ such that each element of $S$ lies above an element of $F$. *Hint:* the minimal elements of $S$, up to the relation $a \le b \le a$, form an antichain.
4. (B) Show with Higman's lemma that each set of words over $\{a, b, c\}$ that is closed upwards for the subword order is the set of words above a finite set of words.
5. (B) Prove the corollary of Kőnig's lemma for a rooted tree in which each vertex has finitely many children: an infinite tree has an infinite branch.
6. (C) Show that the finite subsets of $\mathbb{N}$ with inclusion are not well-quasi-ordered. Then let $\alpha$ be a well-quasi-ordered preorder, and order the finite multisets of $\alpha$ by $m \le m'$ if the elements of $m$ can be matched, one to one, with larger elements of $m'$. Show that this is a well-quasi-order. *Hint:* write a multiset as a word and use Higman's lemma.

### Notes and history

The theorem on words has the name of Graham Higman, and the proof by a minimal bad sequence has the name of Crispin Nash-Williams. Dickson's lemma has the name of Leonard Dickson. The infinity lemma has the name of Dénes Kőnig, and it is the base of compactness arguments in logic and in combinatorics. Kruskal's tree theorem extends Higman's lemma from words to finite trees with the same minimal bad sequence argument.

### Reference

<?reference?>
