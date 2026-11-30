---
title: Maximal elements, chain-complete orders and linear extensions
kind: theory
modules:
  - Mathlib.Order.Defs.Unbundled
  - Mathlib.Order.Comparable
  - Mathlib.Order.Minimal
  - Mathlib.Order.BourbakiWitt
  - Mathlib.Order.Extension.Linear
explains:
  E3: [Maximal, ChainCompletePartialOrder.nonempty_fixedPoints_of_inflationary, extend_partialOrder]
  E2: [Maximal.mono, maximal_true, ChainCompletePartialOrder, IncompRel, symm]
  E1: auto
lower:
  ChainCompletePartialOrder: "the hypothesis of ChainCompletePartialOrder.nonempty_fixedPoints_of_inflationary, which is the E3 result of the section; the class only asks for a supremum of each nonempty chain"
  IncompRel: "a two-line predicate, the negation of comparability; it is used by the first lemma of the proof of extend_partialOrder, the E3 result"
  symm: "the elimination rule of a symmetric relation, a one-step lemma; its main use in the section is IncompRel.symm"
families: []
requires: [V01]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Maximal elements, chain-complete orders and linear extensions

### Overview

Zorn's lemma gives a maximal element, and Section 4 of this chapter proved it from the fixed point theorem of Bourbaki and Witt. This section continues that work in three directions. First, it defines a maximal element for a property, the form that Mathlib uses for each existence statement of this kind. Second, it proves the fixed point theorem in the form of Mathlib, for a partial order in which only the nonempty chains need a supremum. Third, it proves the theorem of Szpilrajn: each partial order is contained in a linear order on the same set. The proof is a standard application of Zorn's lemma, and it shows the usual pattern: a maximal object exists, and maximality forces the required property.

### Definitions

Let $\alpha$ be a preorder. A property of the elements of $\alpha$ is a function $P$ from $\alpha$ to the propositions. A subset $S$ gives the property $x \in S$, so each statement about properties is also a statement about subsets.

**Definition (Maximal element for a property).** An element $x \in \alpha$ is *maximal for* $P$ if $P(x)$ holds and, for each $y$ with $P(y)$ and $x \le y$, also $y \le x$. The element is *minimal for* $P$ if it is maximal for $P$ in the dual order.

Section 2 of this chapter gave this notion for a subset. The form with a property is the form of the conclusions of Zorn's lemma in Mathlib: a maximal ideal is maximal for the property "proper ideal", and a basis is maximal for the property "linearly independent". The first properties follow from the definition.

1. In a preorder, $x$ is maximal for $P$ if and only if $P(x)$ holds and no $y$ with $P(y)$ satisfies $x < y$. Indeed, $x < y$ means $x \le y$ and not $y \le x$.
2. In a partial order, $x$ is maximal for $P$ if and only if $P(x)$ holds and each $y$ with $P(y)$ and $x \le y$ is equal to $x$. Indeed, $x \le y$ and $y \le x$ give $x = y$ by antisymmetry.
3. If each $y$ with $Q(y)$ also satisfies $P(y)$, and $x$ is maximal for $P$ with $Q(x)$, then $x$ is maximal for $Q$. A smaller property has fewer competitors.
4. For the property that is always true, $x$ is maximal exactly when $x$ is a maximal element of $\alpha$ itself.

::: mathlib
`Maximal` · `Mathlib.Order.Defs.Unbundled`

The definition is `Maximal P x = P x ∧ ∀ ⦃y⦄, P y → x ≤ y → y ≤ x`, and it needs only `LE α`. A maximal element of a set `s` is `Maximal (· ∈ s) x`. The properties 2, 3 and 4 above are `maximal_iff`, `Maximal.mono` and `maximal_true`, and the dual notion is `Minimal`.

<?decl Maximal?>
:::

**Definition (Chain-complete partial order).** A partial order $X$ is *chain-complete* if each nonempty chain $K \subseteq X$ has a least upper bound $\sup K$ in $X$.

The empty chain is excluded. So a chain-complete order need not have a least element: each nonempty chain of the interval $(0, 1]$ of $\mathbb{R}$ has a supremum in $(0, 1]$, and $(0, 1]$ has no least element. Each complete lattice is chain-complete, and each nonempty bounded set of reals has a supremum, so each closed bounded interval of $\mathbb{R}$ is chain-complete.

**Definition (Linear extension).** Let $r$ be a partial order on a set $\alpha$, seen as a set of pairs. A *linear extension* of $r$ is a linear order $s$ on $\alpha$ with $r \subseteq s$: each pair $(x, y)$ with $x \mathrel{r} y$ also satisfies $x \mathrel{s} y$.

**Definition (Incomparable elements).** Let $r$ be a relation on $\alpha$. Two elements $a, b \in \alpha$ are *incomparable for* $r$ if neither $a \mathrel{r} b$ nor $b \mathrel{r} a$ holds. A relation is linear exactly when no two elements are incomparable for it, so the proof of the theorem of Szpilrajn below works on the incomparable pairs.

::: mathlib
`IncompRel` · `Mathlib.Order.Comparable`

The definition is `IncompRel r a b = ¬ r a b ∧ ¬ r b a`, for an arbitrary relation `r`. For the order of a preorder, `not_le_iff_lt_or_incompRel` says that $b \le a$ fails exactly when $a < b$ or the two elements are incomparable, and `lt_or_eq_or_gt_or_incompRel` gives the four cases of a partial order.

<?decl IncompRel?>
:::

### Theorems and proofs

**Lemma (Symmetry).** Let $r$ be a symmetric relation on $\alpha$. If $a \mathrel{r} b$, then $b \mathrel{r} a$. Also, incomparability is symmetric for an arbitrary relation $s$: if $a$ and $b$ are incomparable for $s$, then $b$ and $a$ are incomparable for $s$.

*Proof.* The first claim is the definition of a symmetric relation. For the second claim, the two conditions "not $a \mathrel{s} b$" and "not $b \mathrel{s} a$" are the same two conditions in the other order. $\square$

The lemma `symm` takes the symmetry of `r` from a class instance and the relation `r` as an implicit argument, so `symm h` turns `h : r a b` into `r b a`; `symm_of r h` is the form with `r` explicit. The second claim is `IncompRel.symm`, and `incompRel_comm` is the equivalence.

**Theorem (Bourbaki and Witt, chain-complete form).** Let $X$ be a nonempty chain-complete partial order and let $g : X \to X$ satisfy $x \le g(x)$ for each $x$. Then $g$ has a fixed point. More precisely, for each $a \in X$ there is a fixed point $s$ of $g$ with $a \le s$.

*Proof.* The idea is to reduce to the form of Section 4 of this chapter, in which the empty chain also has a supremum. Fix $a \in X$ and let $Y = \{y \in X \mid a \le y\}$, with the order of $X$. It is a partial order.

*Step 1: each chain of $Y$ has a least upper bound in $Y$.* For the empty chain, each element of $Y$ is an upper bound, and $a \in Y$ is below each element of $Y$. So $a$ is the least upper bound of the empty chain in $Y$. Let $K \subseteq Y$ be a nonempty chain. It is a nonempty chain of $X$, so it has a least upper bound $s$ in $X$. Choose $k \in K$. Then $a \le k \le s$, so $s \in Y$. The element $s$ is an upper bound of $K$ in $Y$. Each upper bound $u \in Y$ of $K$ is an upper bound in $X$, so $s \le u$. Thus $s$ is the least upper bound of $K$ in $Y$.

*Step 2: $g$ maps $Y$ to $Y$.* Let $y \in Y$. Then $a \le y \le g(y)$, so $g(y) \in Y$. The restriction of $g$ to $Y$ satisfies $y \le g(y)$.

By Steps 1 and 2, the theorem of Bourbaki and Witt of Section 4 of this chapter applies to $Y$ and to the restriction of $g$. It gives $s \in Y$ with $g(s) = s$. Then $a \le s$. Since $X$ is nonempty, an element $a$ exists, and $g$ has a fixed point. $\square$

Each hypothesis is necessary. An empty order is chain-complete, and a map on it has no fixed point. The examples below show that the other two hypotheses are also needed.

::: mathlib
`ChainCompletePartialOrder.nonempty_fixedPoints_of_inflationary` · `Mathlib.Order.BourbakiWitt`

The class `ChainCompletePartialOrder α` gives a supremum `ChainCompletePartialOrder.cSup c` to each nonempty chain `c : NonemptyChain α`. The theorem asks for `[Nonempty α]` and `∀ x, x ≤ f x`, and it concludes `(Function.fixedPoints f).Nonempty`. The Lean proof works in the set of elements above a point, as the proof above does. Each complete lattice is an instance, by `ChainCompletePartialOrder.instOfCompleteLattice`.

<?decl ChainCompletePartialOrder.nonempty_fixedPoints_of_inflationary?>
:::

The proof of the theorem of Szpilrajn has two lemmas. The first lemma makes two incomparable elements comparable. The second lemma bounds a chain of partial orders.

**Lemma (One more comparison).** Let $s$ be a partial order on $\alpha$, and let $a, b \in \alpha$ be incomparable: neither $a \mathrel{s} b$ nor $b \mathrel{s} a$. Define $x \mathrel{s'} y$ if $x \mathrel{s} y$, or $x \mathrel{s} a$ and $b \mathrel{s} y$. Then $s'$ is a partial order, $s \subseteq s'$, and $a \mathrel{s'} b$. In particular $s' \ne s$.

*Proof.* The relation $s'$ contains $s$ by its definition, so it is reflexive. Since $a \mathrel{s} a$ and $b \mathrel{s} b$, the pair $(a, b)$ is in $s'$, and it is not in $s$. Call a pair of $s'$ *old* if it is in $s$ and *new* otherwise. A new pair $(x, y)$ satisfies $x \mathrel{s} a$ and $b \mathrel{s} y$.

The key fact is: no $y$ satisfies both $b \mathrel{s} y$ and $y \mathrel{s} a$, since transitivity would give $b \mathrel{s} a$.

Transitivity. Let $x \mathrel{s'} y$ and $y \mathrel{s'} z$. If both pairs are old, then $x \mathrel{s} z$. If $(x, y)$ is old and $(y, z)$ is new, then $x \mathrel{s} y \mathrel{s} a$ and $b \mathrel{s} z$, so $(x, z)$ is in $s'$. If $(x, y)$ is new and $(y, z)$ is old, then $x \mathrel{s} a$ and $b \mathrel{s} y \mathrel{s} z$, so $(x, z)$ is in $s'$. If both pairs are new, then $b \mathrel{s} y$ and $y \mathrel{s} a$, which the key fact excludes.

Antisymmetry. Let $x \mathrel{s'} y$ and $y \mathrel{s'} x$. If both pairs are old, then $x = y$, since $s$ is antisymmetric. If $(x, y)$ is old and $(y, x)$ is new, then $b \mathrel{s} x \mathrel{s} y \mathrel{s} a$, which the key fact excludes. The case where $(x, y)$ is new and $(y, x)$ is old is the same with $x$ and $y$ exchanged. If both pairs are new, then $b \mathrel{s} y$ and $y \mathrel{s} a$, which the key fact excludes. So $x = y$. $\square$

**Lemma (Unions of chains of partial orders).** Let $\mathcal{C}$ be a nonempty family of partial orders on $\alpha$ that is a chain for $\subseteq$. Then the union $U = \bigcup \mathcal{C}$ is a partial order on $\alpha$.

*Proof.* Choose $s_0 \in \mathcal{C}$. Each pair $(x, x)$ is in $s_0$, so $U$ is reflexive. Let $(x, y) \in s_1$ and $(y, z) \in s_2$ with $s_1, s_2 \in \mathcal{C}$. The family is a chain, so one of the two relations contains the other. Call the larger one $t$. Then $(x, y)$ and $(y, z)$ are in $t$, so $(x, z) \in t \subseteq U$, and $U$ is transitive. The same argument with $z = x$ gives antisymmetry: $(x, y)$ and $(y, x)$ are in one partial order $t$, so $x = y$. $\square$

**Theorem (Szpilrajn).** Each partial order $r$ on a set $\alpha$ has a linear extension.

*Proof.* Let $\mathcal{S}$ be the family of the partial orders $s$ on $\alpha$ with $r \subseteq s$. Each member is a subset of $\alpha \times \alpha$, and $r \in \mathcal{S}$. Let $\mathcal{C} \subseteq \mathcal{S}$ be a nonempty chain. By the second lemma, its union $U$ is a partial order, and $r \subseteq U$ because $\mathcal{C}$ has a member. So $U \in \mathcal{S}$, and $U$ is an upper bound of $\mathcal{C}$. By Zorn's lemma for families of sets, from Section 4 of this chapter, there is a member $s$ of $\mathcal{S}$ that is maximal for inclusion.

Suppose that $s$ is not linear. Then there are $a, b \in \alpha$ with neither $a \mathrel{s} b$ nor $b \mathrel{s} a$. The first lemma gives a partial order $s'$ with $s \subseteq s'$ and $s' \ne s$. Then $r \subseteq s'$, so $s' \in \mathcal{S}$, and this contradicts the maximality of $s$. So any two elements are comparable for $s$, and $s$ is a linear order with $r \subseteq s$. $\square$

::: mathlib
`extend_partialOrder` · `Mathlib.Order.Extension.Linear`

The statement is for a relation `r : α → α → Prop` with `[IsPartialOrder α r]`, and it gives `∃ s, IsLinearOrder α s ∧ r ≤ s`. The order `r ≤ s` on relations is pointwise implication, the inclusion of the text. The Lean proof applies `zorn_le_nonempty₀` to the partial orders that contain `r` and uses the relation $s'$ of the first lemma. For a type with a `PartialOrder`, the type synonym `LinearExtension α` carries the chosen linear order, and `toLinearExtension` is the monotone identity map.

<?decl extend_partialOrder?>
:::

### Examples

**Example (Maximal elements of a property on the integers).** On $\mathbb{Z}$ with the usual order, let $P(n)$ say $n^2 < 50$. Then $P(7)$ holds, since $49 < 50$. Each $m > 7$ has $m^2 \ge 64$, so no $m$ with $P(m)$ satisfies $7 < m$. By property 1, $7$ is maximal for $P$. The order is linear, so $7$ is the only maximal element for $P$, and it is the greatest element of $\{n \mid n^2 < 50\}$. The same property on $\mathbb{R}$ has no maximal element: if $x^2 < 50$ and $x \ge 0$, a number slightly larger than $x$ still has a square below $50$, and if $x < 0$, then $0$ is larger.

**Example (Maximal sets without consecutive integers).** Order the subsets of $\mathbb{Z}$ by inclusion. Let $P(A)$ say that $A$ contains no two consecutive integers. The set $2\mathbb{Z}$ of even integers satisfies $P$. Each odd $n$ has the even neighbour $n - 1$, so $2\mathbb{Z} \cup \{n\}$ fails $P$, and by property 1 the set $2\mathbb{Z}$ is maximal for $P$. The set $3\mathbb{Z}$ also satisfies $P$. If $n = 3k + 1$, then $n - 1 \in 3\mathbb{Z}$, and if $n = 3k + 2$, then $n + 1 \in 3\mathbb{Z}$. So $3\mathbb{Z}$ is maximal for $P$ too. The two maximal sets are incomparable, and the second one is "thinner". A maximal element is not a largest one.

**Example (A fixed point on an interval).** Let $X = [0, 1]$ with the usual order and $g(x) = (x + 1)/2$. Then $g(x) - x = (1 - x)/2 \ge 0$, so $g$ satisfies the hypothesis. Each nonempty subset of $[0, 1]$ has a supremum in $[0, 1]$, so $X$ is chain-complete. The theorem gives a fixed point, and $g(x) = x$ means $x = 1$. The iterates from $0$ are $0, 1/2, 3/4, 7/8, \dots$, and their supremum is the fixed point $1$.

**Counterexample (Chain-completeness is needed).** Let $X = [0, 1)$ with the same map $g(x) = (x + 1)/2$. For $x < 1$, $g(x) - x = (1 - x)/2 > 0$, so $g$ maps $X$ to $X$, satisfies $x \le g(x)$ and has no fixed point. The chain $\{0, 1/2, 3/4, \dots\}$ has no supremum in $X$.

**Counterexample (The map must be inflationary).** Let $X = \{0, 1\}$ with $0 < 1$. Each nonempty chain is finite and has a largest element, so $X$ is chain-complete. The map $g(0) = 1$, $g(1) = 0$ has no fixed point, and $g(1) < 1$.

**Example (Two linear extensions).** Let $\alpha$ be the subsets of $\{1, 2\}$ with inclusion: $\emptyset \subseteq \{1\}, \{2\} \subseteq \{1, 2\}$. The sets $a = \{1\}$ and $b = \{2\}$ are incomparable. The first lemma adds the pairs $(x, y)$ with $x \subseteq \{1\}$ and $\{2\} \subseteq y$, that is $x \in \{\emptyset, \{1\}\}$ and $y \in \{\{2\}, \{1, 2\}\}$. Of these four pairs, only $(\{1\}, \{2\})$ is not already in the order. The result is the linear order $\emptyset < \{1\} < \{2\} < \{1, 2\}$. The choice $a = \{2\}$ and $b = \{1\}$ gives the other linear extension $\emptyset < \{2\} < \{1\} < \{1, 2\}$.

**Example (Divisibility).** Order the divisors $1, 2, 3, 4, 6, 12$ of $12$ by divisibility. If $m \mid n$ for positive integers, then $m \le n$. So the usual order $1 < 2 < 3 < 4 < 6 < 12$ is a linear extension. The order $1 < 3 < 2 < 6 < 4 < 12$ is another one: it puts $3$ before $2$ and $6$ before $4$, and $2 \nmid 3$ and $4 \nmid 6$.

### The library around it

The file `Mathlib.Order.Minimal` has the API of `Maximal` and `Minimal`, and Section 10 of this chapter describes it. The conclusions of the variants of Zorn's lemma have the form `Maximal (· ∈ s) m`, for example `zorn_le_nonempty₀` and `zorn_subset_nonempty`. For finite sets no choice is needed: `Set.Finite.exists_maximal` and `Finset.exists_maximal` give a maximal element of a nonempty finite set.

The class `ChainCompletePartialOrder` extends `PartialOrder`. The structure `NonemptyChain α` bundles a nonempty chain, with the order of inclusion, and `ChainCompletePartialOrder.le_cSup` and `ChainCompletePartialOrder.cSup_le` are the two properties of the supremum. The module `Mathlib.Order.Extension.Well` gives the form of Szpilrajn's theorem for well-founded relations: `WellFounded.exists_well_order_ge` contains a well-founded relation in a well-order.

### Exercises

1. (A) Let $\alpha$ be a preorder. Show that $x$ is maximal for $P$ if and only if $P(x)$ holds and no $y$ with $P(y)$ satisfies $x < y$.
2. (A) Order the positive integers by divisibility. Find the maximal elements for the property "$n \mid 60$ and $n \ne 60$".
3. (B) Show without Zorn's lemma that in a finite partial order each element lies below a maximal element. *Hint:* a strictly increasing sequence in a finite set stops.
4. (B) Let $\mathcal{F}$ be the finite subsets of $\mathbb{N}$ with inclusion, and let $g(F) = F \cup \{\min(\mathbb{N} \setminus F)\}$. Show that $g$ satisfies $F \subseteq g(F)$ and has no fixed point. Which hypothesis of the theorem of Bourbaki and Witt fails?
5. (B) Find all linear extensions of an antichain with $n$ elements, and of the order on the subsets of $\{1, 2\}$.
6. (C) Prove the theorem of Szpilrajn for a finite set without Zorn's lemma. *Hint:* use induction on the number of elements, and remove a maximal element.
7. (C) Let $r$ be a partial order on $\alpha$. Show that $r$ is the intersection of its linear extensions. *Hint:* for incomparable $a$ and $b$, apply the first lemma once with $(a, b)$ and once with $(b, a)$, and extend each result.

### Notes and history

The theorem on linear extensions has the name of Szpilrajn, who later wrote under the name Marczewski. The fixed point theorem has the names of Bourbaki and Witt. In the textbooks it is the standard route from the axiom of choice to Zorn's lemma, and Lang, *Algebra*, Appendix 2, follows it.

### Reference

<?reference?>
