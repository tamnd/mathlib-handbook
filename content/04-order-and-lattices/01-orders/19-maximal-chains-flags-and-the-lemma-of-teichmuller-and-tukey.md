---
title: Maximal chains, flags and the lemma of Teichmüller and Tukey
kind: theory
modules:
  - Mathlib.Order.CompleteLattice.Chain
  - Mathlib.Order.TeichmullerTukey
  - Mathlib.Order.Preorder.Chain
explains:
  E3: [maxChain_spec, Order.IsOfFiniteCharacter.exists_maximal]
  E2: [Order.IsOfFiniteCharacter, Flag]
  E1: auto
lower:
  Order.IsOfFiniteCharacter: "the hypothesis of the lemma of Teichmüller and Tukey; the theorem Order.IsOfFiniteCharacter.exists_maximal carries the E3 treatment"
  Flag: "the bundled form of IsMaxChain for the order of a type, with Flag.ofIsMaxChain and Flag.maxChain to pass between the two forms"
families: []
requires: [V01]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Maximal chains, flags and the lemma of Teichmüller and Tukey

### Overview

Section 4 proved Zorn's lemma from the fixed point theorem of Bourbaki and Witt. This section proves two other forms of the same principle, in the forms that Mathlib states. The first is the maximality principle of Hausdorff: for each relation $r$ on a type, there is a maximal chain. Mathlib does not only prove that a maximal chain exists. It gives a definite set `maxChain r`, the union of all the chains that a successor step and unions make from the empty set, and it proves that this set is a maximal chain. The proof is the tower argument of the theorem of Bourbaki and Witt.

The second is the lemma of Teichmüller and Tukey. A family of sets has finite character if a set is in the family exactly when each finite subset of it is. Each member of such a family lies in a maximal member. Many families in algebra have finite character, for example the linearly independent sets of a vector space, and for them the lemma is a quick form of Zorn's lemma. The last part treats flags, the maximal chains of an order as a bundled structure.

### Definitions

Recall from Section 4 that a set $s \subseteq \alpha$ is a chain for a relation $r$ if $r(x, y)$ or $r(y, x)$ for any two distinct elements $x, y \in s$, and that a chain is maximal if no chain strictly contains it. The relation $r$ need not be an order. In this section a chain is a chain for $r$, and a family of chains is ordered by inclusion.

**Definition (Successor chain).** Let $r$ be a relation on $\alpha$ and let $s \subseteq \alpha$. If $s$ is a chain and there is a chain $t$ with $s \subsetneq t$, let $S(s)$ be one such chain $t$, chosen once for all by the axiom of choice. Otherwise let $S(s) = s$.

In Mathlib this is `SuccChain r s`. The definition uses the axiom of choice, so it does not say which chain $t$ it takes. A chain $t$ with $s \subsetneq t$ is a super chain of $s$, `SuperChain r s t`.

**Definition (Chain closure).** The chain closure of $r$ is the smallest family $\mathcal{C}$ of subsets of $\alpha$ with these two properties: if $s \in \mathcal{C}$, then $S(s) \in \mathcal{C}$; and if each member of a family $\mathcal{K}$ is in $\mathcal{C}$, then $\bigcup \mathcal{K} \in \mathcal{C}$. The maximal chain of $r$ is the union $m(r) = \bigcup \mathcal{C}$.

The empty family gives $\emptyset = \bigcup \emptyset \in \mathcal{C}$. So the closure starts with the empty chain, adds one step with $S$, and passes to unions at the limit steps. In Mathlib the closure is the inductive predicate `ChainClosure r`, with the two constructors `ChainClosure.succ` and `ChainClosure.union`, and the union is `maxChain r`. The name says what the theorem below proves: the set `maxChain r` is a maximal chain.

**Definition (Family of finite character).** A family $F$ of subsets of $\alpha$ has finite character if, for each $x \subseteq \alpha$, $x \in F$ exactly when each finite subset $y \subseteq x$ is in $F$.

In Mathlib this is `Order.IsOfFiniteCharacter F`, with `F : Set (Set α)`, defined as `∀ x, x ∈ F ↔ ∀ y ⊆ x, y.Finite → y ∈ F`. Two first properties follow at once from the definition. A family of finite character is closed under subsets: if $x \in F$ and $z \subseteq x$, then each finite subset of $z$ is a finite subset of $x$, so it is in $F$, and $z \in F$. A nonempty family of finite character contains $\emptyset$, as a subset of any member.

**Definition (Flag).** Let $\alpha$ be a type with a relation $\le$. A flag of $\alpha$ is a maximal chain of $\alpha$ for $\le$.

::: mathlib
`Flag` · `Mathlib.Order.Preorder.Chain`

The structure `Flag α` has the fields `Flag.carrier`, the set, `Flag.Chain'`, the proof that it is a chain, and `Flag.max_chain'`, the proof that each chain that contains it is equal to it. A flag is a `SetLike`, so `a ∈ s` and `↑s` make sense, and `Flag.ofIsMaxChain` and `Flag.maxChain` pass between `Flag α` and a set with `IsMaxChain (· ≤ ·)`.

<?decl Flag?>
:::

Flags are the objects of combinatorics on which a group of order automorphisms acts. In the subsets of $\{1, \dots, n\}$ ordered by $\subseteq$, a flag is a sequence $\emptyset \subsetneq x_1 \subsetneq \cdots \subsetneq x_n = \{1, \dots, n\}$ in which $x_k$ has $k$ elements, and the flags correspond to the orders in which the elements $1, \dots, n$ can be added.

### Theorems and proofs

**Lemma (Unions of chains of chains).** Let $\mathcal{K}$ be a family of chains for $r$, and assume that any two members of $\mathcal{K}$ are comparable under inclusion. Then $\bigcup \mathcal{K}$ is a chain.

*Proof.* Let $x \ne y$ be in $\bigcup \mathcal{K}$, with $x \in s$ and $y \in t$ for $s, t \in \mathcal{K}$. By hypothesis $s \subseteq t$ or $t \subseteq s$. In the first case $x$ and $y$ are both in the chain $t$, and in the second case both are in the chain $s$. So $r(x, y)$ or $r(y, x)$. $\square$

**Lemma (Successor step).** For each $s \subseteq \alpha$, $s \subseteq S(s)$. If $s$ is a chain, then $S(s)$ is a chain. If $s$ is a chain that is not maximal, then $S(s)$ is a chain with $s \subsetneq S(s)$.

*Proof.* If $s$ is a chain and a chain $t$ with $s \subsetneq t$ exists, then $S(s)$ is such a chain $t$, and the three claims hold. Otherwise $S(s) = s$. Then $s \subseteq S(s)$, and $S(s)$ is a chain if $s$ is one. If $s$ is a chain that is not maximal, some chain strictly contains $s$, so the first case applies. $\square$

In Mathlib the three claims are `subset_succChain`, `IsChain.succ` and `IsChain.superChain_succChain`.

**Theorem (Maximality principle of Hausdorff).** Let $r$ be a relation on $\alpha$. Then the set $m(r)$ is a maximal chain for $r$. In particular, each relation has a maximal chain.

::: mathlib
`maxChain_spec` · `Mathlib.Order.CompleteLattice.Chain`

The statement is `IsMaxChain r (maxChain r)`, for any relation `r : α → α → Prop`, with no order class on `α`. The proof in Mathlib follows the steps below: `ChainClosure.isChain` and `ChainClosure.total` say that the members of the closure are chains and are comparable, and `ChainClosure.succ_fixpoint_iff` says that `maxChain r` is the only member of the closure fixed by `SuccChain r`.

<?decl maxChain_spec?>
:::

*Proof.* Let $X$ be the set of chains for $r$, ordered by inclusion. It is a partial order. By the lemma on unions, each chain $\mathcal{K}$ of $X$ has a least upper bound in $X$, the union $\bigcup \mathcal{K}$, and the empty chain of $X$ has the least upper bound $\emptyset$. Let $g = S$. By the lemma on the successor step, $g$ maps $X$ to $X$ and $s \subseteq g(s)$ for each $s \in X$. So $X$ and $g$ satisfy the hypotheses of the theorem of Bourbaki and Witt in Section 4.

*Step 1.* Let $M$ be the intersection of all towers of $X$ for $g$, as in Step 1 of that proof. Steps 1 to 3 of that proof show that $M$ is a tower and that $M$ is a chain of $X$: any two members of $M$ are comparable under inclusion.

*Step 2.* The claim is that $M = \mathcal{C}$. First, $\mathcal{C} \subseteq M$. Let $\mathcal{C}' = \mathcal{C} \cap M$. It is closed under $S$, since $\mathcal{C}$ and $M$ are. Let $\mathcal{K} \subseteq \mathcal{C}'$. Since $M$ is a chain of $X$, the family $\mathcal{K}$ is a chain of $X$, so $\bigcup \mathcal{K} \in M$ because $M$ is a tower, and $\bigcup \mathcal{K} \in \mathcal{C}$ by the second rule. So $\mathcal{C}'$ is closed under the two rules, and $\mathcal{C} \subseteq \mathcal{C}'$ because $\mathcal{C}$ is the smallest such family. Thus $\mathcal{C} \subseteq M$. Conversely, $\mathcal{C} \subseteq M \subseteq X$, so each member of $\mathcal{C}$ is a chain. Then $\mathcal{C}$ contains $\emptyset$, is closed under $g$, and contains the union of each chain of $X$ contained in it. So $\mathcal{C}$ is a tower, and $M \subseteq \mathcal{C}$. Thus $M = \mathcal{C}$.

*Step 3.* By Step 2, $\mathcal{C}$ is a chain of $X$, so $m(r) = \bigcup \mathcal{C}$ is a chain by the lemma on unions, and $m(r) \in \mathcal{C}$ by the second rule. Then $S(m(r)) \in \mathcal{C}$ by the first rule, so $S(m(r)) \subseteq m(r)$. With the lemma on the successor step, $S(m(r)) = m(r)$.

*Step 4.* Suppose that $m(r)$ is not a maximal chain. By the lemma on the successor step, $m(r) \subsetneq S(m(r))$. This contradicts Step 3. So $m(r)$ is a maximal chain. $\square$

The proof uses the axiom of choice only once, in the definition of $S$. After this choice, no more choices are needed: the closure $\mathcal{C}$ and its union are defined from $S$ alone. A different choice in $S$ can give a different maximal chain, as an example below shows.

**Theorem (Lemma of Teichmüller and Tukey).** Let $F$ be a family of subsets of $\alpha$ of finite character, and let $x \in F$. Then there is a maximal member $m$ of $F$ with $x \subseteq m$.

::: mathlib
`Order.IsOfFiniteCharacter.exists_maximal` · `Mathlib.Order.TeichmullerTukey`

From `hF : Order.IsOfFiniteCharacter F` and `xF : x ∈ F`, the term `hF.exists_maximal xF` gives `∃ m, x ⊆ m ∧ Maximal (· ∈ F) m`. The proof is an application of `zorn_subset_nonempty`, with the union of a chain as its upper bound.

<?decl Order.IsOfFiniteCharacter.exists_maximal?>
:::

*Proof.* The plan is to apply Zorn's lemma for families of sets, from Section 4. Let $\mathcal{K} \subseteq F$ be a nonempty chain for inclusion, and let $U = \bigcup \mathcal{K}$. The claim is that $U \in F$. By finite character, it is sufficient to show that each finite subset $y \subseteq U$ is in $F$. Write $y = \{y_1, \dots, y_n\}$, with $y_i \in k_i$ for some $k_i \in \mathcal{K}$. If $n = 0$, then $y = \emptyset$, which is a subset of a member of the nonempty family $\mathcal{K}$. If $n \ge 1$, the sets $k_1, \dots, k_n$ are comparable under inclusion, so one of them, say $k$, contains all the others, and $y \subseteq k$. In both cases $y$ is a finite subset of a member $k$ of $F$, so $y \in F$ by finite character. Thus $U \in F$, and $U$ is an upper bound of $\mathcal{K}$ in $F$. Zorn's lemma for families of sets now gives a maximal $m \in F$ with $x \subseteq m$. $\square$

**Corollary (Each chain lies in a maximal chain).** Let $r$ be a relation on $\alpha$ and let $c$ be a chain for $r$. Then there is a maximal chain $m$ with $c \subseteq m$.

*Proof.* The family $F$ of chains for $r$ has finite character. Indeed, a subset of a chain is a chain. Conversely, if each finite subset of $x$ is a chain, then for distinct $a, b \in x$ the set $\{a, b\}$ is a chain, so $r(a, b)$ or $r(b, a)$, and $x$ is a chain. The lemma of Teichmüller and Tukey with $c \in F$ gives a maximal member $m$ of $F$ with $c \subseteq m$, and a maximal member of $F$ is a maximal chain. $\square$

In Mathlib this is `IsChain.exists_maxChain`, and `maximal_isChain_iff` identifies `Maximal (IsChain r) s` with `IsMaxChain r s`. The maximality principle above is the case $c = \emptyset$, with a definite chain.

**Proposition (Flags through given elements).** Let $\alpha$ be a preorder. Each $a \in \alpha$ lies in a flag. If $a \le b$, then some flag contains both $a$ and $b$. If $\alpha$ has a least element $\bot$, then each flag contains $\bot$, and the dual holds for a greatest element $\top$.

*Proof.* The sets $\{a\}$ and, for $a \le b$, $\{a, b\}$ are chains, so the corollary gives flags that contain them. Let $s$ be a flag and assume that $\alpha$ has a least element $\bot$. Then $\bot \le x$ for each $x \in s$, so $s \cup \{\bot\}$ is a chain that contains $s$. By maximality it is equal to $s$, and $\bot \in s$. The case of $\top$ is dual. $\square$

In Mathlib these are `Flag.exists_mem`, `Flag.exists_mem_mem`, `Flag.bot_mem` and `Flag.top_mem`. With the last two, a flag of a bounded order is itself a bounded order, by `Flag.instBoundedOrderSubtypeMem`.

### Examples

**Example (The flags of the divisors of 12).** Order the divisors of $12$ by divisibility. A flag starts at $1$ and ends at $12$, by the proposition on flags, and each step goes up by one prime factor, since otherwise a divisor between the two steps could be added. So the flags are $\{1, 2, 4, 12\}$, $\{1, 2, 6, 12\}$ and $\{1, 3, 6, 12\}$. There are three flags, one for each order of the prime factors $2, 2, 3$ of $12$ up to the exchange of the two factors $2$.

**Example (A linear order has one flag).** In a linear order the whole type is a chain, so it is the only maximal chain. In Mathlib, `Flag.instUnique` gives `Unique (Flag α)` for a `LinearOrder`. In the opposite case of an antichain, for example the relation $=$ on a set, two distinct elements are never comparable, the chains are the sets with at most one element, and the flags are the sets $\{a\}$.

**Example (The chain $m(r)$ depends on the choice).** Let $\alpha = \{0, 1\}$ and let $r(x, y)$ mean $x = y$. The chains are $\emptyset$, $\{0\}$ and $\{1\}$, and both $\{0\}$ and $\{1\}$ are maximal. The chain closure is $\{\emptyset, S(\emptyset)\}$, and $m(r) = S(\emptyset)$, which is $\{0\}$ or $\{1\}$ according to the choice in $S$. So the theorem of Hausdorff gives a definite maximal chain, but no rule tells which one.

**Example (Linearly independent sets).** Let $V$ be a vector space over a field $K$. A set $x \subseteq V$ is linearly independent exactly when each finite subset of $x$ is linearly independent, because a linear relation involves only finitely many vectors. So the linearly independent sets form a family of finite character. The lemma of Teichmüller and Tukey gives, for each independent set $x$, a maximal independent set $m \supseteq x$, and a maximal independent set spans $V$. This is the existence of a basis of Section 4, without a separate check on chains. In Mathlib the form for a set is `exists_linearIndependent`.

**Example (Sets with at most $k$ elements).** For $k \in \mathbb{N}$, the family $F_k$ of subsets of $\alpha$ with at most $k$ elements has finite character. A set with more than $k$ elements has a finite subset with $k + 1$ elements, which is not in $F_k$. For an infinite $\alpha$, the maximal members of $F_k$ are the sets with exactly $k$ elements.

**Example (Two families that do not have finite character).** The family of finite subsets of $\mathbb{N}$ does not have finite character: each finite subset of $\mathbb{N}$ is in it, but $\mathbb{N}$ is not. It also has no maximal member, since a finite set $x$ is strictly contained in $x \cup \{n\}$ for $n \notin x$. The family of ideals of $\mathbb{Z}$ is not closed under subsets, since $\{2\} \subseteq 2\mathbb{Z}$ is not an ideal, so it does not have finite character either.

### The library around it

- `SuccChain`: the successor step, and `succChain_spec` says that it is a super chain when one exists.
- `SuperChain`: `SuperChain r s t` says that `t` is a chain with `s ⊂ t`, and `IsMaxChain.not_superChain` says that a maximal chain has none.
- `ChainClosure`: the closure, with `chainClosure_empty` and `chainClosure_maxChain` for its two first members.
- `ChainClosure.total`: two members of the closure are comparable under inclusion.
- `ChainClosure.isChain`: each member of the closure is a chain.
- `ChainClosure.succ_fixpoint_iff`: a member of the closure is fixed by `SuccChain r` exactly when it is `maxChain r`.
- `IsChain.exists_maxChain`: each chain lies in a maximal chain, in `Mathlib.Order.Zorn`.
- `IsMaxChain.symm`: a maximal chain for `r` is a maximal chain for `flip r`.
- `Flag.chain_le` and `Flag.chain_lt`: a flag is a chain for `≤` and, in a partial order, for `<`.
- `Flag.le_or_le` and `Flag.mem_iff_forall_le_or_ge`: two elements of a flag are comparable, and an element is in a flag exactly when it is comparable with each element of the flag.
- `Flag.map`: an order isomorphism `α ≃o β` moves the flags of `α` to the flags of `β`.
- `Flag.grade_coe`: a flag of a graded order is graded by the same grade, as in Section 16 of this chapter.

### Exercises

1. (A) List the flags of the subsets of $\{1, 2, 3\}$ ordered by $\subseteq$, and check that there are six.
2. (A) Find the flags of the divisors of $p^2 q$, for distinct primes $p$ and $q$, ordered by divisibility. *Hint:* a flag records the order in which the three prime factors are added.
3. (B) Let $E$ be a symmetric relation on $\alpha$. Call $x \subseteq \alpha$ independent if no two elements of $x$ are related by $E$. Show that the independent sets form a family of finite character, and deduce that each independent set lies in a maximal independent set.
4. (B) Show that a family $F$ of subsets of a finite set $\alpha$ has finite character exactly when it is closed under subsets.
5. (B) Let $F$ have finite character. Show that the union of a nonempty chain of members of $F$ is in $F$, without the axiom of choice, and explain where the proof of the lemma of Teichmüller and Tukey uses choice.
6. (C) Prove Zorn's lemma from the lemma of Teichmüller and Tukey. *Hint:* for a partial order $P$ in which each chain has an upper bound, apply the lemma to the chains of $P$, and show that an upper bound of a maximal chain is a maximal element of $P$.

### Notes and history

The maximality principle of Hausdorff, the lemma of Teichmüller and Tukey, Zorn's lemma and the well-ordering theorem are equivalent to the axiom of choice over the other axioms of set theory. Exercise 6 gives one step of this circle. The proof above of the principle of Hausdorff is the tower proof of the theorem of Bourbaki and Witt applied to the chains, and it follows the structure of `Mathlib.Order.CompleteLattice.Chain`. The lemma of Teichmüller and Tukey is a form of Zorn's lemma that is common in logic: a set of formulas is consistent exactly when each finite subset is, so a consistent set lies in a maximal consistent set, and the proof of the compactness theorem starts with this step.

### Reference

<?reference?>
