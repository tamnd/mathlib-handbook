---
title: The simplicity of the alternating groups
kind: theory
modules:
  - Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
  - Mathlib.GroupTheory.SpecificGroups.Alternating
explains:
  E3: [alternatingGroup.isSimpleGroup]
  E2: [Equiv.Perm.alternatingGroup_le_of_normal, Equiv.Perm.alternatingGroup_le_of_index_le_two]
  E1: auto
lower:
  Equiv.Perm.alternatingGroup_le_of_normal: "a corollary of alternatingGroup.isSimpleGroup for the normal subgroups of the symmetric group"
  Equiv.Perm.alternatingGroup_le_of_index_le_two: "a consequence of Equiv.Perm.closure_three_cycles_eq_alternating: a subgroup of index 2 contains the squares, so it contains the 3-cycles"
families: []
requires: [V05.C03, V05.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The simplicity of the alternating groups

### Overview

A simple group has no normal subgroups except $1$ and itself. So it has no quotients except $1$ and itself, and it cannot be built from smaller groups by an extension. The finite simple groups are the atoms of finite group theory. The commutative ones are the cyclic groups of prime order. The alternating groups $A_n$ for $n \ge 5$ are the first infinite family of simple groups that are not commutative, and $A_5$, of order $60$, is the smallest simple group that is not commutative.

This section proves that $A_n$ is simple for $n \ge 5$. The proof is the classical one, and it has three steps. First, the $3$-cycles generate $A_n$: Section 2 of this chapter proves this. Second, for $n \ge 5$ all the $3$-cycles are conjugate in $A_n$. Third, each normal subgroup $N \ne 1$ of $A_n$ contains a $3$-cycle. Then $N$ contains all the $3$-cycles, by the second step, and so $N = A_n$, by the first step. The third step is a computation with commutators. It uses the hypothesis $n \ge 5$ in one case, and the Klein four-group in $A_4$ shows that this case is real.

The section uses normal subgroups from Chapter 5 and the conjugation of cycles from Section 2. Mathlib proves the same theorem in another way, with the Iwasawa criterion of Chapter 6. Section 4 describes that proof.

### Definitions

**Definition (Simple group).** A group $G$ is simple if $G \ne 1$ and the only normal subgroups of $G$ are $1$ and $G$.

The condition $G \ne 1$ excludes the trivial group, as the convention for prime numbers excludes $1$. A group of prime order $p$ is simple, because a subgroup has order $1$ or $p$ by Lagrange's theorem. A commutative simple group has prime order: each subgroup of a commutative group is normal, and a commutative group with no proper nontrivial subgroups is cyclic of prime order.

::: mathlib
`IsSimpleGroup` · `Mathlib.GroupTheory.Subgroup.Simple`

The class `IsSimpleGroup G` extends `Nontrivial G` and asks that each normal subgroup is `⊥` or `⊤`. So the trivial group is not simple, as in the definition. For a commutative group, `IsSimpleGroup.prime_card` gives the prime order.

<?decl IsSimpleGroup?>
:::

**Definition ($3$-cycle).** A $3$-cycle is a permutation $(a\,b\,c)$ with $a, b, c$ distinct. It sends $a \mapsto b \mapsto c \mapsto a$ and fixes the other points. It is even, since $(a\,b\,c) = (a\,c)(a\,b)$, and its inverse $(a\,c\,b)$ and its square $(a\,c\,b)$ are $3$-cycles too.

::: mathlib
`Equiv.Perm.IsThreeCycle` · `Mathlib.GroupTheory.Perm.Cycle.Type`

The predicate `σ.IsThreeCycle`, defined as `σ.cycleType = {3}`. The lemmas `Equiv.Perm.IsThreeCycle.mem_alternatingGroup`, `Equiv.Perm.IsThreeCycle.inv` and `Equiv.Perm.IsThreeCycle.orderOf` give the first properties.

<?decl Equiv.Perm.IsThreeCycle?>
:::

### Theorems and proofs

**Lemma (Conjugacy of $3$-cycles in $A_n$).** Let $n \ge 5$. Any two $3$-cycles in $S_n$ are conjugate by an element of $A_n$.

*Proof.* Let $c = (a\,b\,c_0)$ and $c'$ be two $3$-cycles. They have the same cycle type, so there is $\tau \in S_n$ with $\tau c \tau^{-1} = c'$, by the theorem on conjugacy in $S_n$ of Section 2. If $\tau$ is even, the proof is complete. Let $\tau$ be odd. Since $n \ge 5$, there are two points $d, e$ outside $\{a, b, c_0\}$. The transposition $(d\,e)$ is disjoint from $c$, so it commutes with $c$. Put $\tau' = \tau (d\,e)$. Then $\tau'$ is even, and
$$\tau' c \tau'^{-1} = \tau (d\,e) c (d\,e) \tau^{-1} = \tau c \tau^{-1} = c'. \qquad \square$$

The hypothesis $n \ge 5$ is needed. In $A_4$ the $3$-cycles $(1\,2\,3)$ and $(1\,3\,2)$ are not conjugate, by the counterexample of Section 2: there only one point lies outside $\{1, 2, 3\}$, so no transposition is disjoint from the cycle.

::: mathlib
`alternatingGroup.isThreeCycle_isConj` · `Mathlib.GroupTheory.SpecificGroups.Alternating`

The lemma for `5 ≤ Nat.card α` and two elements `σ τ` of `alternatingGroup α` whose values are $3$-cycles: `IsConj σ τ` in the subgroup. The general form `alternatingGroup.isConj_of` asks that the support of `σ` leaves at least two points free, which is the condition that the proof uses.

<?decl alternatingGroup.isThreeCycle_isConj?>
:::

**Lemma (Normal subgroups contain a $3$-cycle).** Let $n \ge 5$ and let $N$ be a normal subgroup of $A_n$ with $N \ne 1$. Then $N$ contains a $3$-cycle.

The idea of the proof is this. For $\sigma \in N$ and $\delta \in A_n$, the commutator $\sigma^{-1} \delta \sigma \delta^{-1}$ is in $N$, because it is the product of $\sigma^{-1} \in N$ and the conjugate $\delta \sigma \delta^{-1} \in N$. If $\delta$ is a $3$-cycle, then $\sigma^{-1} \delta \sigma$ is a $3$-cycle too, and the commutator is the product of two $3$-cycles. So it moves at most $6$ points, and a good choice of $\delta$ makes it a $3$-cycle.

*Proof.* Let $\sigma \in N$ with $\sigma \ne e$. Write $\sigma$ as a product of disjoint cycles. For a $3$-cycle $\delta = (x\,y\,z)$, the conjugation of a cycle in Section 2 gives
$$\sigma^{-1} \delta \sigma = (\sigma^{-1}(x)\,\sigma^{-1}(y)\,\sigma^{-1}(z)).$$
There are four cases. They cover all $\sigma \ne e$ in $A_n$: either a cycle has length at least $4$, or all cycles have length $2$ or $3$, and then there are at least two $3$-cycles, exactly one, or none.

Case 1: $\sigma$ has a cycle $(a_1\,a_2\,\cdots\,a_k)$ with $k \ge 4$. Let $\delta = (a_1\,a_2\,a_3)$. Then $\sigma^{-1}(a_1) = a_k$, $\sigma^{-1}(a_2) = a_1$ and $\sigma^{-1}(a_3) = a_2$, so $\sigma^{-1} \delta \sigma = (a_k\,a_1\,a_2)$. The element
$$\sigma^{-1} \delta \sigma \delta^{-1} = (a_k\,a_1\,a_2)(a_3\,a_2\,a_1)$$
is in $N$. Compute it from the right. The point $a_1$ goes to $a_3$ and then stays. The point $a_3$ goes to $a_2$ and then to $a_k$. The point $a_k$ stays and then goes to $a_1$. The point $a_2$ goes to $a_1$ and then back to $a_2$. All other points are fixed. So the element is the $3$-cycle $(a_1\,a_3\,a_k)$. Here $a_k \notin \{a_1, a_2, a_3\}$ because $k \ge 4$.

Case 2: all the cycles of $\sigma$ have length at most $3$, and two of them are $3$-cycles $(a_1\,a_2\,a_3)$ and $(a_4\,a_5\,a_6)$. Let $\delta = (a_1\,a_2\,a_4)$. Then $\sigma^{-1} \delta \sigma = (a_3\,a_1\,a_6)$, and the same computation as in Case 1 gives
$$\sigma^{-1} \delta \sigma \delta^{-1} = (a_3\,a_1\,a_6)(a_4\,a_2\,a_1) = (a_1\,a_4\,a_2\,a_6\,a_3).$$
This is a $5$-cycle in $N$. Case 1 applies to it, with $k = 5$, and gives a $3$-cycle in $N$.

Case 3: the cycles of $\sigma$ are one $3$-cycle $(a_1\,a_2\,a_3)$ and some transpositions. Write $\sigma = (a_1\,a_2\,a_3) \rho$, where $\rho$ is the product of the transpositions. The factors are disjoint, so they commute, and $\rho^2 = e$. Then $\sigma^2 = (a_1\,a_2\,a_3)^2 \rho^2 = (a_1\,a_3\,a_2)$, a $3$-cycle in $N$. This case contains the case where $\sigma$ is a $3$-cycle.

Case 4: $\sigma$ is a product of disjoint transpositions. Their number is even, since $\sigma$ is even, and it is not zero, since $\sigma \ne e$. So $\sigma = (a_1\,a_2)(a_3\,a_4) \rho$ with $\rho$ a product of transpositions disjoint from $a_1, \ldots, a_4$. Let $\delta = (a_1\,a_2\,a_3)$. Since $\sigma^{-1} = \sigma$, the conjugate is $\sigma^{-1} \delta \sigma = (a_2\,a_1\,a_4)$, and
$$\pi = \sigma^{-1} \delta \sigma \delta^{-1} = (a_2\,a_1\,a_4)(a_3\,a_2\,a_1) = (a_1\,a_3)(a_2\,a_4)$$
is in $N$. Now use $n \ge 5$: choose a point $a_5 \notin \{a_1, a_2, a_3, a_4\}$ and let $\varepsilon = (a_1\,a_3\,a_5)$. Then $\varepsilon \pi \varepsilon^{-1} = (a_3\,a_5)(a_2\,a_4)$, by the conjugation of cycles. So $N$ contains
$$\pi \cdot \varepsilon \pi \varepsilon^{-1} = (a_1\,a_3)(a_2\,a_4)(a_3\,a_5)(a_2\,a_4) = (a_1\,a_3)(a_3\,a_5) = (a_1\,a_3\,a_5),$$
where the factor $(a_2\,a_4)$ commutes with the others and has square $e$. This is a $3$-cycle. $\square$

**Theorem (Simplicity of $A_n$).** For $n \ge 5$, the alternating group $A_n$ is simple.

*Proof.* The group $A_n$ is not trivial, since it contains $(1\,2\,3)$. Let $N$ be a normal subgroup of $A_n$ with $N \ne 1$. By the second lemma, $N$ contains a $3$-cycle $c$. Let $c'$ be another $3$-cycle. By the first lemma, $c' = \tau c \tau^{-1}$ for some $\tau \in A_n$. Since $N$ is normal in $A_n$, $c' \in N$. So $N$ contains all the $3$-cycles. The $3$-cycles generate $A_n$, by the theorem on $3$-cycles in Section 2 of this chapter. So $N = A_n$. $\square$

::: mathlib
`alternatingGroup.isSimpleGroup` · `Mathlib.GroupTheory.SpecificGroups.Alternating.Simple`

The theorem `5 ≤ Nat.card α → IsSimpleGroup (alternatingGroup α)` for a finite type `α` with decidable equality. The statement does not cover $A_3$, which is simple too, since it has order $3$. The proof in Mathlib does not use the computation of the second lemma. It uses the Iwasawa criterion with the action of $A_n$ on the $3$-element or the $4$-element subsets.

<?decl alternatingGroup.isSimpleGroup?>
:::

**Corollary (Normal subgroups of $S_n$).** Let $n \ge 5$. The only normal subgroups of $S_n$ are $1$, $A_n$ and $S_n$.

*Proof.* Let $N$ be normal in $S_n$. Then $N \cap A_n$ is normal in $A_n$, so it is $1$ or $A_n$ by the theorem. If $N \cap A_n = A_n$, then $A_n \le N \le S_n$. Since $[S_n : A_n] = 2$, the index of $N$ in $S_n$ divides $2$, so $N = A_n$ or $N = S_n$. Let $N \cap A_n = 1$. The sign restricted to $N$ has kernel $N \cap A_n = 1$, so it is injective, and $|N| \le 2$. Assume $N = \{e, \tau\}$ with $\tau \ne e$. For each $g \in S_n$, $g \tau g^{-1} \in N$ and $g \tau g^{-1} \ne e$, so $g \tau g^{-1} = \tau$. So $\tau$ is in the center of $S_n$. But the center of $S_n$ is trivial for $n \ge 3$. Indeed, let $\tau(a) = b \ne a$, choose $c \notin \{a, b\}$ and let $g = (b\,c)$. Then $g \tau g^{-1}(a) = g(\tau(a)) = g(b) = c \ne b = \tau(a)$. This is a contradiction, so $N = 1$. $\square$

::: mathlib
`Equiv.Perm.alternatingGroup_le_of_normal` · `Mathlib.GroupTheory.SpecificGroups.Alternating.Simple`

For `5 ≤ Nat.card α`, each normal subgroup `N` of `Perm α` with `Nontrivial N` contains `alternatingGroup α`. With the index $2$, this is the corollary.

<?decl Equiv.Perm.alternatingGroup_le_of_normal?>
:::

A related fact holds for each $n$, with no hypothesis of normality: a subgroup of small index contains $A_n$.

**Proposition (Subgroups of index at most $2$).** Let $H$ be a subgroup of $S_n$ with $[S_n : H] \le 2$. Then $A_n \le H$.

*Proof.* If the index is $1$, then $H = S_n$. Let the index be $2$. Then $H$ is normal and $S_n / H$ has order $2$, so $g^2 \in H$ for each $g \in S_n$. Let $c$ be a $3$-cycle. Then $c^3 = e$, so $c = c^4 = (c^2)^2 \in H$. The $3$-cycles generate $A_n$, by the theorem on $3$-cycles in Section 2 of this chapter. So $A_n \le H$. $\square$

- `Equiv.Perm.alternatingGroup_le_of_index_le_two`: the statement `G.index ≤ 2 → alternatingGroup α ≤ G` for a finite type `α`. So $A_n$ is the only subgroup of index $2$ in $S_n$.

**Corollary ($A_n$ is perfect).** For $n \ge 5$, the commutator subgroup of $A_n$ is $A_n$.

*Proof.* The commutator subgroup $[A_n, A_n]$ is normal in $A_n$, so it is $1$ or $A_n$. It is not $1$, because $A_n$ is not commutative: $(1\,2\,3)(3\,4\,5)$ sends $3 \mapsto 4$, but $(3\,4\,5)(1\,2\,3)$ sends $3 \mapsto 1$. $\square$

::: mathlib
`commutator_alternatingGroup_eq_top` · `Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer`

The statement `commutator (alternatingGroup α) = ⊤` for `5 ≤ Nat.card α`. Mathlib proves it before the simplicity, from `Equiv.Perm.IsThreeCycle.mem_commutator_alternatingGroup`, because the Iwasawa criterion needs it as a hypothesis.

<?decl commutator_alternatingGroup_eq_top?>
:::

### Examples

**Example (The class equation of $A_5$).** The group $A_5$ has $60$ elements. By cycle type they are: the identity; $15$ products $(a\,b)(c\,d)$; $20$ $3$-cycles; $24$ $5$-cycles. The classes of $A_5$ are found from the centralizers in $S_5$. The centralizer of a $3$-cycle in $S_5$ has $120/20 = 6$ elements and contains the odd element $(4\,5)$ for the cycle $(1\,2\,3)$. So its intersection with $A_5$ has $3$ elements, and the class of a $3$-cycle in $A_5$ has $60/3 = 20$ elements. In the same way, the centralizer of $(1\,2)(3\,4)$ in $S_5$ has $120/15 = 8$ elements and contains the odd element $(1\,2)$, so the class in $A_5$ has $60/4 = 15$ elements. The centralizer of a $5$-cycle $c$ in $S_5$ has $120/24 = 5$ elements, so it is $\langle c \rangle \le A_5$, and the class of $c$ in $A_5$ has $60/5 = 12$ elements. So the $5$-cycles split into two classes of $12$, and the class equation is
$$60 = 1 + 15 + 20 + 12 + 12.$$
A normal subgroup is a union of classes that contains the class $\{e\}$, and its order divides $60$. The sums of $1$ and some of the numbers $15, 20, 12, 12$ are $1, 13, 16, 21, 25, 28, 33, 36, 40, 45, 48$ and $60$. Of these, only $1$ and $60$ divide $60$. This gives a second proof that $A_5$ is simple.

**Example (Case 1 in $A_5$).** Let $\sigma = (1\,2\,3\,4\,5)$ and $\delta = (1\,2\,3)$. Case 1 of the second lemma, with $k = 5$, gives the $3$-cycle $(a_1\,a_3\,a_k) = (1\,3\,5)$. Check it directly: $\sigma^{-1} \delta \sigma = (5\,1\,2)$, and $(5\,1\,2)(3\,2\,1)$ sends $1 \mapsto 3 \mapsto 3$, $3 \mapsto 2 \mapsto 5$, $5 \mapsto 5 \mapsto 1$ and $2 \mapsto 1 \mapsto 2$, and it fixes $4$. So each normal subgroup of $A_5$ that contains a $5$-cycle contains $(1\,3\,5)$.

**Counterexample (The Klein four-group in $A_4$).** Let $V = \{e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3)\}$ in $A_4$. It is a union of conjugacy classes of $S_4$, since it is the identity and all the elements of cycle type $(2, 2)$. So it is normal in $S_4$, and so in $A_4$. It has order $4$, so $A_4$ is not simple. The proof above fails at Case 4: for $\sigma = (1\,2)(3\,4)$ the element $\pi$ is $(1\,3)(2\,4)$, still in $V$, and there is no fifth point $a_5$. Indeed $V$ contains no $3$-cycle.

**Example (Small alternating groups).** The groups $A_1$ and $A_2$ are trivial, so they are not simple. The group $A_3$ has order $3$, a prime, so it is simple. The group $A_4$ is not simple, by the counterexample. So $A_n$ is simple exactly for $n = 3$ and $n \ge 5$.

### The library around it

The module `Mathlib.GroupTheory.SpecificGroups.Alternating.Simple` proves the theorem with the Iwasawa criterion. A faithful primitive action of a perfect group $G$, with a commutative normal subgroup $T(s)$ of the stabilizer of each point $s$ such that the conjugates of the $T(s)$ generate $G$, makes $G$ simple. For $A_n$ the action is on the $3$-element subsets or, for $n = 6$, on the $4$-element subsets. The two cases are `alternatingGroup.normal_subgroup_eq_bot_or_eq_top_of_card_ne_six` and `alternatingGroup.normal_subgroup_eq_bot_or_eq_top_of_card_ne_eight`, and `alternatingGroup.normal_subgroup_eq_bot_or_eq_top` combines them. Section 4 of this chapter gives the details, with the maximal subgroups that make the actions primitive.

The steps of the classical proof are also in the library. The $3$-cycles generate the subgroup: `alternatingGroup.closure_isThreeCycles_eq_top` states it inside `alternatingGroup α`, and `Equiv.Perm.closure_three_cycles_eq_alternating` states it in `Perm α`. The conjugacy of the $3$-cycles is `alternatingGroup.isThreeCycle_isConj`. The center is trivial for $n \ge 4$, by `alternatingGroup.center_eq_bot`, and `alternatingGroup.isMulCommutative_iff_card_le_three` says when $A_n$ is commutative. For $n \le 4$ the group is solvable, by `alternatingGroup.isSolvable`. For $n \ge 5$ it is not, and Chapter 12 proves the special case `Equiv.Perm.not_isSolvable_fin_5`: the symmetric group $S_5$ is not solvable. This is the group theoretic step in the proof that the general equation of degree $5$ is not solvable by radicals.

Common errors of a learner:

- The hypothesis is `5 ≤ Nat.card α`, not `5 ≤ Fintype.card α`. The two agree by `Nat.card_eq_fintype_card`.
- `IsSimpleGroup` is a class on a type, so it applies to the coercion of `alternatingGroup α` to a type, written with `↥`.
- A simple group in Mathlib is nontrivial. A lemma that ends with `IsSimpleGroup` needs a proof of `Nontrivial`, and for $A_n$ it is `alternatingGroup.nontrivial_of_three_le_card`.

### Exercises

1. (A) Find all the normal subgroups of $A_4$. Hint: a normal subgroup is a union of classes of $A_4$, and the classes have sizes $1, 3, 4, 4$.
2. (A) Show that $A_5$ has no subgroup of order $30$. Hint: a subgroup of index $2$ is normal.
3. (B) Show that for $n \ge 5$ the group $S_n$ has exactly one subgroup of index $2$.
4. (B) Show that for $n \ge 5$ each nontrivial homomorphism $A_n \to G$ is injective. Deduce that $A_n$ has no nontrivial homomorphism to a group of order less than $|A_n|$.
5. (B) Let $n \ge 5$ and let $H \le S_n$ be a subgroup of index $k$ with $1 < k < n$. Use the action of $S_n$ on the cosets of $H$ and the corollary on normal subgroups to show that $k = 2$ and $H = A_n$.
6. (C) Show that a simple group $G$ of order $60$ is isomorphic to $A_5$. Hint: show that $G$ has a subgroup of index $5$, and use the action on its cosets.

### Notes and history

Textbooks call the result the simplicity of the alternating groups. It is the reason why the equation of degree $5$ has no formula by radicals, which is the theorem of Abel and Ruffini. The proof by commutators of $3$-cycles is in most textbooks of algebra. The proof by the class equation works for $A_5$ only.

### Reference

<?reference?>
