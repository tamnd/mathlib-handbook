---
title: Lower closures, upper closures and countable closures
kind: theory
modules:
  - Mathlib.Order.UpperLower.Closure
  - Mathlib.Order.CountableSupClosed
explains:
  E2: [lowerClosure, IsLowerSet.lowerClosure, IsUpperSet.upperClosure, LowerSet.lowerClosure, UpperSet.upperClosure, BddAbove.lowerClosure, BddBelow.upperClosure, CountableInfClosed, countableSupClosure, countableInfClosure, InfClosed.countableSupClosure, SupClosed.countableInfClosure]
  E1: auto
lower:
  lowerClosure: "the order dual of upperClosure, which is at E2 in Section 3 of this chapter"
  IsLowerSet.lowerClosure: "the fixed points of lowerClosure, a consequence of lowerClosure_min and subset_lowerClosure"
  IsUpperSet.upperClosure: "the order dual of IsLowerSet.lowerClosure, a consequence of upperClosure_min"
  LowerSet.lowerClosure: "the bundled form of IsLowerSet.lowerClosure for a term of LowerSet"
  UpperSet.upperClosure: "the bundled form of IsUpperSet.upperClosure for a term of UpperSet"
  BddAbove.lowerClosure: "the forward direction of bddAbove_lowerClosure, a consequence of upperBounds_lowerClosure"
  BddBelow.upperClosure: "the order dual of BddAbove.lowerClosure, the forward direction of bddBelow_upperClosure"
  CountableInfClosed: "the order dual of CountableSupClosed, which is at E2 in Section 7 of this chapter"
  countableSupClosure: "the closure operator of the predicate CountableSupClosed, described by mem_countableSupClosure_iff"
  countableInfClosure: "the order dual of countableSupClosure, described by mem_countableInfClosure_iff_iInf in a complete lattice"
  InfClosed.countableSupClosure: "a consequence of the frame law iSup_inf_iSup for the closure operator countableSupClosure"
  SupClosed.countableInfClosure: "the order dual of InfClosed.countableSupClosure, through the coframe law iInf_sup_iInf"
families: []
requires: [V04.C01, V04.C02, V04.C03]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Lower closures, upper closures and countable closures

### Overview

A closure construction takes a set $s$ and gives the smallest set that contains $s$ and has a given property. Section 3 of this chapter describes the upper closure of a set, the smallest upper set that contains it, as part of the interface for upper sets. Section 14 of Chapter 3 treats the closure under finite suprema. This section gives the theory of two more constructions of this kind. The first is the lower closure and its dual, the upper closure. The second is the closure under the least upper bounds of countable sets, and its dual for greatest lower bounds.

For each construction the section proves three things. The construction gives the smallest set with the property. A set that has the property already is its own closure. The closure keeps some other structure: the bounds of the set for the lower closure, and the closure under binary infima for the countable closure, in a frame. The last result needs the infinite distributive law of a frame from Section 5 of this chapter, and the section shows how the proof uses it.

The modules are `Mathlib.Order.UpperLower.Closure` and `Mathlib.Order.CountableSupClosed`. The section needs preorders and lower sets from Chapter 1, the lattices of Chapter 3, and the complete lattices of Section 1 of this chapter.

### Definitions

Let $\alpha$ be a preorder. Recall that a set $t \subseteq \alpha$ is a *lower set* if $x \le a$ and $a \in t$ give $x \in t$. An *upper set* is the dual notion.

**Definition (Lower closure).** Let $s \subseteq \alpha$. The *lower closure* of $s$ is
$$\operatorname{lowerClosure}(s) = \{x \in \alpha \mid x \le a \text{ for some } a \in s\} = \bigcup_{a \in s} (-\infty, a].$$
The *upper closure* $\operatorname{upperClosure}(s) = \{x \mid a \le x \text{ for some } a \in s\}$ is the dual notion.

The lower closure turns an arbitrary set into a lower set with the same upper bounds. It is the set of all the elements that are below some element of $s$, and it is the standard way to build a lower set from generators.

::: mathlib
`lowerClosure` · `Mathlib.Order.UpperLower.Closure`

Mathlib defines `lowerClosure s` as a bundled lower set, a term of `LowerSet α`, and not as a set. The membership lemma is `mem_lowerClosure`, and `coe_lowerClosure` gives the carrier as the union of the intervals `Set.Iic a` for $a \in s$.

<?decl lowerClosure?>
:::

**Definition (Closed under countable infima).** A set $s \subseteq \alpha$ is *closed under countable infima* if, for each nonempty countable subset $t \subseteq s$ and each greatest lower bound $x$ of $t$, the element $x$ is in $s$. The notion *closed under countable suprema* of Section 7 of this chapter is the dual notion, with least upper bounds.

The definition asks for nothing when $t$ has no greatest lower bound. So in a complete lattice the condition says that $\inf t \in s$ for each nonempty countable $t \subseteq s$, and in a general preorder it says this only for the sets $t$ that have an infimum.

**Definition (Countable closures).** Let $s \subseteq \alpha$. The *countable sup closure* of $s$ is the set of the least upper bounds of the nonempty countable subsets of $s$:
$$s_\sigma = \{x \in \alpha \mid x \text{ is a least upper bound of some nonempty countable } A \subseteq s\}.$$
The *countable inf closure* $s_\delta$ is the dual notion, with greatest lower bounds.

The countable closures appear in measure theory and in descriptive set theory, where a family of sets must be closed under countable unions or countable intersections. The notations $s_\sigma$ and $s_\delta$ follow the names of the $F_\sigma$ and $G_\delta$ sets of topology, and they are used in this section only.

### Theorems and proofs

**Proposition (The lower closure is the least lower set).** Let $s \subseteq \alpha$. Then $\operatorname{lowerClosure}(s)$ is a lower set, it contains $s$, and it is contained in each lower set $t$ with $s \subseteq t$.

*Proof.* Let $y \le x$ with $x \le a$ and $a \in s$. Then $y \le a$ by transitivity, so the set is a lower set. Each $a \in s$ satisfies $a \le a$, so $s$ is contained in the closure. Let $t$ be a lower set with $s \subseteq t$, and let $x \le a$ with $a \in s$. Then $a \in t$, so $x \in t$, because $t$ is a lower set. $\square$

**Proposition (Lower sets are their own closures).** If $s$ is a lower set, then $\operatorname{lowerClosure}(s) = s$. Dually, if $s$ is an upper set, then $\operatorname{upperClosure}(s) = s$.

*Proof.* The closure contains $s$ by the previous proposition. The set $s$ is a lower set that contains $s$, so the closure is contained in $s$ by the same proposition. The statement for upper sets is the dual statement, in the order dual of $\alpha$. $\square$

So a lower set is the lower closure of itself, and the map $\operatorname{lowerClosure}$ is idempotent. In the language of Chapter 6, it is a closure operator on the sets of $\alpha$, whose closed sets are the lower sets.

**Proposition (The lower closure keeps the upper bounds).** Let $s \subseteq \alpha$. An element $b$ is an upper bound of $\operatorname{lowerClosure}(s)$ if and only if it is an upper bound of $s$. In particular, $\operatorname{lowerClosure}(s)$ is bounded above if and only if $s$ is bounded above. Dually, $\operatorname{upperClosure}(s)$ is bounded below if and only if $s$ is bounded below.

*Proof.* An upper bound of the closure is an upper bound of $s$, because $s$ is contained in the closure. Conversely, let $b$ be an upper bound of $s$, and let $x \le a$ with $a \in s$. Then $x \le a \le b$. So $b$ is an upper bound of the closure. The other statements follow. $\square$

The same proof shows that $s$ and $\operatorname{lowerClosure}(s)$ have the same least upper bounds. The lower closure can add many elements, but it does not change the supremum.

**Theorem (The countable sup closure).** Let $\alpha$ be a preorder and $s \subseteq \alpha$. Then $s_\sigma$ contains $s$, it is closed under countable suprema, and it is contained in each set $t$ with $s \subseteq t$ that is closed under countable suprema.

*Proof.* Each $a \in s$ is a least upper bound of the countable set $\{a\}$, so $s \subseteq s_\sigma$. For the closure, let $A \subseteq s_\sigma$ be nonempty and countable with a least upper bound $x$, and for each $a \in A$ choose a nonempty countable $B_a \subseteq s$ with least upper bound $a$. The union $B = \bigcup_{a \in A} B_a$ is a nonempty countable subset of $s$, as a countable union of countable sets. An element $c$ is an upper bound of $B$ if and only if it is an upper bound of each $B_a$, that is $a \le c$ for each $a \in A$, so $B$ and $A$ have the same upper bounds and $x$ is a least upper bound of $B$. So $x \in s_\sigma$. Last, if $t \supseteq s$ is closed under countable suprema, then each element of $s_\sigma$ is a least upper bound of a nonempty countable subset of $t$, so it is in $t$. $\square$

In a complete lattice, a nonempty countable set $A$ is the range of a sequence $(a_n)$, with repetitions if $A$ is finite. So the elements of $s_\sigma$ are the suprema $\bigsqcup_n a_n$ of the sequences in $s$. The closure contains the closure under finite suprema, because a nonempty finite set is countable.

**Proposition (Countable closures in a frame).** Let $\alpha$ be a frame and let $s \subseteq \alpha$ be closed under binary infima. Then $s_\sigma$ is closed under binary infima. Dually, in a coframe, if $s$ is closed under binary suprema, then $s_\delta$ is closed under binary suprema.

*Proof.* Let $a, b \in s_\sigma$. By the remark after the theorem, $a = \bigsqcup_n t_n$ and $b = \bigsqcup_m u_m$ for sequences $(t_n)$ and $(u_m)$ in $s$. The infinite distributive law of a frame, used two times, gives
$$a \sqcap b = \bigsqcup_{(n, m) \in \mathbb{N} \times \mathbb{N}} (t_n \sqcap u_m).$$
Each $t_n \sqcap u_m$ is in $s$, and $\mathbb{N} \times \mathbb{N}$ is countable. So $a \sqcap b$ is the supremum of a sequence in $s$, and $a \sqcap b \in s_\sigma$. The second statement is the first one in the order dual of $\alpha$, which is a frame. $\square$

The hypothesis that $\alpha$ is a frame is needed for the first step. Without the distributive law, $a \sqcap b$ need not be a supremum of infima of the elements of $s$, and the counterexample below shows that the statement can fail.

### Examples

**Example (A lower closure under divisibility).** Order $\mathbb{N}$ by divisibility and let $s = \{12, 18\}$. The lower closure of $s$ is the set of the divisors of $12$ or of $18$:
$$\operatorname{lowerClosure}(s) = \{1, 2, 3, 4, 6, 12\} \cup \{1, 2, 3, 6, 9, 18\} = \{1, 2, 3, 4, 6, 9, 12, 18\}.$$
The upper bounds of $s$ are the common multiples of $12$ and $18$, that is the multiples of $36$. Each multiple of $36$ is also a multiple of each element of the closure, as the proposition on upper bounds says. The least upper bound of both sets is $36$.

**Example (A lower closure in the plane).** Give $\mathbb{N} \times \mathbb{N}$ the product order, with $(a, b) \le (c, d)$ when $a \le c$ and $b \le d$. Let $s = \{(2, 0), (0, 2)\}$. Then $\operatorname{lowerClosure}(s)$ is the set of the five points $(0, 0)$, $(1, 0)$, $(2, 0)$, $(0, 1)$ and $(0, 2)$. It does not contain $(1, 1)$, which is below the least upper bound $(2, 2)$ of $s$ but below no element of $s$. So the lower closure is not the interval below the supremum. The upper closure of $s$ is the set of the points $(a, b)$ with $a \ge 2$ or $b \ge 2$.

**Example (The rationals in the unit interval).** Let $\alpha = [0, 1]$, a complete linear order, and let $s = \mathbb{Q} \cap [0, 1]$. Each $x \in [0, 1]$ is the least upper bound of the set $\{q \in s \mid q \le x\}$. This set is countable, and it is nonempty because it contains $0$. So $s_\sigma = [0, 1]$, although $s$ is countable and $[0, 1]$ is not. A countable closure can be much larger than the set.

**Example (Countable sets).** Let $\alpha$ be the power set of $\mathbb{R}$, a frame, and let $s$ be the set of the singletons together with $\emptyset$. The least upper bound of a nonempty countable family of sets is its union. So $s_\sigma$ is the set of the countable subsets of $\mathbb{R}$. The set $s$ is closed under binary intersections, since $\{x\} \cap \{y\}$ is $\{x\}$ or $\emptyset$. The proposition on frames then says that the intersection of two countable sets is countable, which is true.

**Counterexample (A lattice that is not a frame).** Let $\alpha$ be the complete lattice of the linear subspaces of $\mathbb{R}^3$, with the intersection as infimum and the sum as supremum. Let $\ell_1$ and $\ell_2$ be the first two coordinate axes, let $Q$ be the plane $\{(x, y, z) \mid x = y\}$, and let $s = \{0, \ell_1, \ell_2, Q\}$. The intersection of two distinct elements of $s$ is $0$, so $s$ is closed under binary infima. The set $s$ is finite, so $s_\sigma$ is the set of the sums of its nonempty subsets: $0$, $\ell_1$, $\ell_2$, $Q$, the plane $P = \ell_1 + \ell_2$, and $\mathbb{R}^3$. But $P \cap Q$ is the line spanned by $(1, 1, 0)$, and this line is not in $s_\sigma$. So $s_\sigma$ is not closed under binary infima.

### The library around it

The two closures of this section are closure operators of Chapter 6. The lower closure has values in `LowerSet α`, and the Galois insertion `giLowerClosureCoe` connects it with the coercion to `Set α`. The countable closures are terms of `ClosureOperator (Set α)`.

- `IsLowerSet.lowerClosure`: if `IsLowerSet s`, then the carrier of `lowerClosure s` is `s`; the minimality is `lowerClosure_min` and the inclusion is `subset_lowerClosure`.
- `IsUpperSet.upperClosure`: the dual statement for an upper set, with `upperClosure_min` and `subset_upperClosure`.
- `LowerSet.lowerClosure`: for a bundled lower set `s`, the equation `lowerClosure ↑s = s` in `LowerSet α`.
- `UpperSet.upperClosure`: the dual equation `upperClosure ↑s = s` in `UpperSet α`.
- `BddAbove.lowerClosure`: if `s` is bounded above, then so is `lowerClosure s`; the equivalence is `bddAbove_lowerClosure`, and the equality of the upper bounds is `upperBounds_lowerClosure`.
- `BddBelow.upperClosure`: the dual statement, with `bddBelow_upperClosure` and `lowerBounds_upperClosure`.
- `CountableInfClosed`: the structure with the field `CountableInfClosed.isGLB_mem`; in a complete lattice, `CountableInfClosed.iInf_mem` gives the form with `⨅`.
- `countableSupClosure`: the closure operator, with `mem_countableSupClosure_iff` for the description of the theorem, `countableSupClosure_min` for the minimality, and `mem_countableSupClosure_iff_iSup` for the form with sequences in a complete lattice.
- `countableInfClosure`: the dual closure operator, with `mem_countableInfClosure_iff_iInf` in a complete lattice.
- `InfClosed.countableSupClosure`: in an `Order.Frame`, the countable sup closure of an inf-closed set is inf-closed. The proof uses `iSup_inf_iSup`.
- `SupClosed.countableInfClosure`: in an `Order.Coframe`, the countable inf closure of a sup-closed set is sup-closed, by `iInf_sup_iInf`.

The lemma `supClosure_subset_countableSupClosure` compares the countable closure with the finite closure of Section 14 of Chapter 3. The lemma `countableSupClosure_eq_sInter` writes the closure as the intersection of all the sets that contain $s$ and are closed under countable suprema, the usual form of a closure.

### Exercises

1. (A) In $\mathbb{N}$ with the divisibility order, compute $\operatorname{upperClosure}(\{4, 6\})$, and find its lower bounds.
2. (A) Show that $\operatorname{lowerClosure}(s \cup t) = \operatorname{lowerClosure}(s) \cup \operatorname{lowerClosure}(t)$ for all sets $s$ and $t$ of a preorder.
3. (B) Find a set $s$ of a partial order such that $s$ has a least upper bound $u$ and $\operatorname{lowerClosure}(s)$ is not the interval $(-\infty, u]$, other than the example of this section. Show that the two sets are equal when $u \in s$.
4. (B) Let $\alpha$ be a finite lattice. Show that $s_\sigma$ is the set of the suprema of the nonempty subsets of $s$.
5. (B) In the power set of $\mathbb{R}$, let $s$ be the set of the closed sets. Show that $s_\sigma$ is the set of the countable unions of closed sets, and use the proposition on frames to show that the intersection of two such sets is again such a set.
6. (C) Let $\alpha$ be a complete lattice and $s \subseteq \alpha$. Show that $s_\sigma$ is the set of the suprema $\bigsqcup_n a_n$ of the sequences $(a_n)$ in $s$. Then show that $(s_\sigma)_\sigma = s_\sigma$ directly from this description, with a bijection between $\mathbb{N}$ and $\mathbb{N} \times \mathbb{N}$.

### Notes and history

The lower closure is also called the down-set or the order ideal generated by a set, and some texts write it as ${\downarrow} s$. The countable closures follow the classes $F_\sigma$ and $G_\delta$ of topology: an $F_\sigma$ set is a countable union of closed sets, and a $G_\delta$ set is a countable intersection of open sets. The closure of a family of sets under countable unions and complements is the $\sigma$-algebra that the family generates, the first object of measure theory.

### Reference

<?reference?>
