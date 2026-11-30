---
title: The height of chains and of elements
kind: theory
modules:
  - Mathlib.Order.Height
  - Mathlib.Order.KrullDimension
explains:
  E2: [Set.chainHeight, Set.exists_isChain_of_le_chainHeight, Set.chainHeight_mono, Set.chainHeight_eq_of_relEmbedding, Order.height_eq_zero, Order.IsMin.height_eq_zero, Order.height_mono, Order.coheight_anti, Order.height_strictMono, Order.coheight_strictAnti, Order.height_eq_iSup_lt_height, Order.height_eq_coe_iff_minimal_le_height, Order.krullDim_eq_iSup_height, Order.krullDim_eq_iSup_coheight, Order.krullDim_eq_iSup_height_add_coheight_of_nonempty]
  E1: auto
lower:
  Set.chainHeight: "a measure of the longest chain in a set, a variant of Order.krullDim that counts elements and not steps; no textbook theorem rests on it"
  Set.exists_isChain_of_le_chainHeight: "the defining property of a supremum for Set.chainHeight, with a truncation of a long chain"
  Set.chainHeight_mono: "the monotonicity of Set.chainHeight in the set, a one-line consequence of the definition"
  Set.chainHeight_eq_of_relEmbedding: "the invariance of Set.chainHeight under a RelEmbedding, a transport of chains in both directions"
  Order.height_eq_zero: "the base case of the recursion Order.height_eq_iSup_lt_height, a characterization of IsMin"
  Order.IsMin.height_eq_zero: "one direction of Order.height_eq_zero in dot notation"
  Order.height_mono: "the monotonicity of Order.height, since a larger element bounds more series"
  Order.coheight_anti: "the dual of Order.height_mono for Order.coheight"
  Order.height_strictMono: "the strict form of Order.height_mono under a finiteness hypothesis, proved by one LTSeries.snoc"
  Order.coheight_strictAnti: "the dual of Order.height_strictMono for Order.coheight"
  Order.height_eq_iSup_lt_height: "the recursion that computes Order.height from the elements below, a tool for the computation of examples"
  Order.height_eq_coe_iff_minimal_le_height: "a characterization of a finite value of Order.height by Minimal, used for the inverse of the height function"
  Order.krullDim_eq_iSup_height: "a restatement of Order.krullDim as the supremum of Order.height; the Krull dimension is defined in the section on series"
  Order.krullDim_eq_iSup_coheight: "the dual of Order.krullDim_eq_iSup_height with Order.coheight"
  Order.krullDim_eq_iSup_height_add_coheight_of_nonempty: "a formula for Order.krullDim by the gluing of two series at one point with RelSeries.smash"
families: []
requires: [V01]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The height of chains and of elements

### Overview

The length of the longest chain measures the size of an order in the direction of $\le$. The section on covering relations described the height of chains in a set, and the section on series defined the Krull dimension of an order and the height and the coheight of an element, with short arguments. This section gives the proofs of the main properties of these three measures.

For a set, the measure counts elements: a chain $a_0 < a_1 < \cdots < a_n$ has $n + 1$ elements. For an element and for the whole order, the measure counts steps: the same chain has length $n$. Both conventions occur in the books, and Mathlib uses both, in two modules. The value can be infinite, so the measures take values in the extended natural numbers $\mathbb{N} \cup \{\top\}$, where $\top$ is greater than each natural number.

The main results are: the height of chains of a set is monotone in the set and invariant under relation embeddings; the height of an element is $0$ exactly on the minimal elements and satisfies the recursion $\operatorname{height} x = \sup_{y < x} (\operatorname{height} y + 1)$; the height is monotone, and strictly monotone where it is finite; and the Krull dimension is the supremum of the heights, of the coheights, and of the sums $\operatorname{height} a + \operatorname{coheight} a$.

The section uses chains from the section on Zorn's lemma, minimal elements from the second section of this chapter, and series from the section on series and the Krull dimension.

### Definitions

Let $r$ be a relation on $\alpha$. A set $t \subseteq \alpha$ is an $r$-*chain* if any two distinct elements $x, y \in t$ satisfy $r(x, y)$ or $r(y, x)$. A subset of an $r$-chain is an $r$-chain.

**Definition (Height of chains of a set).** Let $r$ be a relation on $\alpha$ and let $s \subseteq \alpha$. The *height of chains* of $s$ is
$$\operatorname{chainHeight}(s) = \sup \{\, |t| : t \subseteq s \text{ is an } r\text{-chain} \,\} \in \mathbb{N} \cup \{\top\},$$
where $|t|$ is the number of elements of $t$, and $|t| = \top$ for an infinite $t$.

The value is $0$ exactly for the empty set, and the value is $\top$ when $s$ has arbitrarily large finite chains, even if each chain of $s$ is finite. The relation $r$ is arbitrary, so the same definition measures the chains of $<$, of $\le$ and of divisibility.

::: mathlib
`Set.chainHeight` · `Mathlib.Order.Height`

The definition `Set.chainHeight s r` is the supremum of `Set.encard t` over the sets `t ⊆ s` with `IsChain r t`, a value in `ℕ∞`. The upper bound by the number of elements of $s$ is `Set.chainHeight_le_encard`, and `Set.chainHeight_eq_top_iff` characterizes the value `⊤`.

<?decl Set.chainHeight?>
:::

The section on series defined the measures for elements. An `LTSeries` of length $n$ is a sequence $a_0 < a_1 < \cdots < a_n$.

**Definition (Height, coheight and dimension, recalled).** Let $\alpha$ be a preorder and $a \in \alpha$. The *height* of $a$ is the supremum of the lengths $n$ of the series with $a_n \le a$. The *coheight* of $a$ is the supremum of the lengths of the series with $a \le a_0$. The *Krull dimension* $\dim \alpha$ is the supremum of the lengths of all series of $\alpha$.

The series of length $0$ with $a_0 = a$ shows that the height and the coheight are at least $0$. The dimension of the empty order is the supremum of the empty set, the value $\bot$ below $0$. In Mathlib these are `Order.height a`, `Order.coheight a` and `Order.krullDim α`, and the coheight of $a$ is the height of $a$ in the dual order, by `Order.height_toDual`.

### Theorems and proofs

#### The height of chains of a set

**Proposition (Chains of each size).** Let $n \in \mathbb{N}$ with $n \le \operatorname{chainHeight}(s)$. Then $s$ contains an $r$-chain with exactly $n$ elements.

*Proof.* Suppose that each $r$-chain $t \subseteq s$ has $|t| < n$. Then $n \ge 1$, and each $|t|$ is at most $n - 1$, so the supremum is at most $n - 1$. This contradicts $n \le \operatorname{chainHeight}(s)$. So some chain $t \subseteq s$ has at least $n$ elements, finitely or infinitely many. Choose $n$ elements of $t$. They form a subset of a chain, and so a chain with $n$ elements. $\square$

**Proposition (Monotonicity).** If $s \subseteq s'$, then $\operatorname{chainHeight}(s) \le \operatorname{chainHeight}(s')$.

*Proof.* Each $r$-chain inside $s$ is an $r$-chain inside $s'$. So the set of numbers whose supremum is $\operatorname{chainHeight}(s)$ is contained in the set for $s'$. $\square$

A *relation embedding* $e : (\alpha, r) \to (\beta, r')$ is an injective map with $r(a, b) \iff r'(e(a), e(b))$ for all $a, b$.

**Proposition (Invariance).** Let $e : (\alpha, r) \to (\beta, r')$ be a relation embedding and $s \subseteq \alpha$. Then the height of chains of $e(s)$ for $r'$ is the height of chains of $s$ for $r$.

*Proof.* Let $t \subseteq s$ be an $r$-chain. Let $x \ne y$ in $e(t)$, say $x = e(a)$ and $y = e(b)$ with $a, b \in t$. Then $a \ne b$, so $r(a, b)$ or $r(b, a)$, and $e$ gives $r'(x, y)$ or $r'(y, x)$. So $e(t) \subseteq e(s)$ is an $r'$-chain, with $|e(t)| = |t|$ because $e$ is injective. Conversely, let $u \subseteq e(s)$ be an $r'$-chain, and let $t = \{a \in s : e(a) \in u\}$. Then $e(t) = u$, and $t$ is an $r$-chain because $e$ reflects the relation, with $|t| = |u|$. So the two sets of numbers are equal, and so are their suprema. $\square$

In Mathlib the three propositions are `Set.exists_isChain_of_le_chainHeight`, `Set.chainHeight_mono` and `Set.chainHeight_eq_of_relEmbedding`. The Lean proof of monotonicity goes through the first proposition, and the invariance takes the embedding as `e : r ↪r r'` and states the equality for the image `e '' s`.

#### The height of an element

In the rest of this section, $\alpha$ is a preorder.

**Proposition (Height zero).** For $x \in \alpha$, $\operatorname{height} x = 0$ if and only if $x$ is minimal.

*Proof.* The height is $0$ exactly when no series $a_0 < a_1$ has $a_1 \le x$. Such a series gives $a_0 < x$, and an element $y < x$ gives the series $y < x$. So the height is $0$ exactly when no $y$ satisfies $y < x$. If $x$ is minimal and $y \le x$, then $x \le y$, so $y < x$ fails. If $x$ is not minimal, there is $y \le x$ with $x \le y$ false, and this is $y < x$. $\square$

**Proposition (Monotonicity of the height).** If $x \le y$, then $\operatorname{height} x \le \operatorname{height} y$ and $\operatorname{coheight} y \le \operatorname{coheight} x$.

*Proof.* A series with $a_n \le x$ satisfies $a_n \le y$, so each length that counts for $x$ counts for $y$. The coheight is the height in the dual order, where $y \le x$. $\square$

**Proposition (Strict monotonicity).** If $x < y$ and $\operatorname{height} x$ is finite, then $\operatorname{height} x < \operatorname{height} y$. Dually, if $x < y$ and $\operatorname{coheight} y$ is finite, then $\operatorname{coheight} y < \operatorname{coheight} x$.

*Proof.* Let $\operatorname{height} x = n$. The supremum of a set of natural numbers bounded by $n$ is its largest element, so there is a series $a_0 < \cdots < a_n$ with $a_n \le x$. Then $a_n < y$, and $a_0 < \cdots < a_n < y$ is a series of length $n + 1$ that ends at $y$. So $\operatorname{height} y \ge n + 1 > n$. The second claim is the first one in the dual order. $\square$

The finiteness hypothesis is necessary. Example 2 below gives $x < y$ with $\operatorname{height} x = \operatorname{height} y = \top$.

**Theorem (Recursion for the height).** For each $x \in \alpha$,
$$\operatorname{height} x = \sup_{y < x} (\operatorname{height} y + 1),$$
where the supremum of the empty family is $0$.

*Proof.* Let $y < x$ and let $a_0 < \cdots < a_k$ be a series with $a_k \le y$. Then $a_k < x$, and the series $a_0 < \cdots < a_k < x$ has length $k + 1$ and ends at $x$. So $k + 1 \le \operatorname{height} x$ for each such series, and $\operatorname{height} y + 1 \le \operatorname{height} x$. This gives the inequality $\ge$. For $\le$, let $a_0 < \cdots < a_n$ be a series with $a_n \le x$. If $n = 0$, its length is $0$. If $n \ge 1$, let $y = a_{n-1}$. Then $y < a_n \le x$, and the series $a_0 < \cdots < a_{n-1}$ ends at $y$, so $n - 1 \le \operatorname{height} y$. So $n \le \operatorname{height} y + 1$, which is at most the right side. $\square$

For a minimal element the family is empty, and the theorem gives the proposition on height zero again. In a finite order the recursion computes all heights from the bottom up, as Example 1 does.

::: mathlib
`Order.height_eq_iSup_lt_height` · `Mathlib.Order.KrullDimension`

The statement is `Order.height x = ⨆ y, ⨆ (_ : y < x), Order.height y + 1`, a supremum in `ℕ∞`. The propositions above are `Order.height_eq_zero` with its direction `Order.IsMin.height_eq_zero`, `Order.height_mono`, `Order.coheight_anti`, `Order.height_strictMono` and `Order.coheight_strictAnti`.

<?decl Order.height_eq_iSup_lt_height?>
:::

**Proposition (Elements of a given height).** Let $n \in \mathbb{N}$. Then $\operatorname{height} a = n$ if and only if $a$ is minimal among the elements $y$ with $n \le \operatorname{height} y$.

*Proof.* Assume $\operatorname{height} a = n$. Then $n \le \operatorname{height} a$. Let $y \le a$ with $n \le \operatorname{height} y$. Monotonicity gives $\operatorname{height} y \le n$, so $\operatorname{height} y = n$ is finite. If $y < a$, strict monotonicity gives $n < n$. So $y < a$ fails, and with $y \le a$ this means $a \le y$. Conversely, assume the minimality, and suppose that $\operatorname{height} a > n$. Then some series $a_0 < \cdots < a_k$ with $a_k \le a$ has length $k \ge n + 1$, since otherwise the supremum is at most $n$. Its entry $y = a_{k-1}$ satisfies $y < a$, and the series $a_{k-1-n} < \cdots < a_{k-1}$ shows $n \le \operatorname{height} y$. Minimality gives $a \le y$, which contradicts $y < a$. So $\operatorname{height} a = n$. $\square$

The proposition is `Order.height_eq_coe_iff_minimal_le_height`, with the predicate `Minimal` of Section 10 of this chapter.

#### The Krull dimension

**Theorem (Dimension and heights).** For each preorder $\alpha$,
$$\dim \alpha = \sup_{a \in \alpha} \operatorname{height} a = \sup_{a \in \alpha} \operatorname{coheight} a.$$
If $\alpha$ is nonempty, then also $\dim \alpha = \sup_{a \in \alpha} (\operatorname{height} a + \operatorname{coheight} a)$.

*Proof.* A series $a_0 < \cdots < a_n$ of $\alpha$ ends at $a_n \le a_n$, so $n \le \operatorname{height} a_n$. Conversely, each series that counts for the height of $a$ is a series of $\alpha$, so $\operatorname{height} a \le \dim \alpha$. So the two suprema are equal. For an empty $\alpha$, both are the supremum of the empty family, $\bot$. The coheight form is the same argument with the first entry $a_0$, or the height form in the dual order, which has the same series read backwards.

For the third formula, let $a \in \alpha$, and let $b_0 < \cdots < b_k$ and $c_0 < \cdots < c_m$ be series with $b_k \le a \le c_0$. If $k \ge 1$, then $b_{k-1} < b_k \le a$, and if $m \ge 1$, then $a \le c_0 < c_1$. So
$$b_0 < \cdots < b_{k-1} < a < c_1 < \cdots < c_m$$
is a series of length $k + m$. So $k + m \le \dim \alpha$. The supremum over the two series gives $\operatorname{height} a + \operatorname{coheight} a \le \dim \alpha$, because addition in $\mathbb{N} \cup \{\top\}$ commutes with the suprema of nonempty sets. Conversely, a series $a_0 < \cdots < a_n$ gives $n \le \operatorname{height} a_n \le \operatorname{height} a_n + \operatorname{coheight} a_n$. $\square$

The third formula says that the dimension is reached through each element that lies on a longest chain. An element with $\operatorname{height} a + \operatorname{coheight} a < \dim \alpha$ lies on no longest chain, as the element $c$ of Example 1 shows.

::: mathlib
`Order.krullDim_eq_iSup_height_add_coheight_of_nonempty` · `Mathlib.Order.KrullDimension`

The statement needs `[Nonempty α]`, and the supremum is taken in `ℕ∞` and then cast to `WithBot ℕ∞`. The gluing of the two series is `RelSeries.smash`. The first two formulas are `Order.krullDim_eq_iSup_height` and `Order.krullDim_eq_iSup_coheight`, where the cast is inside the supremum, so they also hold for an empty type.

<?decl Order.krullDim_eq_iSup_height_add_coheight_of_nonempty?>
:::

### Examples

**Example (The pentagon).** Let $N_5$ be the lattice with elements $0 < a < b < 1$ and $0 < c < 1$, where $c$ is incomparable with $a$ and $b$. The recursion for the height gives, from the bottom up: $\operatorname{height} 0 = 0$, $\operatorname{height} a = \operatorname{height} c = 1$, $\operatorname{height} b = 2$, and
$$\operatorname{height} 1 = \max(\operatorname{height} a + 1, \operatorname{height} b + 1, \operatorname{height} c + 1, \operatorname{height} 0 + 1) = 3.$$
In the dual order the same recursion gives the coheights $3, 2, 1, 1, 0$ of $0, a, b, c, 1$. The sums $\operatorname{height} + \operatorname{coheight}$ are $3$ for $0, a, b, 1$ and $2$ for $c$, so $\dim N_5 = 3$, and $c$ lies on no series of length $3$. For the relation $<$, the height of chains of $N_5$ is $4$, the number of elements of the chain $\{0, a, b, 1\}$, one more than the dimension.

**Example (Infinite height).** Let $\alpha = \mathbb{N} \cup \{x, y\}$, where $n < x < y$ for each $n \in \mathbb{N}$. The series $0 < 1 < \cdots < n - 1 < x$ has length $n$ for each $n$, so $\operatorname{height} x = \top$, and in the same way $\operatorname{height} y = \top$. So $x < y$ and the heights are equal. The hypothesis of finiteness in the proposition on strict monotonicity is necessary.

**Example (Each chain finite, height infinite).** Let $\alpha$ be the union of disjoint finite chains $C_1, C_2, \dots$, where $C_n$ has $n$ elements, and one more element $\top$ above all of them. Two elements of different chains are incomparable. Each chain of $\alpha$ is finite, because it lies in one $C_n$ with $\top$ added. But the chains $C_n \cup \{\top\}$ have $n + 1$ elements, so $\operatorname{chainHeight}(\alpha) = \top$ and $\operatorname{height} \top = \top$. So a supremum of the value $\top$ does not give an infinite chain.

**Example (Divisibility).** Let $s = \{1, 2, 3, 4, 6, 12\}$ with the relation $r(d, e)$: $d$ divides $e$ and $d \ne e$. The chain $\{1, 2, 4, 12\}$ has $4$ elements. A chain of $s$ has at most one element of each number of prime factors $0, 1, 2, 3$, so $\operatorname{chainHeight}(s) = 4$. The map $d \mapsto 2d$ is a relation embedding of $(s, r)$ into the positive integers with the same relation, and the image $\{2, 4, 6, 8, 12, 24\}$ also has height of chains $4$, as the proposition on invariance says.

### The library around it

The module `Mathlib.Order.Height` has the height of chains of a set, and `Mathlib.Order.KrullDimension` has the height of an element and the dimension.

- `Set.chainHeight`: the supremum of the numbers of elements of the $r$-chains in a set, a value in `ℕ∞`.
- `Set.exists_isChain_of_le_chainHeight`: below the height of chains, each size is the size of a chain.
- `Set.chainHeight_mono`: the height of chains is monotone in the set.
- `Set.chainHeight_eq_of_relEmbedding`: a relation embedding keeps the height of chains of a set.
- `Order.height_eq_zero`: the height of $x$ is $0$ exactly when $x$ is minimal.
- `Order.IsMin.height_eq_zero`: the direction from `IsMin x` to height $0$, for dot notation.
- `Order.height_mono`: the height is monotone.
- `Order.coheight_anti`: the coheight is antitone.
- `Order.height_strictMono`: the height is strictly monotone where it is finite.
- `Order.coheight_strictAnti`: the coheight is strictly antitone where it is finite.
- `Order.height_eq_iSup_lt_height`: the recursion for the height.
- `Order.height_eq_coe_iff_minimal_le_height`: the elements of height $n$ are the minimal elements of height at least $n$.
- `Order.krullDim_eq_iSup_height`: the dimension is the supremum of the heights.
- `Order.krullDim_eq_iSup_coheight`: the dimension is the supremum of the coheights.
- `Order.krullDim_eq_iSup_height_add_coheight_of_nonempty`: for a nonempty order, the dimension is the supremum of the sums of height and coheight.

Other lemmas complete the API. `Order.length_le_height_last` bounds the length of a series by the height of its last entry, and `Order.exists_series_of_height_eq_coe` gives a series that reaches a finite height. The comparison with the dimension is `Order.height_le_krullDim`, and `Order.height_eq_krullDim_Iic` says that the height of $x$ is the dimension of the interval `Set.Iic x`. The dual order exchanges height and coheight, by `Order.height_toDual` and `Order.coheight_toDual`, and it keeps the dimension, by `Order.krullDim_orderDual`.

### Exercises

1. (A) Compute the height and the coheight of each element of the lattice of subsets of $\{1, 2, 3\}$, and check the third formula of the theorem on dimension and heights.
2. (A) Show that $\operatorname{chainHeight}(s) \le |s|$ for each set $s$, and find a set $s$ with three elements for the relation $<$ on $\mathbb{N}$ where equality holds.
3. (B) Let $s$ be a finite set and $r$ the relation $<$ of a partial order. Show that $\operatorname{chainHeight}(s) = \dim s + 1$ for a nonempty $s$, where $s$ has the induced order.
4. (B) Let $\alpha$ be a partial order and let $f : \alpha \to \beta$ be strictly monotone. Show that $\operatorname{height} a \le \operatorname{height} f(a)$ for each $a$.
5. (B) Use the recursion for the height to compute the height of each positive divisor of $72$ for divisibility, and show that it is the number of prime factors counted with multiplicity.
6. (C) Prove the theorem of Mirsky for a finite partial order: the least number of antichains that cover $\alpha$ is $\operatorname{chainHeight}(\alpha)$. *Hint:* the sets $\{a : \operatorname{height} a = k\}$ are antichains by strict monotonicity.

### Notes and history

The Krull dimension has the name of Wolfgang Krull. In commutative algebra it is the supremum of the lengths of the chains of prime ideals of a ring. The theorem of Mirsky of Exercise 6 is the dual of the theorem of Dilworth, which covers a finite order by chains. The two conventions for the size of a chain, by elements and by steps, are both common in the books, and Mathlib keeps both in separate modules.

### Reference

<?reference?>
