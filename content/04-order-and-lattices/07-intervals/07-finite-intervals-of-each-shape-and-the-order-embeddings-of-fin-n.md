---
title: Finite intervals of each shape and the order embeddings of Fin n
kind: theory
modules:
  - Mathlib.Order.Interval.Finset.Defs
  - Mathlib.Order.Interval.Multiset
  - Mathlib.Order.Fin.Basic
explains:
  E2: [Finset.Ico, Finset.Ioc, Finset.Ioo, Finset.Ici, Finset.Iic, Finset.Ioi, Finset.Iio, Finset.uIcc, LocallyFiniteOrderBot, LocallyFiniteOrderTop, Multiset.Icc, Multiset.Ico, Multiset.Ioc, Multiset.Ioo, Multiset.Ici, Multiset.Ioi, Multiset.Iic, Multiset.Iio, Fin.valOrderEmb, Fin.orderIsoSubtype, Fin.castOrderIso, Fin.castSuccOrderEmb, Fin.succOrderEmb, Fin.revOrderIso]
  E1: auto
lower:
  Finset.Ico: "the half-open form of Finset.Icc in a LocallyFiniteOrder, with the right end removed"
  Finset.Ioc: "the half-open form of Finset.Icc in a LocallyFiniteOrder, with the left end removed"
  Finset.Ioo: "the open form of Finset.Icc in a LocallyFiniteOrder, with both ends removed"
  Finset.Ici: "the finset form of Set.Ici in a LocallyFiniteOrderTop, the ray analogue of Finset.Icc"
  Finset.Iic: "the finset form of Set.Iic in a LocallyFiniteOrderBot, the ray analogue of Finset.Icc"
  Finset.Ioi: "the finset form of Set.Ioi in a LocallyFiniteOrderTop, the ray analogue of Finset.Ico"
  Finset.Iio: "the finset form of Set.Iio in a LocallyFiniteOrderBot, the ray analogue of Finset.Ico"
  Finset.uIcc: "Finset.Icc applied to the infimum and the supremum of the two ends, the finset form of Set.uIcc"
  LocallyFiniteOrderBot: "the variant of LocallyFiniteOrder for the rays that go down, Set.Iic and Set.Iio"
  LocallyFiniteOrderTop: "the variant of LocallyFiniteOrder for the rays that go up, Set.Ici and Set.Ioi"
  Multiset.Icc: "the underlying multiset of Finset.Icc"
  Multiset.Ico: "the underlying multiset of Finset.Ico"
  Multiset.Ioc: "the underlying multiset of Finset.Ioc"
  Multiset.Ioo: "the underlying multiset of Finset.Ioo"
  Multiset.Ici: "the underlying multiset of Finset.Ici"
  Multiset.Ioi: "the underlying multiset of Finset.Ioi"
  Multiset.Iic: "the underlying multiset of Finset.Iic"
  Multiset.Iio: "the underlying multiset of Finset.Iio"
  Fin.valOrderEmb: "the coercion of Fin n to the natural numbers as an OrderEmbedding, the bundled form of the order of Fin n"
  Fin.orderIsoSubtype: "the corestriction of Fin.valOrderEmb to its image, an OrderIso with the subtype of the i below n"
  Fin.castOrderIso: "the transport of Fin n along an equality n = m, as an OrderIso"
  Fin.castSuccOrderEmb: "the inclusion of Fin n into Fin (n + 1) as an OrderEmbedding, by OrderEmbedding.ofStrictMono"
  Fin.succOrderEmb: "the shift by one of Fin n into Fin (n + 1) as an OrderEmbedding, by OrderEmbedding.ofStrictMono"
  Fin.revOrderIso: "the reversal of Fin n as an OrderIso from the order dual, an instance of an antitone involution"
families: []
requires: [V04.C01, V04.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Finite intervals of each shape and the order embeddings of Fin n

### Overview

Section 2 of this chapter defines a locally finite order: an order in which each closed interval $[a, b]$ is finite and is given as a finite set `Finset.Icc a b`. A computation with finite sums needs the other shapes of intervals as well. The sum $\sum_{i = 0}^{n - 1} f(i)$ runs over $[0, n)$, a sum over $0 < i \le n$ runs over $(0, n]$, and a sum over the predecessors of an element runs over a ray. This section defines these finite sets, proves that they exist in each locally finite order, and gives the two classes that are needed for the rays.

The second part of the section studies the simplest locally finite order, the type $\mathrm{Fin}\ n$ of the natural numbers below $n$. Its order is the order of $\mathbb{N}$, so the inclusion into $\mathbb{N}$ is an order embedding, and its image is the finite interval $[0, n)$. The usual maps between the types $\mathrm{Fin}\ n$ are strictly monotone, and the section proves that each of them is an order embedding or an order isomorphism. These maps are the tools that move a statement about the intervals of $\mathbb{N}$ to a statement about $\mathrm{Fin}\ n$, and the converse.

The two parts meet in one fact: $\mathrm{Fin}\ n$ is order isomorphic to the ray $\{i \in \mathbb{N} \mid i < n\}$, which is the finite interval `Finset.Iio n`.

### Definitions

Let $\alpha$ be a preorder.

**Definition (Finite intervals of each shape).** Let $\alpha$ be locally finite and let $a, b \in \alpha$. The finite sets `Finset.Ico a b`, `Finset.Ioc a b` and `Finset.Ioo a b` are the finite sets whose elements are the elements of $[a, b)$, $(a, b]$ and $(a, b)$. They are the finset forms of the set intervals of Section 1, and the membership rules are the same: $x \in [a, b)$ exactly when $a \le x$ and $x < b$.

The class `LocallyFiniteOrder` has a field for each of the four bounded shapes, so these finite sets come with the class. Its constructor `LocallyFiniteOrder.ofIcc` builds the three other shapes from `Finset.Icc` by removing the ends.

::: mathlib
`Finset.Ico` · `Mathlib.Order.Interval.Finset.Defs`

The half-open interval needs `[Preorder α] [LocallyFiniteOrder α]`. The lemma `Finset.mem_Ico` gives the membership rule, `Finset.coe_Ico` says that the coercion to a set is `Set.Ico a b`, and `Finset.Ico_self` says that `Finset.Ico a a` is empty.

<?decl Finset.Ico?>
:::

The other two bounded shapes have the same form and the same lemmas.

- `Finset.Ioc`: the finite set of the $x$ with $a < x \le b$, with the membership rule `Finset.mem_Ioc`.
- `Finset.Ioo`: the finite set of the $x$ with $a < x < b$, with the membership rule `Finset.mem_Ioo`.

**Definition (Locally finite rays).** The order $\alpha$ is *locally finite below* if each ray $(-\infty, b]$ is finite. It is *locally finite above* if each ray $[a, \infty)$ is finite. In the first case the rays $(-\infty, b]$ and $(-\infty, b)$ are finite sets `Finset.Iic b` and `Finset.Iio b`. In the second case the rays $[a, \infty)$ and $(a, \infty)$ are finite sets `Finset.Ici a` and `Finset.Ioi a`.

The order $\mathbb{N}$ is locally finite below, but not above: the ray $[0, \infty)$ is all of $\mathbb{N}$. The order $\mathbb{Z}$ is locally finite but neither locally finite below nor above. So these are separate classes, and a lemma about a ray must ask for the right one.

::: mathlib
`LocallyFiniteOrderBot` · `Mathlib.Order.Interval.Finset.Defs`

The class has the data `finsetIic` and `finsetIio` and the two membership fields, such as `LocallyFiniteOrderBot.finset_mem_Iic`. A locally finite order with a bottom element has an instance by `LocallyFiniteOrder.toLocallyFiniteOrderBot`, with $(-\infty, b] = [\bot, b]$ (`Finset.Iic_eq_Icc`).

<?decl LocallyFiniteOrderBot?>
:::

::: mathlib
`LocallyFiniteOrderTop` · `Mathlib.Order.Interval.Finset.Defs`

The dual class, with the data `finsetIci` and `finsetIoi`. A locally finite order with a top element has an instance, and then $[a, \infty) = [a, \top]$ (`Finset.Ici_eq_Icc`).

<?decl LocallyFiniteOrderTop?>
:::

The four rays are the finite sets of the two classes.

- `Finset.Ici`: in a `LocallyFiniteOrderTop`, the finite set of the $x$ with $a \le x$, with the rules `Finset.mem_Ici` and `Finset.coe_Ici`.
- `Finset.Ioi`: in a `LocallyFiniteOrderTop`, the finite set of the $x$ with $a < x$, with the rule `Finset.mem_Ioi`.
- `Finset.Iic`: in a `LocallyFiniteOrderBot`, the finite set of the $x$ with $x \le b$, with the rules `Finset.mem_Iic` and `Finset.coe_Iic`.
- `Finset.Iio`: in a `LocallyFiniteOrderBot`, the finite set of the $x$ with $x < b$, with the rule `Finset.mem_Iio`.

**Definition (Unordered finite interval).** Let $\alpha$ be a locally finite lattice. The *unordered interval* of $a$ and $b$ is the finite set $[a \sqcap b, a \sqcup b]$. It is the finset form of the unordered interval of Section 2. Its value does not change when $a$ and $b$ are exchanged, so it is the right interval when the order of the ends is not known.

::: mathlib
`Finset.uIcc` · `Mathlib.Order.Interval.Finset.Defs`

The definition is `Finset.Icc (a ⊓ b) (a ⊔ b)`. The rule `Finset.mem_uIcc` gives the membership, `Finset.coe_uIcc` gives the set `Set.uIcc a b`, and `Finset.uIcc_comm` exchanges the ends. If $a \le b$, then `Finset.uIcc_of_le` gives `Finset.Icc a b`.

<?decl Finset.uIcc?>
:::

**Definition (Multiset intervals).** For each of the eight shapes, the *multiset interval* is the finite set of the same shape, seen as a multiset. A multiset can contain an element more than once. The multiset interval has no repeated element, but its image under a map that is not injective keeps the repetitions, and a finite set does not.

- `Multiset.Icc`: the multiset of `Finset.Icc a b`. It has no repeated element by `Multiset.nodup_Icc`, and it is $0$ exactly when $a \not\le b$, by `Multiset.Icc_eq_zero_iff`.
- `Multiset.Ico`: the multiset of `Finset.Ico a b`. It is $0$ exactly when $a \not< b$, by `Multiset.Ico_eq_zero_iff`.
- `Multiset.Ioc`: the multiset of `Finset.Ioc a b`.
- `Multiset.Ioo`: the multiset of `Finset.Ioo a b`.
- `Multiset.Ici`: the multiset of `Finset.Ici a`, in a `LocallyFiniteOrderTop`.
- `Multiset.Ioi`: the multiset of `Finset.Ioi a`, in a `LocallyFiniteOrderTop`.
- `Multiset.Iic`: the multiset of `Finset.Iic b`, in a `LocallyFiniteOrderBot`.
- `Multiset.Iio`: the multiset of `Finset.Iio b`, in a `LocallyFiniteOrderBot`.

Each definition is the field `val` of the finite set, for example `Multiset.Icc a b = (Finset.Icc a b).val`, and the membership rule `Multiset.mem_Icc` is the rule of the finite set.

**Definition (The order of Fin n).** For $n \in \mathbb{N}$, the type $\mathrm{Fin}\ n$ has the elements $0, 1, \dots, n - 1$, and $i \le j$ in $\mathrm{Fin}\ n$ when $i \le j$ as natural numbers. The *value map* $\mathrm{val} : \mathrm{Fin}\ n \to \mathbb{N}$ sends $i$ to the natural number $i$.

The order of $\mathrm{Fin}\ n$ is defined from the value map, and this is the reason that each order property of $\mathrm{Fin}\ n$ comes from a property of $\mathbb{N}$.

The six maps of the next part have bundled forms in Mathlib.

- `Fin.valOrderEmb`: the value map $\mathrm{Fin}\ n \to \mathbb{N}$ as an order embedding.
- `Fin.orderIsoSubtype`: the order isomorphism from $\mathrm{Fin}\ n$ to the subtype of the $i \in \mathbb{N}$ with $i < n$.
- `Fin.castOrderIso`: for $n = m$, the order isomorphism $\mathrm{Fin}\ n \simeq_o \mathrm{Fin}\ m$ that keeps the value.
- `Fin.castSuccOrderEmb`: the order embedding $\mathrm{Fin}\ n \hookrightarrow_o \mathrm{Fin}\ (n + 1)$ that keeps the value.
- `Fin.succOrderEmb`: the order embedding $\mathrm{Fin}\ n \hookrightarrow_o \mathrm{Fin}\ (n + 1)$ that sends $i$ to $i + 1$.
- `Fin.revOrderIso`: the order isomorphism from the dual $(\mathrm{Fin}\ n)^{\mathrm{op}}$ to $\mathrm{Fin}\ n$ that sends $i$ to $n - 1 - i$.

### Theorems and proofs

**Proposition.** Let $\alpha$ be a locally finite partial order and let $a, b \in \alpha$. Then $[a, b) = [a, b] \setminus \{b\}$, $(a, b] = [a, b] \setminus \{a\}$ and $(a, b) = [a, b] \setminus \{a, b\}$.

*Proof.* In a partial order, $x < b$ holds exactly when $x \le b$ and $x \ne b$. So $x \in [a, b)$ exactly when $x \in [a, b]$ and $x \ne b$. The other two equalities are the same argument at the left end, and at both ends. $\square$

So in a partial order the closed intervals determine the other shapes. This is why `LocallyFiniteOrder.ofIcc` needs only `Finset.Icc`. The finset forms of the proposition are `Finset.Icc_erase_right`, `Finset.Icc_erase_left` and `Finset.Icc_sdiff_both`. In a preorder the proposition is false: if $a \le b$, $b \le c$ and $c \le b$ with $b \ne c$, then $c \in [a, b] \setminus \{b\}$ but $c \notin [a, b)$.

**Proposition.** Let $\alpha$ be a locally finite order with a bottom element $\bot$. Then $\alpha$ is locally finite below, and $(-\infty, b] = [\bot, b]$ for each $b$. Dually, a locally finite order with a top element is locally finite above.

*Proof.* Each $x$ satisfies $\bot \le x$. So $x \le b$ holds exactly when $\bot \le x \le b$, and the ray $(-\infty, b]$ is the finite interval $[\bot, b]$. In the same way $(-\infty, b) = [\bot, b)$. $\square$

This gives the instances `LocallyFiniteOrder.toLocallyFiniteOrderBot` and its dual for $\mathbb{N}$ and for each $\mathrm{Fin}\ (n + 1)$. The order $\mathbb{Z}$ has no bottom element, and no ray $(-\infty, b]$ of $\mathbb{Z}$ is finite.

**Proposition.** Let $f : \alpha \to \beta$ be a strictly monotone map from a linear order to a preorder. Then $f(x) \le f(y)$ holds exactly when $x \le y$. So $f$ is injective, and $f$ is an order embedding.

*Proof.* If $x \le y$, then $x = y$ or $x < y$, and in both cases $f(x) \le f(y)$. Conversely, suppose that $f(x) \le f(y)$ and not $x \le y$. Since $\alpha$ is linear, $y < x$, so $f(y) < f(x)$. This contradicts $f(x) \le f(y)$. Injectivity follows: if $f(x) = f(y)$, then $x \le y$ and $y \le x$. $\square$

The proposition is `StrictMono.le_iff_le`, and `OrderEmbedding.ofStrictMono` builds the bundled order embedding. The maps of $\mathrm{Fin}\ n$ below are built in this way.

**Proposition.** The value map $\mathrm{Fin}\ n \to \mathbb{N}$ is an order embedding, and its image is the finite interval $\{i \in \mathbb{N} \mid i < n\} = [0, n)$. So $\mathrm{Fin}\ n$ is order isomorphic to this interval of $\mathbb{N}$.

*Proof.* The order of $\mathrm{Fin}\ n$ is defined by $i \le j$ exactly when $\mathrm{val}(i) \le \mathrm{val}(j)$. So the value map is an order embedding by definition. Each element of $\mathrm{Fin}\ n$ has a value below $n$, and each $k < n$ is the value of the element $k$ of $\mathrm{Fin}\ n$. So the image is $[0, n)$, and the value map is a bijection onto its image that keeps and reflects the order. $\square$

The bundled maps are `Fin.valOrderEmb` and `Fin.orderIsoSubtype`. The proposition moves the intervals of $\mathrm{Fin}\ n$ into $\mathbb{N}$: `Fin.map_valEmbedding_Iic` says that the image of the ray $(-\infty, b]$ of $\mathrm{Fin}\ n$ is the ray $(-\infty, b]$ of $\mathbb{N}$. Then the size of the ray is $b + 1$, by `Fin.card_Iic`.

**Proposition.** The maps $i \mapsto i$ and $i \mapsto i + 1$ from $\mathrm{Fin}\ n$ to $\mathrm{Fin}\ (n + 1)$ are order embeddings. If $n = m$, the map $i \mapsto i$ from $\mathrm{Fin}\ n$ to $\mathrm{Fin}\ m$ is an order isomorphism.

*Proof.* Both maps on $\mathrm{Fin}\ n$ are strictly monotone, because the value map is an order embedding and $i < j$ implies $i + 1 < j + 1$ in $\mathbb{N}$. The type $\mathrm{Fin}\ n$ is linear, so the proposition about strictly monotone maps applies. If $n = m$, the map $i \mapsto i$ keeps the value, and its inverse is the same map from $\mathrm{Fin}\ m$ to $\mathrm{Fin}\ n$. Both keep the order, because the order is the order of the values. $\square$

**Proposition.** The map $r(i) = n - 1 - i$ on $\mathrm{Fin}\ n$ reverses the order: $i \le j$ exactly when $r(j) \le r(i)$. So $r$ is an order isomorphism from $(\mathrm{Fin}\ n)^{\mathrm{op}}$ to $\mathrm{Fin}\ n$.

*Proof.* For $i, j < n$, the inequality $n - 1 - j \le n - 1 - i$ holds exactly when $i \le j$, since the subtraction does not truncate. The map $r$ is its own inverse: $n - 1 - (n - 1 - i) = i$. So $r$ is a bijection, and it reverses the order in both directions. A bijection that reverses the order is an order isomorphism from the dual. $\square$

The isomorphism `Fin.revOrderIso` swaps the rays: the ray $[a, \infty)$ of $\mathrm{Fin}\ n$ is the image of the ray $(-\infty, r(a)]$ under $r$. With `Fin.card_Iic` this gives the size $n - a$ of $[a, \infty)$, which is `Fin.card_Ici`.

### Examples

**Example (The intervals of $\mathbb{N}$).** In $\mathbb{N}$, take $a = 2$ and $b = 5$. Then `Finset.Icc 2 5` is $\{2, 3, 4, 5\}$, `Finset.Ico 2 5` is $\{2, 3, 4\}$, `Finset.Ioc 2 5` is $\{3, 4, 5\}$ and `Finset.Ioo 2 5` is $\{3, 4\}$. The sizes are $4$, $3$, $3$ and $2$, and they agree with $b + 1 - a$, $b - a$, $b - a$ and $b - a - 1$. The ray `Finset.Iio 5` is $\{0, 1, 2, 3, 4\}$, which is `Finset.range 5` by `Nat.Iio_eq_range`. The ray `Finset.Ici 2` does not exist, because $\mathbb{N}$ has no instance `LocallyFiniteOrderTop`: the set $\{2, 3, 4, \dots\}$ is infinite.

**Example (An unordered interval of $\mathbb{Z}$).** In $\mathbb{Z}$, the unordered interval of $3$ and $-1$ is $[\min(3, -1), \max(3, -1)] = [-1, 3] = \{-1, 0, 1, 2, 3\}$. It has $5 = |3 - (-1)| + 1$ elements. The closed interval `Finset.Icc 3 (-1)` is empty, because $3 \not\le -1$. So in a sum $\sum_{i} f(i)$ between two integers in an unknown order, the unordered interval gives the expected set.

**Example (A multiset keeps the repetitions).** The finite interval $[0, 6)$ of $\mathbb{N}$ has the image $\{0, 1, 2\}$ under $x \mapsto x \bmod 3$. As a multiset, the image of `Multiset.Ico 0 6` is $\{0, 1, 2, 0, 1, 2\}$, in which each residue has the multiplicity $2$. So the multiset form counts that each residue class meets $[0, 6)$ twice, and the finite set loses this information.

**Example (The reversal of $\mathrm{Fin}\ 4$).** The map $r$ on $\mathrm{Fin}\ 4$ sends $0, 1, 2, 3$ to $3, 2, 1, 0$. The ray $[1, \infty) = \{1, 2, 3\}$ has the image $\{2, 1, 0\} = (-\infty, 2]$, and $2 = r(1)$. Its size is $4 - 1 = 3$.

### The library around it

The file `Mathlib.Order.Interval.Finset.Defs` also gives the instances for the order dual: in $\alpha^{\mathrm{op}}$ the closed interval $[a, b]$ is the interval $[b, a]$ of $\alpha$, and a `LocallyFiniteOrderBot` on $\alpha$ gives a `LocallyFiniteOrderTop` on the dual. The constructions for products, for `WithTop α` and for subtypes are also in the file, and `LocallyFiniteOrder.ofFiniteIcc` makes a locally finite order from the finiteness of the set intervals, without computation. The rules that compare the shapes are in `Mathlib.Order.Interval.Finset.Basic`, which Section 4 describes, for example `Finset.card_Ico_eq_card_Icc_sub_one`.

The file `Mathlib.Order.Fin.Basic` proves the basic order facts of $\mathrm{Fin}\ n$ with the value map. The strict monotonicity of the two embeddings into $\mathrm{Fin}\ (n + 1)$ is `Fin.strictMono_castSucc` and `Fin.strictMono_succ`, and `Fin.coe_castSuccOrderEmb` and `Fin.coe_succOrderEmb` say that the bundled maps have the expected values. For the isomorphism of an equality, `Fin.castOrderIso_refl` handles $n = n$ and `Fin.symm_castOrderIso` gives the inverse. The value of `Fin.orderIsoSubtype` is given by `Fin.orderIsoSubtype_apply`. Section 3 of this chapter describes the other order embeddings of $\mathrm{Fin}\ n$, the isomorphisms of tuples and the intervals of $\mathrm{Fin}\ n$, and proves that an order isomorphism between two types $\mathrm{Fin}\ n$ and $\mathrm{Fin}\ m$ keeps the values.

### Exercises

1. (A) List the elements of `Finset.Ioc 3 7`, `Finset.Ioo 3 7` and `Finset.Iic 3` in $\mathbb{N}$, and check the sizes with the formulas of the first example.
2. (A) In the lattice of the subsets of $\{1, 2, 3\}$, compute the unordered interval of $\{1\}$ and $\{2\}$, and its number of elements.
3. (A) Show that $\mathbb{Z}$ is not locally finite below. *Hint:* find an infinite ray.
4. (B) Let $\alpha$ be a linear order and let $a \le b$. Show that the ray $(-\infty, b)$ is the disjoint union of the ray $(-\infty, a)$ and the interval $[a, b)$. Deduce a formula for the size of `Finset.Iio b` when $\alpha$ is locally finite and locally finite below.
5. (B) Show that the image of the ray $(-\infty, b)$ of $\mathrm{Fin}\ n$ under the value map is the ray $(-\infty, b)$ of $\mathbb{N}$, and deduce that it has $b$ elements.
6. (B) Let $n \ge 1$. Show that the image of the map $i \mapsto i$ from $\mathrm{Fin}\ n$ to $\mathrm{Fin}\ (n + 1)$ contains each element except $n$, and that the image of $i \mapsto i + 1$ contains each element except $0$.
7. (B) Let $r$ be the reversal of $\mathrm{Fin}\ n$. Show that $r$ sends the interval $[a, b]$ onto the interval $[r(b), r(a)]$, and deduce that both have $b + 1 - a$ elements for $a \le b$.
8. (C) Let $\alpha$ be a linear order in which each ray $(-\infty, b]$ is finite. Show that $\alpha$ is order isomorphic to $\mathbb{N}$ or to $\mathrm{Fin}\ n$ for some $n$. *Hint:* send $b$ to the number of elements of $(-\infty, b)$.

### Notes and history

Locally finite orders are the orders of the incidence algebras of combinatorics, where a function of two variables is summed over the intervals $[a, b]$. The Möbius function of a locally finite order is defined in this way, and the classical Möbius function of number theory is the case of the divisibility order on the positive integers. The type $\mathrm{Fin}\ n$ is the standard finite set of size $n$ of type theory, and its order is the order of the first $n$ natural numbers.

### Reference

<?reference?>
