---
title: Partial maps, binds and products of multisets
kind: theory
modules:
  - Mathlib.Data.Multiset.Defs
  - Mathlib.Data.Multiset.Filter
  - Mathlib.Data.Multiset.Bind
  - Mathlib.Data.Multiset.Sym
explains:
  E2: [Multiset.Pairwise, Multiset.pmap, Multiset.attach, Multiset.filterMap, Multiset.bind, Multiset.product, Multiset.sigma, Multiset.sym2]
  E1: auto
lower:
  Multiset.Pairwise: "a predicate of the API of Multiset; Multiset.nodup_iff_pairwise relates it to Multiset.Nodup"
  Multiset.pmap: "the form of Multiset.map for a function that is defined only on the elements of the multiset; Multiset.pmap_eq_map gives the usual map back"
  Multiset.attach: "the special case of Multiset.pmap with the constructor of the subtype; Multiset.attach_map_val gives the multiset back"
  Multiset.filterMap: "a combination of Multiset.filter and Multiset.map, by Multiset.filterMap_eq_map and Multiset.filterMap_eq_filter"
  Multiset.bind: "the join of a map, built from Multiset.join and Multiset.map; Multiset.card_bind counts it"
  Multiset.product: "the special case of Multiset.bind that gives all pairs; Multiset.card_product counts it"
  Multiset.sigma: "the dependent form of Multiset.product, with the count Multiset.card_sigma"
  Multiset.sym2: "the multiset of unordered pairs, the form for multisets of Finset.sym2; Multiset.card_sym2 counts it"
families: []
requires: [V01.C02, V03.C01]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Partial maps, binds and products of multisets

### Overview

Section 2 gives the map and the filter of a multiset. This section gives the operations that extend them. A partial map applies a function that is defined only on the elements of the multiset, such as $x \mapsto 1/x$ on a multiset with no $0$. The attach of a multiset is the same multiset, with each element seen as an element of the type of the members. A filter map applies a function that can fail, and keeps the values where it does not fail. The bind applies a function with values in multisets and adds the results. The product, the sigma multiset and the unordered pairs are special binds.

Each operation is defined on lists and passed to multisets, as in Section 1. The counts come from one rule: the card of a bind is the sum of the cards of the parts. The section also gives the predicate "pairwise related", which is the predicate Nodup of Section 2 for the relation $\ne$. Section 5 lists more API of the binds and the products, and Section 6 gives the type of unordered pairs.

### Definitions

In this section $s$ is a multiset of $\alpha$, $a ::_m s$ is the multiset $s$ with one more copy of $a$, and $|s|$ is the card of $s$.

**Definition (Pairwise).** Let $r$ be a relation on $\alpha$. The multiset $s$ is *pairwise related by* $r$ when some list $[a_1, \ldots, a_n]$ that represents $s$ has $r(a_i, a_j)$ for all $i < j$.

The definition chooses a list. For a symmetric relation, the choice does not matter, by the first proposition below. For the relation $\ne$, the predicate says that no element appears twice.

::: mathlib
`Multiset.Pairwise` · `Mathlib.Data.Multiset.Defs`

`Multiset.Pairwise r s` is `∃ l : List α, s = ↑l ∧ l.Pairwise r`. For a symmetric `r`, the rule `Multiset.pairwise_coe_iff_pairwise` removes the choice of the list. The form with $\ne$ is `Multiset.nodup_iff_pairwise`.

<?decl Multiset.Pairwise?>
:::

**Definition (Partial map).** Let $p$ be a predicate on $\alpha$ such that $p(a)$ holds for each $a \in s$, and let $f$ give a value $f(a, h) \in \beta$ for each $a$ and each proof $h$ of $p(a)$. The *partial map* of $f$ on $s$ is the multiset of the values $f(a, h_a)$ for the elements $a$ of $s$, with the multiplicities of $s$.

::: mathlib
`Multiset.pmap` · `Mathlib.Data.Multiset.Defs`

`Multiset.pmap f s H` takes `f : (a : α) → p a → β` and `H : ∀ a ∈ s, p a`. Its rules are `Multiset.mem_pmap`, `Multiset.card_pmap` and `Multiset.pmap_cons`. If `f` does not use the proof, it is the map, by `Multiset.pmap_eq_map`.

<?decl Multiset.pmap?>
:::

**Definition (Attach).** The *attach* of $s$ is the multiset of the type of the members of $s$ that has each element $a$ of $s$, as the pair of $a$ and a proof of $a \in s$, with the multiplicity of $a$ in $s$.

The attach is the partial map of the constructor $(a, h) \mapsto \langle a, h \rangle$ of the subtype, with the predicate $a \in s$. It is useful when a function needs the fact $a \in s$ to be defined, for example in a sum over $s$ of a function on the type of the members of $s$.

::: mathlib
`Multiset.attach` · `Mathlib.Data.Multiset.Defs`

`Multiset.attach s : Multiset {x // x ∈ s}` has each element, by `Multiset.mem_attach`, and the same card, by `Multiset.card_attach`. The map of the coercion gives `s` back, by `Multiset.attach_map_val`.

<?decl Multiset.attach?>
:::

**Definition (Filter map).** Let $f : \alpha \to \operatorname{Option} \beta$, so $f(a)$ is a value $\operatorname{some}(b)$ or the value $\operatorname{none}$. The *filter map* of $f$ on $s$ is the multiset of the $b$ with $f(a) = \operatorname{some}(b)$, for the elements $a$ of $s$, with the multiplicities of $s$.

::: mathlib
`Multiset.filterMap` · `Mathlib.Data.Multiset.Filter`

`Multiset.filterMap f s` has the rules `Multiset.filterMap_cons_none`, `Multiset.filterMap_cons_some` and `Multiset.mem_filterMap`. The map is the case `f = some ∘ g`, by `Multiset.filterMap_eq_map`, and the filter is the case of the function that gives `some a` when `p a` holds and `none` otherwise, by `Multiset.filterMap_eq_filter`.

<?decl Multiset.filterMap?>
:::

**Definition (Bind).** Let $f : \alpha \to \operatorname{Multiset} \beta$. The *bind* of $s$ along $f$ is the sum of the multisets $f(a)$, for the elements $a$ of $s$ with their multiplicities. So it is the join of the multiset $\operatorname{map}(f, s)$ of multisets.

::: mathlib
`Multiset.bind` · `Mathlib.Data.Multiset.Bind`

`Multiset.bind s f` is `(s.map f).join`, with `Multiset.zero_bind` and `Multiset.cons_bind`. On a list it is the flat map of lists, by `Multiset.coe_bind`. The bind with singletons is the map, by `Multiset.bind_singleton`.

<?decl Multiset.bind?>
:::

**Definition (Product and sigma).** For multisets $s$ of $\alpha$ and $t$ of $\beta$, the *product* $s \times t$ is the bind of $s$ along $a \mapsto \operatorname{map}((a, \cdot), t)$. For a family $t(a)$ of multisets of types $\sigma(a)$, the *sigma multiset* is the bind of $s$ along $a \mapsto \operatorname{map}(\langle a, \cdot \rangle, t(a))$, a multiset of dependent pairs.

::: mathlib
`Multiset.product` · `Mathlib.Data.Multiset.Bind`

`Multiset.product s t` is written `s ×ˢ t`. Its rules are `Multiset.mem_product`, `Multiset.cons_product` and `Multiset.card_product`, and Section 5 gives more of them.

<?decl Multiset.product?>
:::

::: mathlib
`Multiset.sigma` · `Mathlib.Data.Multiset.Bind`

`Multiset.sigma s t` takes `t : (a : α) → Multiset (σ a)`. Its rules are `Multiset.mem_sigma`, `Multiset.cons_sigma` and `Multiset.card_sigma`.

<?decl Multiset.sigma?>
:::

**Definition (Unordered pairs).** For the list $[a_1, \ldots, a_n]$, put the unordered pairs $\{a_i, a_j\}$ with $i \le j$ in a list. The *multiset of unordered pairs* of $s$ is the class of this list, for a list that represents $s$.

So the pairs $\{a, a\}$ of the diagonal are included, and a repeated element gives repeated pairs. A permutation of the list permutes the pairs and can exchange the two entries of a pair, which is the same unordered pair. So the multiset does not depend on the list.

::: mathlib
`Multiset.sym2` · `Mathlib.Data.Multiset.Sym`

`Multiset.sym2 s : Multiset (Sym2 α)` comes from the list form by `Multiset.sym2_coe`. Its rules are `Multiset.mem_sym2_iff` and `Multiset.sym2_cons`, and the count `Multiset.card_sym2` is the last proposition below. For a finset the form is `Finset.sym2`.

<?decl Multiset.sym2?>
:::

### Theorems and proofs

**Proposition (Pairwise for a symmetric relation).** Let $r$ be symmetric. If one list that represents $s$ is pairwise related by $r$, then each list that represents $s$ is. For the relation $\ne$, the multiset is pairwise related if and only if it is Nodup.

*Proof.* Let $l$ be pairwise related, and let $l'$ be a permutation of $l$. Two entries of $l'$ at places $i < j$ are two entries of $l$ at two different places, in one order or the other. So $r$ holds between them in one order, and by symmetry in both orders. For the second claim, a list is Nodup exactly when it is pairwise related by $\ne$, by the definition of Nodup for lists. $\square$

In Mathlib the two claims are `Multiset.pairwise_coe_iff_pairwise` and `Multiset.nodup_iff_pairwise`. For a symmetric $r$, `Multiset.Pairwise.forall` gives $r(a, b)$ for all $a \ne b$ in $s$.

**Proposition (Partial maps and attach).** The partial map and the attach keep the card: $|\operatorname{pmap}(f, s)| = |s|$ and $|\operatorname{attach}(s)| = |s|$. The map of the coercion sends $\operatorname{attach}(s)$ to $s$.

*Proof.* On a list, the partial map applies $f$ to each entry, so the length does not change. The attach is a partial map, so the same holds. For the last claim, the coercion sends the entry $\langle a, h \rangle$ of the attach back to $a$, at the same place of the list. $\square$

**Proposition (Filter maps).** The element $b$ is in the filter map of $f$ on $s$ if and only if $f(a) = \operatorname{some}(b)$ for some $a \in s$. The filter map of $a \mapsto \operatorname{some}(g(a))$ is the map of $g$.

*Proof.* By induction on $s$. For $a ::_m s$, the filter map adds $b$ when $f(a) = \operatorname{some}(b)$, and adds nothing when $f(a) = \operatorname{none}$. This gives the membership rule. If $f(a) = \operatorname{some}(g(a))$ for each $a$, each step adds $g(a)$, as the map does. $\square$

**Theorem (Membership and card of a bind).** Let $f : \alpha \to \operatorname{Multiset} \beta$. Then $b$ is in the bind of $s$ along $f$ if and only if $b \in f(a)$ for some $a \in s$, and
$$|\operatorname{bind}(s, f)| = \sum_{a \in s} |f(a)|,$$
where the sum counts each element of $s$ with its multiplicity.

*Proof.* Use induction on $s$. For $s = 0$ the bind is $0$, nothing is in it, and both sides of the count are $0$. For $a ::_m s$, the bind is $f(a) + \operatorname{bind}(s, f)$. An element of a sum of two multisets is in one of the two, and the card of a sum is the sum of the cards, by Section 1. So both claims for $a ::_m s$ follow from the claims for $s$. $\square$

**Corollary (Products and sigma).** $|s \times t| = |s| \cdot |t|$, and the sigma multiset has the card $\sum_{a \in s} |t(a)|$. A pair $(a, b)$ is in $s \times t$ if and only if $a \in s$ and $b \in t$.

*Proof.* The product is the bind along $a \mapsto \operatorname{map}((a, \cdot), t)$, and each of these multisets has the card $|t|$, because a map keeps the card. So the theorem gives $\sum_{a \in s} |t| = |s| \cdot |t|$. The sigma multiset is the same with $|t(a)|$. For the membership, the pair $(a, b)$ is in $\operatorname{map}((a', \cdot), t)$ if and only if $a = a'$ and $b \in t$. $\square$

**Proposition (Count of the unordered pairs).** $|\operatorname{sym2}(s)| = \binom{|s| + 1}{2}$.

*Proof.* Use induction on $s$. For $s = 0$ both sides are $0$. For $a ::_m s$ with $|s| = n$, the pairs that contain the new copy of $a$ are the $n + 1$ pairs $\{a, b\}$ for $b$ in $a ::_m s$, and the other pairs are the pairs of $s$. So the card is $(n + 1) + \binom{n + 1}{2} = \binom{n + 2}{2}$, by the rule of Pascal. $\square$

The count is the number of multisets of size $2$ from $n$ kinds, which Section 6 gives for the type `Sym2 α`. Its form for finsets with no repeated element is the count of the edges of a complete graph with loops.

### Examples

**Example (Attach).** Let $s = \{1, 2, 2\}$ in $\mathbb{N}$. The attach of $s$ is the multiset $\{\langle 1, h_1 \rangle, \langle 2, h_2 \rangle, \langle 2, h_2 \rangle\}$ of the type of the members of $s$, where $h_1$ and $h_2$ are proofs of $1 \in s$ and $2 \in s$. Its card is $3$, and the coercion gives back $\{1, 2, 2\}$.

**Example (A partial map).** Let $s = \{1, 2, 4\}$ in $\mathbb{N}$, with the predicate $p(a)$: $a \ne 0$. The predecessor $f(a, h) = a - 1$, with a proof $h$ of $a \ne 0$, is defined on the elements of $s$. The partial map is $\{0, 1, 3\}$. Here $f$ does not need $h$ for its value, so the partial map is also the map of $a \mapsto a - 1$.

**Example (A filter map).** Let $f(n) = \operatorname{some}(n / 2)$ for an even $n$ and $f(n) = \operatorname{none}$ for an odd $n$. For $s = \{1, 2, 4, 4, 5\}$, the filter map is $\{1, 2, 2\}$. It drops the odd elements and halves the even ones, so it is the map of the halving after the filter of the even numbers.

**Example (A bind).** Let $f(a) = \{0, 1, \ldots, a - 1\}$ and $s = \{1, 2, 3\}$. The bind of $s$ along $f$ is $\{0\} + \{0, 1\} + \{0, 1, 2\} = \{0, 0, 0, 1, 1, 2\}$. Its card is $1 + 2 + 3 = 6$, as the theorem says.

**Example (Products and pairs).** Let $s = \{1, 1, 2\}$ and $t = \{3, 4\}$. The product $s \times t$ is $\{(1, 3), (1, 4), (1, 3), (1, 4), (2, 3), (2, 4)\}$, with $3 \cdot 2 = 6$ elements. The unordered pairs of $\{1, 2, 3\}$ are $\{1, 1\}$, $\{1, 2\}$, $\{1, 3\}$, $\{2, 2\}$, $\{2, 3\}$ and $\{3, 3\}$, and $\binom{4}{2} = 6$.

**Counterexample (Pairwise for a relation that is not symmetric).** Let $s = \{1, 2\}$ and let $r$ be $<$ on $\mathbb{N}$. The list $[1, 2]$ is pairwise related, so $s$ is pairwise related by $<$. The list $[2, 1]$ represents the same multiset and is not pairwise related. So for a relation that is not symmetric, the predicate depends on a choice of the list, and the first proposition fails.

### The library around it

- `Multiset.Pairwise`: the predicate "pairwise related", with `Multiset.pairwise_zero`, `Multiset.pairwise_coe_iff_pairwise`, `Multiset.Pairwise.forall` and `Multiset.nodup_iff_pairwise`.
- `Multiset.pmap`: the partial map, with `Multiset.mem_pmap`, `Multiset.card_pmap`, `Multiset.pmap_eq_map`, `Multiset.map_pmap` and `Multiset.Nodup.pmap`.
- `Multiset.attach`: the attach, with `Multiset.mem_attach`, `Multiset.card_attach`, `Multiset.attach_map_val`, `Multiset.attach_cons` and `Multiset.nodup_attach`.
- `Multiset.filterMap`: the filter map, with `Multiset.mem_filterMap`, `Multiset.map_filterMap`, `Multiset.filterMap_filterMap` and `Multiset.Nodup.filterMap`.
- `Multiset.bind`: the bind, with `Multiset.mem_bind`, `Multiset.card_bind`, `Multiset.count_bind`, `Multiset.bind_assoc` and `Multiset.prod_bind`.
- `Multiset.product`: the product, with `Multiset.mem_product`, `Multiset.card_product`, `Multiset.product_singleton` and `Multiset.Nodup.product`.
- `Multiset.sigma`: the sigma multiset, with `Multiset.mem_sigma`, `Multiset.card_sigma` and `Multiset.Nodup.sigma`.
- `Multiset.sym2`: the unordered pairs, with `Multiset.mem_sym2_iff`, `Multiset.card_sym2`, `Multiset.sym2_map`, `Multiset.sym2_mono` and `Multiset.Nodup.sym2`.

### Exercises

1. (A) Compute the bind of $\{2, 3\}$ along $a \mapsto \{a, a + 1\}$, and check its card.
2. (A) Compute $\{1, 2\} \times \{1, 1\}$ and the unordered pairs of $\{1, 1, 2\}$, and check the two counts.
3. (A) Prove that the bind of $s$ along $a \mapsto \{a\}$ is $s$.
4. (B) Prove that the count of $(a, b)$ in $s \times t$ is the product of the count of $a$ in $s$ and the count of $b$ in $t$.
5. (B) Prove that if $s$ and $t$ are Nodup, then $s \times t$ is Nodup. Use the first proposition and the membership rule of the product.
6. (B) Write the filter of a predicate $p$ as a filter map, and prove the equality by induction on $s$.
7. (C) Prove that the bind is associative: the bind of $\operatorname{bind}(s, f)$ along $g$ is the bind of $s$ along $a \mapsto \operatorname{bind}(f(a), g)$.

### Notes and history

The bind is the operation of the monad of multisets, as for lists and for sets. The partial map and the attach have no counterpart in a textbook, where a function is applied to the elements of a set with no proof. In Lean a function on a subtype needs the proof of membership, and these two operations supply it.

### Reference

<?reference?>
