---
title: Finite types and Fin
kind: theory
modules:
  - Mathlib.Data.Fintype.EquivFin
explains:
  E3: [Fintype.equivFin, Fintype.equivOfCardEq]
  E2: [Fintype.truncEquivFin, Fintype.truncEquivOfCardEq]
  E1: auto
lower:
  Fintype.truncEquivFin: "the computable form in Trunc of Fintype.equivFin, which this section treats at E3"
  Fintype.truncEquivOfCardEq: "the computable form in Trunc of Fintype.equivOfCardEq, which this section treats at E3"
families: []
requires: [V03.C02, V03.C04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Finite types and Fin

### Overview

In a textbook, a set has $n$ elements when it is in bijection with $\{1, \ldots, n\}$. In Mathlib the card of a finite type is defined in a different way: it is the card of the finset of all elements, as in Chapter 4, Section 1. This section proves that the two ideas agree. A finite type $\alpha$ with $n$ elements has a bijection $\alpha \to \mathrm{Fin}\ n$, where $\mathrm{Fin}\ n$ is the type of the natural numbers $i < n$. Such a bijection is a *listing* of $\alpha$.

A listing is not unique: a type with $n$ elements has $n!$ of them. So a definition that gives "the" listing must make a choice. Mathlib does this in two steps. First it gives the class of all listings as one value in `Trunc`, a quotient in which all elements are equal. A program can compute this value. Then it takes one listing out of the class with the axiom of choice. The result, `Fintype.equivFin`, is the bijection that most proofs use.

The second main result is that the card is the only invariant of a finite type: two finite types are in bijection if and only if they have the same card. Mathlib gives a chosen bijection as `Fintype.equivOfCardEq`.

### Definitions

In this section $\alpha$ and $\beta$ are finite types, and $|\alpha|$ is the card of $\alpha$.

**Definition (Listing).** Let $|\alpha| = n$. A *listing* of $\alpha$ is a bijection $e : \alpha \to \mathrm{Fin}\ n$.

A listing puts the elements of $\alpha$ in a row: $e^{-1}(0), e^{-1}(1), \ldots, e^{-1}(n - 1)$. With it, a statement about $\alpha$ becomes a statement about the numbers $0$ to $n - 1$, and a proof can use induction on $n$ or the order of $\mathbb{N}$. The theorem on listings below proves that each finite type has a listing.

**Definition (Truncation).** For a type $X$, the *truncation* of $X$ is the quotient of $X$ by the relation that relates any two elements. If $X$ is empty, the truncation is empty. If $X$ is not empty, the truncation has exactly one element.

The truncation keeps the fact that $X$ has an element, but it forgets which element. A function on the truncation is a function $g$ on $X$ with $g(x) = g(y)$ for all $x$ and $y$. In Lean the truncation is `Trunc X`, with the map `Trunc.mk`, the rule `Trunc.lift` for a function with equal values, and `Trunc.out`, which picks an element with the axiom of choice and is not computable.

**Definition (The class of the listings).** Let $\alpha$ have decidable equality. The *class of the listings* of $\alpha$ is the element of the truncation of the type of the bijections $\alpha \to \mathrm{Fin}\ |\alpha|$ that the proof of the theorem on listings computes.

::: mathlib
`Fintype.truncEquivFin` · `Mathlib.Data.Fintype.EquivFin`

`Fintype.truncEquivFin α : Trunc (α ≃ Fin (Fintype.card α))` needs `[DecidableEq α]` and `[Fintype α]`. The definition is computable. For a type without decidable equality, `Fintype.truncFinBijection` gives the class of the bijective maps from `Fin (Fintype.card α)` to `α`.

<?decl Fintype.truncEquivFin?>
:::

**Definition (The listing of Mathlib).** The *chosen listing* of $\alpha$ is a listing $\alpha \to \mathrm{Fin}\ |\alpha|$ that the axiom of choice takes out of the class of the listings.

This definition gives one listing for each finite type, with no hypothesis on equality. A proof can use it when it needs some listing and the choice does not matter. The value of the chosen listing at a given element is not known, so a proof must not depend on it.

::: mathlib
`Fintype.equivFin` · `Mathlib.Data.Fintype.EquivFin`

`Fintype.equivFin α : α ≃ Fin (Fintype.card α)` needs only `[Fintype α]`. It is `(Fintype.truncEquivFin α).out`, with the decidable equality of `Classical.decEq α`, and it is a noncomputable definition. For a card that is equal to a given $n$, the form is `Fintype.equivFinOfCardEq`, and for the class `Finite` with `Nat.card` it is `Finite.equivFin`.

<?decl Fintype.equivFin?>
:::

**Definition (The bijection of Mathlib for two types of the same card).** Let $|\alpha| = |\beta|$. The *chosen bijection* $\alpha \to \beta$ is a bijection that the axiom of choice takes out of the class of the maps $g^{-1} \circ f$, where $f$ is a listing of $\alpha$ and $g$ is a listing of $\beta$.

::: mathlib
`Fintype.equivOfCardEq` · `Mathlib.Data.Fintype.EquivFin`

`Fintype.equivOfCardEq (h : Fintype.card α = Fintype.card β) : α ≃ β` is a noncomputable definition. It is `Trunc.out` of `Fintype.truncEquivOfCardEq h`, the computable class in `Trunc (α ≃ β)`, which needs `[DecidableEq α]` and `[DecidableEq β]`. Mathlib builds the class with `Trunc.bind` and `Trunc.map` from the classes of the listings of $\alpha$ and $\beta$.

<?decl Fintype.equivOfCardEq?>
:::

### Theorems and proofs

**Lemma (Positions in a list).** Let $l = [a_0, a_1, \ldots, a_{n-1}]$ be a list of elements of $\alpha$ with no repeated element, which contains each element of $\alpha$. Then the map $p : \mathrm{Fin}\ n \to \alpha$ with $p(i) = a_i$ is a bijection.

*Proof.* The map $p$ is surjective: each $x \in \alpha$ is in $l$, so $x = a_i$ for some $i < n$. The map $p$ is injective: if $a_i = a_j$ with $i \ne j$, then the element $a_i$ occurs twice in $l$, which is false. $\square$

The inverse of $p$ sends each $x$ to its position in $l$. In Mathlib the lemma is `List.Nodup.getEquivOfForallMemList`, which needs decidable equality to compute the position.

**Theorem (Listings).** Let $|\alpha| = n$. Then $\alpha$ has a listing $e : \alpha \to \mathrm{Fin}\ n$.

*Proof.* Let $U$ be the finset of all elements of $\alpha$. By Chapter 2, Section 1, the multiset of $U$ is the class of a list $l$ up to the order of its entries. The finset $U$ has no repeated element, so $l$ has none. Each $x \in \alpha$ is in $U$, so each $x$ is in $l$. The length of $l$ is the card of the multiset, which is $|U| = n$. By the lemma, the map $p : \mathrm{Fin}\ n \to \alpha$ of the positions in $l$ is a bijection, and its inverse $e = p^{-1}$ is a listing. $\square$

The proof starts from a list $l$ in the class of the multiset, and another list of the class gives another listing. This is the reason for the truncation: the map from the lists of the class to the class of the listings has the same value on all lists, so it is a function on the multiset. A program can run this function, because a program can read a list of the class.

**Theorem (The card classifies the finite types).** The types $\alpha$ and $\beta$ are in bijection if and only if $|\alpha| = |\beta|$.

*Proof.* If $h : \alpha \to \beta$ is a bijection, then $|\alpha| = |\beta|$, by the theorem on equivalent types of Chapter 4, Section 1. Conversely, let $|\alpha| = |\beta| = n$. By the theorem on listings, there are listings $f : \alpha \to \mathrm{Fin}\ n$ and $g : \beta \to \mathrm{Fin}\ n$. The inverse $g^{-1}$ is a bijection, and a composition of two bijections is a bijection. So $g^{-1} \circ f : \alpha \to \beta$ is a bijection. $\square$

In Mathlib the theorem is `Fintype.card_eq`, in the form `Fintype.card α = Fintype.card β ↔ Nonempty (α ≃ β)`. The first direction is `Fintype.card_congr`. The proof of the second direction in Mathlib uses `Fintype.truncEquivOfCardEq` with classical decidable equality, as in the proof above.

**Corollary (Bijections of Fin).** There is a bijection $\mathrm{Fin}\ m \to \mathrm{Fin}\ n$ if and only if $m = n$.

*Proof.* The type $\mathrm{Fin}\ n$ has exactly $n$ elements, by `Fintype.card_fin`. Apply the theorem to $\mathrm{Fin}\ m$ and $\mathrm{Fin}\ n$. $\square$

In Mathlib this is `Fin.equiv_iff_eq`. The corollary says that the number of elements of a finite type is well defined in the sense of the textbooks: a type can not be in bijection with both $\mathrm{Fin}\ m$ and $\mathrm{Fin}\ n$ for $m \ne n$.

**Proposition (The number of listings).** Let $|\alpha| = |\beta| = n$. Then there are exactly $n!$ bijections $\alpha \to \beta$. In particular, $\alpha$ has exactly $n!$ listings.

*Proof.* Use induction on $n$. For $n = 0$, both types are empty, and the empty map is the only bijection, so there is $1 = 0!$ of them. Let $n \ge 1$, and fix an element $a \in \alpha$. Sort the bijections $h : \alpha \to \beta$ by the value $b = h(a)$, which has $n$ possible values. For a fixed $b$, the bijections with $h(a) = b$ correspond one to one to the bijections from the type of $\alpha \setminus \{a\}$ to the type of $\beta \setminus \{b\}$, by restriction. Both types have $n - 1$ elements. By the induction hypothesis, there are $(n - 1)!$ of these bijections for each $b$. So the count is $n \cdot (n - 1)! = n!$. $\square$

In Mathlib the count is `Fintype.card_equiv`, and the count of the permutations of $\alpha$ is `Fintype.card_perm`, the theorem of Chapter 4, Section 2. So for $n \ge 2$ there are at least two listings, and no listing is the natural one.

**Proposition (Uses of the class of the listings).** Let $g$ be a function on the listings of $\alpha$ with the same value on all listings. Then the value of $g$ is computable from the class of the listings.

*Proof.* The class of the listings is an element of the truncation, and $g$ has the same value on all elements of the quotient class. So $g$ gives a function on the truncation, which is `Trunc.lift` in Lean. Its value at the class of the listings is the value of $g$ at the listing of a list of the multiset of $U$, which a program computes. $\square$

For example, a sum $\sum_{x} f(x)$ over $\alpha$ is equal to $\sum_{i < n} f(e^{-1}(i))$ for each listing $e$. The right side does not depend on $e$, and a program can compute it from the class of the listings.

### Examples

**Example (The listings of Bool).** The type of the truth values has two elements, by `Fintype.card_bool`. It has $2! = 2$ listings: $\mathrm{false} \mapsto 0, \mathrm{true} \mapsto 1$, and $\mathrm{false} \mapsto 1, \mathrm{true} \mapsto 0$. The chosen listing `Fintype.equivFin Bool` is one of the two. Mathlib has no lemma that says which one it is, and a proof must not need it.

**Example (A finset as a type).** Let $s = \{2, 5, 7\}$, a finset of $\mathbb{N}$. The type of the members of $s$ has $3$ elements, by Chapter 4, Section 6. So it has $3! = 6$ listings. One of them is $2 \mapsto 0$, $5 \mapsto 1$, $7 \mapsto 2$, the listing in increasing order. Mathlib gives a chosen listing for a finset as `Finset.equivFin s : ↥s ≃ Fin s.card`.

**Example (A product).** The type $\mathrm{Fin}\ 2 \times \mathrm{Fin}\ 3$ has $2 \cdot 3 = 6$ elements, by `Fintype.card_prod`, and $\mathrm{Fin}\ 6$ has $6$ elements. So `Fintype.equivOfCardEq` gives a bijection between them. An explicit bijection is $(i, j) \mapsto j + 3i$. It sends $(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)$ to $0, 1, 2, 3, 4, 5$. In Mathlib this explicit map is `finProdFinEquiv`, and a proof that needs the values uses it in place of the chosen bijection.

**Counterexample (Different cards).** There is no bijection $\mathrm{Fin}\ 2 \to \mathrm{Fin}\ 3$, by the corollary. Directly: a map from a type with $2$ elements has at most $2$ values, so it does not reach all $3$ elements of $\mathrm{Fin}\ 3$. So `Fintype.equivOfCardEq` needs the hypothesis on the cards.

**Counterexample (An infinite type).** The type $\mathbb{N}$ has no bijection to $\mathrm{Fin}\ n$ for any $n$. Such a bijection would make $\mathbb{N}$ finite, and $\mathbb{N}$ is infinite by Section 2. So the theorem on listings needs a finite type, and `Fintype.equivFin` needs the instance `Fintype`.

### The library around it

- `Fintype.equivFin`: the chosen listing `α ≃ Fin (Fintype.card α)` of a finite type, a noncomputable definition.
- `Fintype.truncEquivFin`: the computable class of the listings, in `Trunc (α ≃ Fin (Fintype.card α))`, for a type with decidable equality.
- `Fintype.equivOfCardEq`: the chosen bijection `α ≃ β` of two finite types with the same card.
- `Fintype.truncEquivOfCardEq`: the computable class in `Trunc (α ≃ β)` of the bijections of two finite types with decidable equality and the same card.
- `Fintype.equivFinOfCardEq` and `Fintype.truncEquivFinOfCardEq`: the listings `α ≃ Fin n` from a proof of `Fintype.card α = n`. The proof is needed because `Fin (Fintype.card α)` and `Fin n` are different types, and `finCongr` transports between them.
- `Fintype.card_eq`, `Fintype.card_congr` and `Fin.equiv_iff_eq`: the theorem that the card classifies the finite types, its first direction, and its corollary for $\mathrm{Fin}$.
- `Finite.exists_equiv_fin` and `Finite.equivFin`: the forms for the class `Finite` of Section 1, with `Nat.card` in place of `Fintype.card`.
- `Finset.equivFin`: the chosen listing of the type of the members of a finset.
- `Fintype.card_equiv` and `Fintype.card_perm`: the count $n!$ of the bijections and of the permutations.

### Exercises

1. (A) Let $\alpha = \{a, b, c\}$ be a type with three elements. Write the six listings of $\alpha$.
2. (A) Let $|\alpha| = 4$. Give the number of listings of $\alpha$ and the number of bijections $\alpha \to \alpha$.
3. (A) Give the values of the map $(i, j) \mapsto j + 2i$ from $\mathrm{Fin}\ 3 \times \mathrm{Fin}\ 2$ to $\mathrm{Fin}\ 6$, and check that it is a bijection.
4. (B) Let $n \ge 2$. Prove that $i \mapsto n - 1 - i$ is a listing of $\mathrm{Fin}\ n$ that is not the identity. Explain why this shows that a definition of a listing for each finite type needs a choice.
5. (B) Let $e$ and $e'$ be two listings of $\alpha$, and let $f : \alpha \to \mathbb{Z}$. Prove that $\sum_{i < n} f(e^{-1}(i)) = \sum_{i < n} f(e'^{-1}(i))$.
6. (B) Let $|\alpha| = m$ and $|\beta| = n$. Use listings to give a bijection from $\alpha \times \beta$ to $\mathrm{Fin}\ (m n)$, and deduce $|\alpha \times \beta| = m n$ from the theorem that the card classifies the finite types.
7. (C) Let $\alpha$ be a type with decidable equality. Prove that $\alpha$ is a finite type if and only if there is a list that contains each element of $\alpha$.
8. (C) Let $h : \alpha \to \beta$ be an injective map of finite types with $|\alpha| = |\beta|$. Prove that $h$ is a bijection. Hint: with listings of $\alpha$ and $\beta$, reduce the claim to an injective map $\mathrm{Fin}\ n \to \mathrm{Fin}\ n$, and use Chapter 4, Section 2.

### Notes and history

The definition of a set with $n$ elements by a bijection with $\{1, \ldots, n\}$ is the standard one in the textbooks of set theory. In Mathlib it is the definition of the class `Finite`, whose constructor takes a bijection `α ≃ Fin n`, with the numbers from $0$ in place of the numbers from $1$. The class `Fintype` holds a finset of all elements, so for it the bijection is a theorem, and this section proves it.

The truncation is a tool of type theory. It lets a library state that a value exists and is computable, when the value depends on a choice that the library does not want to fix. In Mathlib, `Trunc` is a quotient type, as are the multisets of Chapter 2.

### Reference

<?reference?>
