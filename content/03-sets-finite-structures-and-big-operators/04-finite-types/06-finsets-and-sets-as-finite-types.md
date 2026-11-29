---
title: Finsets and sets as finite types
kind: theory
modules:
  - Mathlib.Data.Fintype.Sets
explains:
  E2: [Finset.fintypeCoeSort, Fintype.finsetEquivSet]
  E1: auto
lower:
  Finset.fintypeCoeSort: "the instance that makes the type of the members of a finset a finite type; its card is given by Fintype.card_coe"
  Fintype.finsetEquivSet: "the equivalence behind Fintype.card_set; on a finite type each set is the coercion of a finset"
families: []
requires: [V03.C03]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Finsets and sets as finite types

### Overview

A finset $s$ of a type $\alpha$ is a finite collection of elements of $\alpha$. In Lean it also gives a type: the type of the members of $s$, whose elements are the points $x \in \alpha$ together with a proof of $x \in s$. A function on this type is a function on $s$, as in a textbook. This section proves that the type of the members of $s$ is a finite type with exactly $|s|$ elements, so the counting theory of Section 1 applies to it.

The second subject is the relation of finsets and sets on a finite type. Each finset gives a set, the set of its members. When $\alpha$ is finite, each set comes from exactly one finset. So the finsets of $\alpha$ and the sets of $\alpha$ correspond one to one, and there are $2^{|\alpha|}$ of each. On an infinite type the correspondence fails, because a set can be infinite.

Section 3 lists the API of the instances and of the conversion `Set.toFinset`. Here the focus is on the two constructions and on the proofs of their properties.

### Definitions

In this section $\alpha$ is a type, $s$ is a finset of $\alpha$, and $|s|$ is the card of $s$.

**Definition (Type of the members of a finset).** The *type of the members* of $s$ is the subtype of the points $x \in \alpha$ with $x \in s$. Its finset of all elements is the attach of $s$: the finset that holds each member $x$ of $s$, with the proof of $x \in s$.

The attach of Chapter 2, Section 8 has no repeated element when $s$ has none, so it is a finset of the type of the members. It contains each element $\langle x, h \rangle$ of the type, because $x$ is a member of $s$. These are the two conditions of the class `Fintype` of Section 1.

::: mathlib
`Finset.fintypeCoeSort` · `Mathlib.Data.Fintype.Sets`

The instance `Finset.fintypeCoeSort s : Fintype ↥s` uses `Finset.attach s` as the finset of all elements, so `Finset.univ_eq_attach` holds by definition. The type `↥s` is the type of the set `↑s`, by `Finset.coe_sort_coe`. The card is `Fintype.card_coe`.

<?decl Finset.fintypeCoeSort?>
:::

**Definition (Finsets and sets of a finite type).** Let $\alpha$ be a finite type. The map $\Phi$ from the finsets of $\alpha$ to the sets of $\alpha$ sends $s$ to the set of its members. Its inverse $\Psi$ sends a set $t$ to the finset of the elements $x$ of $\alpha$ with $x \in t$, the filter of the finset of all elements of $\alpha$ by the condition $x \in t$.

The membership $x \in t$ need not be decidable by an algorithm, so the filter uses the excluded middle. In Lean the inverse is therefore not computable. The map $\Phi$ is computable and needs no condition on $\alpha$.

::: mathlib
`Fintype.finsetEquivSet` · `Mathlib.Data.Fintype.Sets`

`Fintype.finsetEquivSet : Finset α ≃ Set α`, for `[Fintype α]`, is the equivalence $\Phi$. It is marked as not computable. Its value is the coercion, by `Fintype.finsetEquivSet_apply` and `Fintype.coe_finsetEquivSet`, and the inverse is `Set.toFinset`, by `Fintype.finsetEquivSet_symm_apply`. The form that also keeps the order of inclusion is `Fintype.finsetOrderIsoSet`.

<?decl Fintype.finsetEquivSet?>
:::

### Theorems and proofs

**Theorem (Card of the type of the members).** The type of the members of $s$ has exactly $|s|$ elements.

*Proof.* The finset of all elements of the type is the attach of $s$. The map that forgets the proof sends the attach to $s$, and it is injective, because two elements of a subtype with the same point are equal. So the attach and $s$ have the same card, by the rule of Chapter 3 for the image under an injective map. $\square$

So a count over the type of the members of $s$ is a count over $s$. For example, a sum $\sum_{x} f(x)$ over the type of the members of $s$ is the sum $\sum_{x \in s} f(x)$ of Chapter 6, and the number of maps from this type to a type with $m$ elements is $m^{|s|}$, by Section 1. In Mathlib the theorem is `Fintype.card_coe`, and `Finset.card_attach` is the step of the proof.

**Theorem (Finsets and sets of a finite type).** Let $\alpha$ be a finite type. Then the map $\Phi$ is a bijection from the finsets of $\alpha$ onto the sets of $\alpha$, with the inverse $\Psi$. Also, $s \subseteq s'$ for finsets if and only if $\Phi(s) \subseteq \Phi(s')$.

*Proof.* Let $t$ be a set. The finset $\Psi(t)$ holds the elements $x$ of $\alpha$ with $x \in t$. Each element of $\alpha$ is in the finset of all elements, so the members of $\Psi(t)$ are exactly the members of $t$. Thus $\Phi(\Psi(t)) = t$ by the extensionality of sets.

Let $s$ be a finset. The members of $\Psi(\Phi(s))$ are the $x$ with $x \in \Phi(s)$, that is, the members of $s$. Two finsets with the same members are equal, by the extensionality of finsets of Chapter 3. Thus $\Psi(\Phi(s)) = s$. The last claim holds because both inclusions say that each member of $s$ is a member of $s'$. $\square$

The hypothesis is needed only for $\Psi$. On each type, $\Phi$ is injective (`Finset.coe_injective`) and keeps the inclusion (`Finset.coe_subset`). In Mathlib the equations of the proof are `Set.coe_toFinset` and `Finset.toFinset_coe`.

**Corollary (Number of sets).** Let $|\alpha| = n$. Then $\alpha$ has $2^n$ finsets and $2^n$ sets.

*Proof.* The finsets of $\alpha$ are the finsets inside the finset of all elements of $\alpha$, which has $n$ elements. By the count of subsets of Chapter 3, there are $2^n$ of them. The bijection $\Phi$ of the theorem gives the same number of sets, because the card of a finite type does not change along a bijection, by Section 1. $\square$

In Mathlib the two counts are `Fintype.card_finset` and `Fintype.card_set`. Section 1 states the second count, and this corollary gives its proof.

**Proposition (The finset of a set).** Let $t$ be a set of $\alpha$ whose type of members is a finite type. Then there is a finset $\hat{t}$ with $x \in \hat{t}$ if and only if $x \in t$, and $|\hat{t}|$ is the card of the type of the members of $t$. For two such sets, $\hat{t} \subseteq \hat{u}$ if and only if $t \subseteq u$.

*Proof.* Let $U$ be the finset of all elements of the type of the members of $t$, and let $\hat{t}$ be its image under the map that forgets the proof. This map is injective, so $|\hat{t}| = |U|$. A point $x$ is in $\hat{t}$ exactly when it is the point of an element of the type, that is, when $x \in t$. The last claim follows from the membership rule. $\square$

Here $\alpha$ need not be finite. In Mathlib the finset is `Set.toFinset t`, with `Set.mem_toFinset`, `Set.toFinset_card` and `Set.toFinset_subset_toFinset`. On a finite type, `Set.toFinset_ofPred` writes it as a filter of `Finset.univ`, as in the proof of the theorem.

### Examples

**Example (The type of the members of a finset).** Let $s = \{1, 3, 5\}$, a finset of $\mathbb{N}$. The type of its members has the three elements $\langle 1, h_1 \rangle$, $\langle 3, h_3 \rangle$ and $\langle 5, h_5 \rangle$, where $h_x$ is a proof of $x \in s$. So it has $3 = |s|$ elements. The maps from it to $\{0, 1\}$ are the $2^3 = 8$ ways to give a value $0$ or $1$ at the points $1$, $3$ and $5$.

**Example (The sets of a type with two elements).** Let $\alpha$ be the type of the two truth values. Its finsets are $\emptyset$, $\{\mathrm{true}\}$, $\{\mathrm{false}\}$ and $\{\mathrm{true}, \mathrm{false}\}$. The map $\Phi$ sends them to the four sets of the same members, and there are $2^2 = 4$ of each, as the corollary says.

**Example (A set given by a property).** Let $\alpha$ be the type of the numbers $0, 1, \ldots, 5$, and let $t$ be the set of the even ones. Then $\Psi(t)$ is the filter of $\{0, 1, 2, 3, 4, 5\}$ by the condition "even", that is, the finset $\{0, 2, 4\}$. Its card is $3$, and the type of the members of $t$ has $3$ elements.

**Counterexample (An infinite type).** On $\mathbb{N}$, the set $E$ of the even numbers is not the set of members of a finset, because each finset is finite and $E$ is infinite. So the map from the finsets of $\mathbb{N}$ to the sets of $\mathbb{N}$ is injective but not surjective. The theorem on finsets and sets needs the finiteness of $\alpha$.

### The library around it

- `Finset.fintypeCoeSort`: the finite type of the members of a finset, with `Finset.univ_eq_attach`, `Finset.coe_sort_coe` and the count `Fintype.card_coe`.
- `Fintype.finsetEquivSet`: the equivalence of the finsets and the sets of a finite type, with `Fintype.coe_finsetEquivSet`, `Fintype.finsetEquivSet_apply`, `Fintype.finsetEquivSet_symm_apply` and the form for the order `Fintype.finsetOrderIsoSet`.
- `Set.toFinset`: the finset of a set with a finite type of members, with `Set.mem_toFinset`, `Set.coe_toFinset`, `Finset.toFinset_coe`, `Set.toFinset_card` and `Set.toFinset_ofPred`. Section 3 gives more of its API.
- `Fintype.card_finset` and `Fintype.card_set`: the counts $2^n$ of the corollary.

### Exercises

1. (A) List the elements of the type of the members of $\{2, 4\}$, and give all the maps from this type to itself.
2. (A) Let $\alpha$ have three elements. List its eight finsets, and check that $\Phi$ sends them to eight different sets.
3. (B) Let $s \subseteq s'$ be finsets. Give an injective map from the type of the members of $s$ to the type of the members of $s'$, and deduce $|s| \le |s'|$ from Section 1.
4. (B) Let $\alpha$ be finite, and let $t$ and $u$ be sets of $\alpha$. Prove that $\Psi(t \cap u)$ is the intersection of $\Psi(t)$ and $\Psi(u)$.
5. (B) Let $\alpha$ be finite with $n$ elements. Prove that $\alpha$ has $\binom{n}{k}$ sets with exactly $k$ elements, with the theorem on finsets and sets and the count of Chapter 3.
6. (C) Prove that a type $\alpha$ is finite if and only if each set of $\alpha$ is the set of members of some finset.

### Notes and history

A textbook does not separate a finite set from the type of its members, and it applies the counting rules to both at once. In Lean they are different objects, and the two theorems of this section are the bridges that let the counting rules of Section 1 apply to finsets and to sets.

### Reference

<?reference?>
