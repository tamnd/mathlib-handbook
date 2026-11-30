---
title: Prime ideals and the representation of distributive lattices
kind: theory
modules:
  - Mathlib.Order.PrimeSeparator
  - Mathlib.Order.Birkhoff
explains:
  E3: [DistribLattice.prime_ideal_of_disjoint_filter_ideal, LatticeHom.birkhoffSet]
  E2: [Lattice.mem_ideal_sup_principal, OrderEmbedding.birkhoffSet, OrderEmbedding.birkhoffFinset, LatticeHom.birkhoffFinset, OrderEmbedding.supIrredLowerSet]
  E1: auto
lower:
  OrderEmbedding.birkhoffSet: "the function of LatticeHom.birkhoffSet, which is at E3 in this section, as an order embedding"
  OrderEmbedding.birkhoffFinset: "the form of OrderEmbedding.birkhoffSet with finite sets in place of sets"
  LatticeHom.birkhoffFinset: "the form of LatticeHom.birkhoffSet with finite sets in place of sets"
  OrderEmbedding.supIrredLowerSet: "the map to principal lower sets, a short step of the Birkhoff representation"
families: []
requires: [V04.C01]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Prime ideals and the representation of distributive lattices

### Overview

A lattice of sets, with union and intersection, is distributive. This section proves two converse statements. The first is the prime separation theorem: in a distributive lattice, an ideal and a filter that do not meet are separated by a prime ideal. It gives many prime ideals, and the map that sends an element to the set of the prime ideals that do not contain it is an injective lattice homomorphism into a lattice of sets. The second is the finite form of Birkhoff's representation: a finite distributive lattice is isomorphic to a lattice of sets of its sup-irreducible elements, by an explicit map.

The section uses the ideals, filters and prime ideals of Section 3 of this chapter, the sup-irreducible and sup-prime elements of Section 9, and Zorn's lemma from Section 4 of Chapter 1. Section 6 describes the library form of Birkhoff's theorem with lower sets. Here the proofs are given in full.

### Definitions

Recall from Section 3 that an ideal of a lattice $L$ is a nonempty lower set $I$ that is closed under $\sqcup$, that a filter is a nonempty upper set that is closed under $\sqcap$, and that a proper ideal $I$ is *prime* if $x \sqcap y \in I$ gives $x \in I$ or $y \in I$. Recall from Section 9 that $p$ is *sup-irreducible* if $p$ is not minimal and $b \sqcup c = p$ gives $b = p$ or $c = p$.

**Definition (Birkhoff map).** Let $L$ be a finite distributive lattice, and let $J(L)$ be the set of its sup-irreducible elements. The *Birkhoff map* $\beta : L \to \mathcal{P}(J(L))$ sends $a$ to the set of the sup-irreducible elements below $a$:
$$\beta(a) = \{p \in J(L) \mid p \le a\}.$$

The map $\beta$ is monotone: if $a \le a'$ and $p \le a$, then $p \le a'$. The set $\beta(a)$ is a lower set of the order $J(L)$.

**Example (The divisors of 12).** Let $L$ be the set of the divisors of $12$, ordered by divisibility, with $a \sqcup b = \operatorname{lcm}(a, b)$ and $a \sqcap b = \gcd(a, b)$. The element $1$ is the minimum, so it is not sup-irreducible. The element $6 = \operatorname{lcm}(2, 3)$ and the element $12 = \operatorname{lcm}(4, 3)$ are not sup-irreducible. The elements $2$, $3$ and $4$ are sup-irreducible: their proper divisors in $L$ form a chain, so a least common multiple of two proper divisors is a proper divisor. So $J(L) = \{2, 3, 4\}$, and
$$\beta(1) = \emptyset,\ \beta(2) = \{2\},\ \beta(3) = \{3\},\ \beta(4) = \{2, 4\},\ \beta(6) = \{2, 3\},\ \beta(12) = \{2, 3, 4\}.$$
The six sets are distinct, and $\beta(\operatorname{lcm}(4, 3)) = \beta(12) = \beta(4) \cup \beta(3)$.

**Example (A chain).** Let $L = \{0, 1, 2, 3\}$ with the usual order. Each element other than $0$ is sup-irreducible, since $b \sqcup c = \max(b, c)$ is one of $b$ and $c$. So $J(L) = \{1, 2, 3\}$ and $\beta(k) = \{1, \dots, k\}$. The image of $\beta$ is the chain $\emptyset \subseteq \{1\} \subseteq \{1, 2\} \subseteq \{1, 2, 3\}$.

**Counterexample (Without distributivity).** Let $N_5 = \{0, a, b, c, 1\}$ with $0 < a < b < 1$ and $0 < c < 1$, and $c$ incomparable with $a$ and $b$. The sup-irreducible elements are $a$, $b$ and $c$, since each of them has exactly one lower cover. Then $\beta(a) = \{a\}$ and $\beta(c) = \{c\}$, but $\beta(a \sqcup c) = \beta(1) = \{a, b, c\}$. So $\beta(a \sqcup c) \ne \beta(a) \cup \beta(c)$, and the map defined by the same formula is not a lattice homomorphism. The element $b$ is sup-irreducible but not sup-prime, since $b \le a \sqcup c$.

### Theorems and proofs

**Lemma 1 (Adding one element to an ideal).** Let $L$ be a lattice, let $J$ be an ideal and let $a \in L$. The set
$$K = \{x \in L \mid x \le j \sqcup a \text{ for some } j \in J\}$$
is the least ideal that contains $J$ and $a$.

*Proof.* The set $K$ is a lower set by transitivity. It contains each $j \in J$, since $j \le j \sqcup a$. It contains $a$, since $J$ has an element $j$ and $a \le j \sqcup a$. So $K$ is nonempty. It is closed under $\sqcup$: if $x \le j \sqcup a$ and $y \le j' \sqcup a$, then $x \sqcup y \le (j \sqcup j') \sqcup a$, and $j \sqcup j' \in J$. So $K$ is an ideal. Let $K'$ be an ideal that contains $J$ and $a$. For $x \in K$ with $x \le j \sqcup a$, the element $j \sqcup a$ is in $K'$, so $x \in K'$. $\square$

In the lattice of ideals, $K$ is the supremum $J \sqcup {\downarrow} a$. This is `Lattice.mem_ideal_sup_principal`.

**Theorem (Prime separation).** Let $L$ be a distributive lattice, let $F$ be a filter and let $I$ be an ideal of $L$ with $F \cap I = \emptyset$. There is a prime ideal $P$ with $I \subseteq P$ and $F \cap P = \emptyset$.

*Proof.* Let $\mathcal{S}$ be the family of the ideals of $L$ that contain $I$ and do not meet $F$. It contains $I$.

*Chains have upper bounds.* Let $\mathcal{C} \subseteq \mathcal{S}$ be a nonempty chain and let $U = \bigcup \mathcal{C}$. It is nonempty and contains $I$. It is a lower set, because each member of $\mathcal{C}$ is. It is closed under $\sqcup$: if $x \in G_1$ and $y \in G_2$ with $G_1, G_2 \in \mathcal{C}$, one of them contains the other, say $G_1 \subseteq G_2$, and then $x \sqcup y \in G_2 \subseteq U$. It does not meet $F$, because no member of $\mathcal{C}$ meets $F$. So $U \in \mathcal{S}$.

By Zorn's lemma for families of sets, there is a maximal member $P$ of $\mathcal{S}$. It contains $I$ and does not meet $F$. It is proper, because the filter $F$ is nonempty and $F \cap P = \emptyset$.

*$P$ is prime.* Suppose $a_1 \sqcap a_2 \in P$, but $a_1 \notin P$ and $a_2 \notin P$. For $i = 1, 2$, let $P_i$ be the least ideal that contains $P$ and $a_i$. Then $P \subsetneq P_i$, because $a_i \in P_i$, and $P_i$ contains $I$. By the maximality of $P$, $P_i \notin \mathcal{S}$, so $P_i$ meets $F$. Let $c_i \in F \cap P_i$. By Lemma 1 there is $j_i \in P$ with $c_i \le j_i \sqcup a_i$. Let $j = j_1 \sqcup j_2$, which is in $P$, and let $c = c_1 \sqcap c_2$, which is in $F$. Then $c_i \le j \sqcup a_i$ for $i = 1, 2$, and the distributive law gives
$$c \le (j \sqcup a_1) \sqcap (j \sqcup a_2) = j \sqcup (a_1 \sqcap a_2).$$
The right side is in $P$, because $j$ and $a_1 \sqcap a_2$ are in $P$. So $c \in P$, since $P$ is a lower set. But $c \in F$, and $F \cap P = \emptyset$. This contradiction shows that $a_1 \in P$ or $a_2 \in P$. $\square$

Distributivity is used once, in the displayed step. The counterexample below shows that the theorem fails without it.

::: mathlib
`DistribLattice.prime_ideal_of_disjoint_filter_ideal` · `Mathlib.Order.PrimeSeparator`

The statement is `∃ J : Ideal α, IsPrime J ∧ I ≤ J ∧ Disjoint (F : Set α) J`, for `F : PFilter α` and `I : Ideal α` with `Disjoint (F : Set α) (I : Set α)`. The proof follows the proof above: `zorn_subset_nonempty` on the family of the ideals, `Order.isIdeal_sUnion_of_isChain` for the union of a chain, and `Lattice.mem_ideal_sup_principal` for Lemma 1.

<?decl DistribLattice.prime_ideal_of_disjoint_filter_ideal?>
:::

**Corollary (Enough prime ideals).** Let $L$ be a distributive lattice and let $a, b \in L$ with $a \not\le b$. There is a prime ideal $P$ with $b \in P$ and $a \notin P$.

*Proof.* The principal filter ${\uparrow} a$ and the principal ideal ${\downarrow} b$ do not meet: an element $x$ with $a \le x \le b$ gives $a \le b$. The theorem gives a prime ideal $P \supseteq {\downarrow} b$ with $P \cap {\uparrow} a = \emptyset$. So $b \in P$ and $a \notin P$. $\square$

**Lemma 2 (Elements as suprema of sup-irreducibles).** Let $L$ be a finite nonempty lattice. Each $a \in L$ is the supremum of $\beta(a)$, the set of the sup-irreducible elements below $a$.

*Proof.* The lattice $L$ is finite and nonempty, so it has a least element $\bot$, the infimum of all its elements. Use strong induction on the number of elements below $a$. For each $a$, the set $\beta(a)$ is finite and each of its elements is below $a$, so $\bigsqcup \beta(a) \le a$. It remains to show $a \le \bigsqcup \beta(a)$. There are three cases. If $a = \bot$, then $a$ is below each element, in particular below the empty supremum $\bot$. If $a$ is sup-irreducible, then $a \in \beta(a)$, so $a \le \bigsqcup \beta(a)$. Otherwise $a$ is not minimal, so there are $b, c$ with $b \sqcup c = a$, $b \ne a$ and $c \ne a$. Then $b < a$ and $c < a$, so $b$ and $c$ have fewer elements below them than $a$. By induction, $b = \bigsqcup \beta(b)$ and $c = \bigsqcup \beta(c)$. Since $\beta(b) \subseteq \beta(a)$ and $\beta(c) \subseteq \beta(a)$, this gives $a = b \sqcup c \le \bigsqcup \beta(a)$. $\square$

**Theorem (Birkhoff representation, finite form).** Let $L$ be a finite distributive lattice. The Birkhoff map $\beta : L \to \mathcal{P}(J(L))$ is an injective lattice homomorphism:
$$\beta(a \sqcup b) = \beta(a) \cup \beta(b), \qquad \beta(a \sqcap b) = \beta(a) \cap \beta(b).$$
Also, $a \le b$ if and only if $\beta(a) \subseteq \beta(b)$.

*Proof.* *Infima.* For $p \in J(L)$, $p \le a \sqcap b$ if and only if $p \le a$ and $p \le b$. So $\beta(a \sqcap b) = \beta(a) \cap \beta(b)$.

*Suprema.* The map $\beta$ is monotone, so $\beta(a) \cup \beta(b) \subseteq \beta(a \sqcup b)$. Conversely, let $p \in J(L)$ with $p \le a \sqcup b$. In a distributive lattice a sup-irreducible element is sup-prime, by Section 9 (`SupIrred.supPrime`). So $p \le a$ or $p \le b$, and $p \in \beta(a) \cup \beta(b)$.

*Order.* If $a \le b$, then $\beta(a) \subseteq \beta(b)$. If $\beta(a) \subseteq \beta(b)$, then Lemma 2 gives $a = \bigsqcup \beta(a) \le \bigsqcup \beta(b) = b$. In particular $\beta(a) = \beta(b)$ gives $a = b$, so $\beta$ is injective. $\square$

So each finite distributive lattice is isomorphic to a sublattice of the lattice of the subsets of a finite set. The image of $\beta$ is the set of the lower sets of $J(L)$, which is the form of the theorem in Section 6.

::: mathlib
`LatticeHom.birkhoffSet` · `Mathlib.Order.Birkhoff`

The map is a `LatticeHom α (Set {a : α // SupIrred a})` for `[DistribLattice α] [Fintype α] [DecidablePred SupIrred]`. Its function is the order embedding `OrderEmbedding.birkhoffSet`, so injectivity and the statement on the order come with it, and `OrderEmbedding.birkhoffSet_sup` and `OrderEmbedding.birkhoffSet_inf` are the two equations of the theorem.

<?decl LatticeHom.birkhoffSet?>
:::

**Corollary (Representation by finite sets).** Let $L$ be a finite distributive lattice. Then $\beta$, with each $\beta(a)$ read as a finite subset of $J(L)$, is an injective lattice homomorphism from $L$ to the finite subsets of $J(L)$, and $a \le b$ if and only if $\beta(a) \subseteq \beta(b)$.

*Proof.* The set $J(L)$ is finite, so each subset of it is finite. The map that reads a subset as a finite subset is a bijection that keeps inclusion, union and intersection. Its composite with $\beta$ has the properties of the theorem. $\square$

**Proposition (Principal lower sets).** Let $P$ be a partial order. For each $a \in P$, the lower set ${\downarrow} a = \{x \mid x \le a\}$ is sup-irreducible in the lattice of the lower sets of $P$, and $a \le b$ if and only if ${\downarrow} a \subseteq {\downarrow} b$. So $a \mapsto {\downarrow} a$ is an order embedding of $P$ into the sup-irreducible lower sets.

*Proof.* The least lower set is $\emptyset$, and $a \in {\downarrow} a$, so ${\downarrow} a$ is not minimal. Let ${\downarrow} a = s \cup t$ with lower sets $s$ and $t$. Then $a \in s$ or $a \in t$, say $a \in s$. Since $s$ is a lower set, ${\downarrow} a \subseteq s \subseteq {\downarrow} a$, so $s = {\downarrow} a$. For the order, ${\downarrow} a \subseteq {\downarrow} b$ gives $a \in {\downarrow} b$, that is $a \le b$, and the converse is transitivity. Injectivity follows by antisymmetry. $\square$

For a finite order each sup-irreducible lower set is principal, by `LowerSet.supIrred_iff_of_finite` of Section 6. So a finite order is the order of the sup-irreducible elements of its lattice of lower sets, and the theorem goes in the other direction, from the lattice to the order.

### Examples

**Example (A prime ideal of the divisors of 12).** In the divisors of $12$, $4 \not\le 6$, since $4 \nmid 6$. The corollary gives a prime ideal that contains $6$ and not $4$. One such ideal is $P = \{1, 2, 3, 6\}$, the divisors $d$ with $4 \nmid d$. It is a lower set. It is closed under $\operatorname{lcm}$, because the least common multiple of two numbers that $4$ does not divide is not divisible by $4$. It is prime: if $4 \nmid \gcd(u, v)$, then $4 \nmid u$ or $4 \nmid v$. Its complement is the principal filter ${\uparrow} 4 = \{4, 12\}$ of the sup-irreducible element $4$.

**Example (The divisors of 30).** The divisors of $30$ form a lattice with eight elements. The sup-irreducible elements are the primes $2$, $3$ and $5$, and $\beta(d)$ is the set of the prime divisors of $d$. So $\beta$ is an isomorphism onto the lattice of all subsets of $\{2, 3, 5\}$, and this lattice is Boolean.

**Counterexample (No prime ideal in $M_3$).** Let $M_3 = \{0, x, y, z, 1\}$ with three atoms $x$, $y$, $z$, where the infimum of two distinct atoms is $0$ and their supremum is $1$. Let $P$ be a prime ideal. It contains $0$. From $y \sqcap z = 0 \in P$, the ideal contains $y$ or $z$. In the same way it contains $x$ or $y$, and $x$ or $z$. So it contains two atoms, and their supremum $1$. Then $P = M_3$, which is not proper. So $M_3$ has no prime ideal, and the filter $\{x, 1\}$ and the ideal $\{0\}$ do not meet but are not separated by a prime ideal. The lattice $M_3$ is not distributive, so this does not contradict the theorem.

### The library around it

The module `Mathlib.Order.PrimeSeparator` contains the separation theorem and `Lattice.mem_ideal_sup_principal`. The prime ideals and prime filters are in `Mathlib.Order.PrimeIdeal`, with `Order.Ideal.PrimePair`, a pair of a prime ideal and the prime filter that is its complement. The module `Mathlib.Order.Birkhoff` has the map in four forms: `OrderEmbedding.birkhoffSet` and `OrderEmbedding.birkhoffFinset`, and their bundled forms `LatticeHom.birkhoffSet` and `LatticeHom.birkhoffFinset`. The isomorphism with the lower sets is `OrderIso.lowerSetSupIrred`, and `exists_birkhoff_representation` states the theorem without the instances. Section 6 of this chapter describes these names.

- `OrderEmbedding.birkhoffSet`: the map $\beta$ of the theorem as an order embedding into `Set {a : α // SupIrred a}`, the part on the order.
- `OrderEmbedding.birkhoffFinset`: the order embedding of the corollary, into `Finset {a : α // SupIrred a}`.
- `LatticeHom.birkhoffFinset`: the corollary as a bundled lattice homomorphism, with `LatticeHom.birkhoffFinset_injective` for injectivity.
- `OrderEmbedding.supIrredLowerSet`: the order embedding of the proposition on principal lower sets, with `LowerSet.supIrred_Iic` for the first part.

### Exercises

1. (A) Find the sup-irreducible elements of the lattice of the divisors of $36$, and compute $\beta(6)$, $\beta(12)$ and $\beta(18)$.
2. (A) Show that the sup-irreducible elements of the lattice of the divisors of $n$ are the prime powers $q^k > 1$ that divide $n$.
3. (B) In the lattice $N_5$ of the counterexample of the definitions, show that the filter ${\uparrow} b = \{b, 1\}$ and the ideal ${\downarrow} a = \{0, a\}$ do not meet, and that no prime ideal contains $a$ and does not meet ${\uparrow} b$.
4. (B) Let $L$ be a finite distributive lattice and let $p \in J(L)$. Show that $L \setminus {\uparrow} p$ is a prime ideal, and that each prime ideal of $L$ has this form for exactly one $p$.
5. (B) Let $L$ be a distributive lattice. Show that each ideal of $L$ is the intersection of the prime ideals that contain it.
6. (C) Let $L$ be a distributive lattice and let $X$ be the set of its prime ideals. Show that $a \mapsto \{P \in X \mid a \notin P\}$ is an injective lattice homomorphism from $L$ to the lattice of the subsets of $X$.

### Notes and history

The separation theorem is a step of the representation of distributive lattices by Stone, and its finite form is the theorem of Birkhoff. The references are Davey and Priestley, *Introduction to Lattices and Order*, and Birkhoff, *Lattice Theory*. The proof with Zorn's lemma uses a form of the axiom of choice, and the theorem is in fact weaker than the axiom of choice.

### Reference

<?reference?>
