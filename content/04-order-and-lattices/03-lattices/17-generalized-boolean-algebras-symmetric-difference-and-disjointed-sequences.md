---
title: Generalized Boolean algebras, symmetric difference and disjointed sequences
kind: theory
modules:
  - Mathlib.Order.BooleanAlgebra.Defs
  - Mathlib.Order.Booleanisation
  - Mathlib.Order.SymmDiff
  - Mathlib.Order.Disjointed
explains:
  E3: [symmDiff, disjointed]
  E2: [GeneralizedBooleanAlgebra, Booleanisation, Booleanisation.liftLatticeHom, bihimp, symmDiff_comm, symmDiff_assoc, disjoint_disjointed, partialSups_disjointed, disjointed_unique, iSup_disjointed, Fintype.sup_disjointed, Fintype.exists_disjointed_le]
  E1: auto
lower:
  GeneralizedBooleanAlgebra: "the form of BooleanAlgebra without a top element, which embeds in a Boolean algebra by Booleanisation.liftLatticeHom"
  Booleanisation: "an auxiliary construction that embeds a GeneralizedBooleanAlgebra in a BooleanAlgebra, to transfer laws"
  Booleanisation.liftLatticeHom: "the API of the definition Booleanisation: the embedding of the original algebra"
  bihimp: "the order dual of symmDiff, and the complement of symmDiff in a Boolean algebra by compl_symmDiff"
  symmDiff_comm: "a law of symmDiff that follows from the commutativity of the join"
  symmDiff_assoc: "a law of symmDiff, the step that makes a Boolean algebra a Boolean ring"
  disjoint_disjointed: "the API of the definition disjointed: its terms are pairwise disjoint for a linear order of indices"
  partialSups_disjointed: "the API of the definition disjointed: it keeps the partial suprema"
  disjointed_unique: "the API of the definition disjointed: the disjoint family with given partial suprema is unique"
  iSup_disjointed: "the form of partialSups_disjointed for the supremum of all terms in a complete Boolean algebra"
  Fintype.sup_disjointed: "the form of partialSups_disjointed for a finite type of indices"
  Fintype.exists_disjointed_le: "a consequence of disjoint_disjointed and Fintype.sup_disjointed for a finite type of indices with no order"
families: []
requires: [V04.C01]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Generalized Boolean algebras, symmetric difference and disjointed sequences

### Overview

The finite subsets of $\mathbb{N}$ have union, intersection and difference, but they have no top element, so they do not form a Boolean algebra. A generalized Boolean algebra is the structure that they do have: a distributive lattice with a bottom element and a relative complement $a \setminus b$. Each interval $[\bot, u]$ of such a lattice is a Boolean algebra, and the Booleanisation embeds the whole lattice in a Boolean algebra. So most laws of Boolean algebras remain true without the top element.

The section studies two constructions in a generalized Boolean algebra. The first is the symmetric difference $a \mathbin{\Delta} b = (a \setminus b) \sqcup (b \setminus a)$. It is commutative and associative, with $\bot$ as neutral element and $a \mathbin{\Delta} a = \bot$. So it makes the lattice a commutative group in which each element is its own inverse, and with $\sqcap$ as multiplication a Boolean algebra becomes a Boolean ring. The second is the disjointed sequence of a family $(f_i)$: the term $i$ keeps the part of $f_i$ that no earlier term covers. The new family is pairwise disjoint and has the same partial suprema. Measure theory uses it to write a countable union of sets as a disjoint union.

The section uses the Boolean algebras of Section 2. The proofs reduce each computation to one in a Boolean algebra, by the lemma on intervals.

### Definitions

**Definition (Generalized Boolean algebra).** A *generalized Boolean algebra* is a distributive lattice $\alpha$ with a bottom element $\bot$ and a binary operation $\setminus$, the *difference*, such that for all $a, b \in \alpha$
$$(a \sqcap b) \sqcup (a \setminus b) = a, \qquad (a \sqcap b) \sqcap (a \setminus b) = \bot.$$

The two equations say that $a \setminus b$ is a complement of $a \sqcap b$ in the interval $[\bot, a]$. This interval is a bounded distributive lattice, so by the uniqueness of complements of Section 2 the equations determine $a \setminus b$. Each Boolean algebra is a generalized Boolean algebra with $a \setminus b = a \sqcap b^c$. The finite subsets of a set form a generalized Boolean algebra with the set difference, and they form a Boolean algebra only when the set is finite.

::: mathlib
`GeneralizedBooleanAlgebra` · `Mathlib.Order.BooleanAlgebra.Defs`

The class extends `DistribLattice α`, `SDiff α` and `Bot α`, with the two fields `GeneralizedBooleanAlgebra.sup_inf_sdiff` and `GeneralizedBooleanAlgebra.inf_inf_sdiff`. The axiom $\bot \le a$ is a theorem, and `GeneralizedBooleanAlgebra.toOrderBot` makes it an instance. The instances `BooleanAlgebra.toGeneralizedBooleanAlgebra` and `Finset.instGeneralizedBooleanAlgebra` give the two examples above.

<?decl GeneralizedBooleanAlgebra?>
:::

**Definition (Booleanisation).** Let $\alpha$ be a generalized Boolean algebra. Its *Booleanisation* is the set of the symbols $a$ and $a^c$ for $a \in \alpha$, two disjoint copies of $\alpha$, with the order of Section 6: $a \le b$ and $b^c \le a^c$ when $a \le b$ in $\alpha$, $a \le b^c$ when $a$ and $b$ are disjoint, and never $a^c \le b$.

The second copy holds formal complements, and $\bot^c$ is the top element. The rules copy the laws of a Boolean algebra.

::: mathlib
`Booleanisation` · `Mathlib.Order.Booleanisation`

The type `Booleanisation α` is the sum type `α ⊕ α`, with `Booleanisation.lift` and `Booleanisation.comp` for the two copies. The instance `Booleanisation.instBooleanAlgebra` gives the Boolean algebra, and the simp lemmas such as `Booleanisation.lift_le_comp` and `Booleanisation.comp_bot` give the rules.

<?decl Booleanisation?>
:::

**Definition (Symmetric difference).** Let $\alpha$ be a generalized Boolean algebra. The *symmetric difference* of $a, b \in \alpha$ is
$$a \mathbin{\Delta} b = (a \setminus b) \sqcup (b \setminus a).$$

For sets, $s \mathbin{\Delta} t$ is the set of the points that are in exactly one of $s$ and $t$. It measures how far $a$ is from $b$: $a \mathbin{\Delta} b = \bot$ holds exactly when $a = b$, since $a \setminus b = \bot$ means $a \le b$. The first properties are $a \mathbin{\Delta} \bot = a$, $a \mathbin{\Delta} a = \bot$, and $a \mathbin{\Delta} b = a \sqcup b$ when $a$ and $b$ are disjoint. The theorems below add commutativity and associativity.

::: mathlib
`symmDiff` · `Mathlib.Order.SymmDiff`

The definition `symmDiff a b` needs only `Max α` and `SDiff α`, and the scoped notation `a ∆ b` of the namespace `symmDiff` writes it. The formula is `symmDiff_def`. The first properties are `symmDiff_bot`, `symmDiff_self`, `symmDiff_eq_bot` and `Disjoint.symmDiff_eq_sup`, stated for a generalized co-Heyting algebra, which is a weaker class.

<?decl symmDiff?>
:::

**Definition (Biimplication).** Let $\alpha$ be a Heyting algebra. The *biimplication* of $a$ and $b$ is $a \Leftrightarrow b = (b \Rightarrow a) \sqcap (a \Rightarrow b)$.

It is the dual of the symmetric difference: it is $\top$ exactly when $a = b$. In a Boolean algebra it is the complement of $a \mathbin{\Delta} b$, and for propositions it is the logical equivalence.

::: mathlib
`bihimp` · `Mathlib.Order.SymmDiff`

The definition `bihimp a b` needs `Min α` and `HImp α`, with the scoped notation `a ⇔ b` and the formula `bihimp_def`. In a Boolean algebra, `compl_symmDiff` states $(a \mathbin{\Delta} b)^c = (a \Leftrightarrow b)$, and `bihimp_comm` and `bihimp_assoc` are the laws dual to those of this section.

<?decl bihimp?>
:::

**Definition (Disjointed family).** Let $\alpha$ be a generalized Boolean algebra, and let $\iota$ be a partial order in which each set $\{j \mid j < i\}$ is finite, such as $\mathbb{N}$. For a family $f : \iota \to \alpha$, the *disjointed family* is
$$d_i = f_i \setminus \bigsqcup_{j < i} f_j \qquad (i \in \iota),$$
and the *partial suprema* are $F_i = \bigsqcup_{j \le i} f_j$.

The term $d_i$ is the part of $f_i$ that no earlier term covers. The supremum is finite, so it exists in $\alpha$, and it is $\bot$ for a minimal $i$. So $d_i = f_i$ for a minimal $i$, and $d_i \le f_i$ for each $i$, because $a \setminus b \le a$. For $\iota = \mathbb{N}$, $d_0 = f_0$ and $d_{n+1} = f_{n+1} \setminus (f_0 \sqcup \dots \sqcup f_n)$.

::: mathlib
`disjointed` · `Mathlib.Order.Disjointed`

The definition `disjointed f i` needs `[GeneralizedBooleanAlgebra α]`, a preorder on `ι` and `LocallyFiniteOrderBot ι`, and `disjointed_apply` gives the formula with `Finset.Iio i`. The partial suprema are `partialSups f`, a monotone map. The first properties are `disjointed_le`, `disjointed_of_isMin`, `disjointed_zero` and `disjointed_succ`.

<?decl disjointed?>
:::

### Theorems and proofs

**Lemma (Intervals are Boolean algebras).** Let $\alpha$ be a generalized Boolean algebra and let $u \in \alpha$. The interval $[\bot, u]$ is a Boolean algebra with the complement $x^c = u \setminus x$. For $x, y \le u$, the difference of $\alpha$ is $x \setminus y = x \sqcap (u \setminus y)$.

*Proof.* The interval is closed under $\sqcup$ and $\sqcap$, so it is a bounded distributive lattice with bottom $\bot$ and top $u$. Let $x \le u$. Then $u \sqcap x = x$, and the two axioms for $u$ and $x$ say that $x \sqcup (u \setminus x) = u$ and $x \sqcap (u \setminus x) = \bot$. So $u \setminus x$ is a complement of $x$ in the interval, and it is below $u$ by the first axiom. For the last statement, let $x, y \le u$ and put $z = x \sqcap (u \setminus y)$. By distributivity, $(x \sqcap y) \sqcup z = x \sqcap (y \sqcup (u \setminus y)) = x \sqcap u = x$, and $(x \sqcap y) \sqcap z = x \sqcap (y \sqcap (u \setminus y)) = \bot$. So $z$ and $x \setminus y$ are both complements of $x \sqcap y$ in the interval $[\bot, x]$. By the uniqueness of complements in a distributive lattice, $z = x \setminus y$. $\square$

So a finite computation in $\alpha$ with $\sqcup$, $\sqcap$ and $\setminus$ takes place in the Boolean algebra $[\bot, u]$, where $u$ is the supremum of the elements that appear. There $x \setminus y = x \sqcap y^c$, and the laws of Section 2 apply.

**Proposition (The embedding into the Booleanisation).** Let $\alpha$ be a generalized Boolean algebra. The map $a \mapsto a$ from $\alpha$ to its Booleanisation is an injective lattice homomorphism. It sends $\bot$ to $\bot$ and preserves the difference.

*Proof idea.* The map is the inclusion of the first copy, so it is injective. The rules of the order on the first copy are the order of $\alpha$, so $\sqcup$ and $\sqcap$ of two elements of the first copy are computed in $\alpha$. Section 6 lists the formulas, among them the rules for the difference. $\square$

The proposition gives a second method of proof. An equation in $\sqcup$, $\sqcap$, $\bot$ and $\setminus$ that holds in each Boolean algebra holds in the Booleanisation of $\alpha$, and the injective embedding carries it back to $\alpha$.

::: mathlib
`Booleanisation.liftLatticeHom` · `Mathlib.Order.Booleanisation`

The bundled map is a `LatticeHom α (Booleanisation α)` with the function `Booleanisation.lift`. Its injectivity is `Booleanisation.liftLatticeHom_injective`, and `Booleanisation.lift_bot` and `Booleanisation.lift_sdiff_lift` give the bottom and the difference.

<?decl Booleanisation.liftLatticeHom?>
:::

**Proposition (Commutativity).** In a generalized Boolean algebra, $a \mathbin{\Delta} b = b \mathbin{\Delta} a$.

*Proof.* By definition, $a \mathbin{\Delta} b = (a \setminus b) \sqcup (b \setminus a)$ and $b \mathbin{\Delta} a = (b \setminus a) \sqcup (a \setminus b)$. The join is commutative. $\square$

**Theorem (Associativity of the symmetric difference).** In a generalized Boolean algebra, for all $a, b, c$,
$$(a \mathbin{\Delta} b) \mathbin{\Delta} c = a \mathbin{\Delta} (b \mathbin{\Delta} c).$$

*Proof.* Let $u = a \sqcup b \sqcup c$. All the elements of the proof are below $u$, so by the lemma they lie in the Boolean algebra $[\bot, u]$, with $x \setminus y = x \sqcap y^c$. The idea is to write $(a \mathbin{\Delta} b) \mathbin{\Delta} c$ as an expression that is symmetric in $a$, $b$ and $c$.

First, by distributivity and De Morgan,
$$(a \mathbin{\Delta} b) \setminus c = (a \sqcap b^c \sqcap c^c) \sqcup (b \sqcap a^c \sqcap c^c) = (a \setminus (b \sqcup c)) \sqcup (b \setminus (a \sqcup c)).$$
Second, $(a \mathbin{\Delta} b)^c = (a^c \sqcup b) \sqcap (b^c \sqcup a)$ by De Morgan. Expand the right side by distributivity. The terms $a^c \sqcap a$ and $b \sqcap b^c$ are $\bot$, so $(a \mathbin{\Delta} b)^c = (a^c \sqcap b^c) \sqcup (a \sqcap b)$. Hence
$$c \setminus (a \mathbin{\Delta} b) = (c \sqcap a^c \sqcap b^c) \sqcup (a \sqcap b \sqcap c) = (c \setminus (a \sqcup b)) \sqcup (a \sqcap b \sqcap c).$$
The join of the two parts is
$$(a \mathbin{\Delta} b) \mathbin{\Delta} c = (a \setminus (b \sqcup c)) \sqcup (b \setminus (a \sqcup c)) \sqcup (c \setminus (a \sqcup b)) \sqcup (a \sqcap b \sqcap c).$$
The right side does not change under a permutation of $a$, $b$ and $c$. Apply this formula to the triple $(b, c, a)$. It gives $(b \mathbin{\Delta} c) \mathbin{\Delta} a$, which is $a \mathbin{\Delta} (b \mathbin{\Delta} c)$ by commutativity. The two sides are the same symmetric expression. $\square$

The formula of the proof says that $(a \mathbin{\Delta} b) \mathbin{\Delta} c$ is the part of $u$ that is in an odd number of $a$, $b$ and $c$. With the theorem, $\Delta$ is a commutative group law with neutral element $\bot$, in which each element is its own inverse. In a Boolean algebra $\sqcap$ distributes over $\Delta$, so $(\alpha, \Delta, \sqcap)$ is a ring in which $x^2 = x$ for each $x$, a Boolean ring.

::: mathlib
`symmDiff_assoc` · `Mathlib.Order.SymmDiff`

Mathlib proves the theorem for `GeneralizedBooleanAlgebra α` with the two formulas `symmDiff_sdiff` and `sdiff_symmDiff` of the proof. Commutativity is `symmDiff_comm`, which needs only a generalized co-Heyting algebra. The distributive law is `inf_symmDiff_distrib_left`, and `symmDiff_symmDiff_cancel_left` gives $a \mathbin{\Delta} (a \mathbin{\Delta} b) = b$.

<?decl symmDiff_assoc?>
:::

For the rest of the section, $\alpha$ is a generalized Boolean algebra, $\iota$ is a partial order in which each set $\{j \mid j < i\}$ is finite, $f : \iota \to \alpha$ is a family, $d$ is its disjointed family and $F$ is its family of partial suprema. Write $S_i = \bigsqcup_{j < i} f_j$, so that $d_i = f_i \setminus S_i$. Two facts of a generalized Boolean algebra are used often: $x \sqcap (y \setminus x) = \bot$, and $x \sqcup (y \setminus x) = x \sqcup y$. Both follow from the lemma on intervals, in the Boolean algebra $[\bot, x \sqcup y]$.

**Proposition (The disjointed family is disjoint).** Suppose that $\iota$ is a linear order. Then $d_i \sqcap d_j = \bot$ for all $i \ne j$.

*Proof.* Since $\iota$ is linear, one can assume $i < j$. Then $f_i$ is a term of the supremum $S_j$, so $d_i \le f_i \le S_j$. The term $d_j = f_j \setminus S_j$ satisfies $S_j \sqcap (f_j \setminus S_j) = \bot$. So $d_i \sqcap d_j \le S_j \sqcap d_j = \bot$. $\square$

**Proposition (The partial suprema do not change).** For each $i \in \iota$, $\bigsqcup_{j \le i} d_j = \bigsqcup_{j \le i} f_j$.

*Proof.* Write $D_i$ for the left side. Since $d_j \le f_j$ for each $j$, $D_i \le F_i$. For the other inequality, it is sufficient to prove $f_i \le D_i$ for each $i$: then $f_j \le D_j \le D_i$ for each $j \le i$, and $F_i \le D_i$. The set $\{j \mid j < i\}$ is finite for each $i$, so the relation $<$ on $\iota$ is well-founded, and induction on $i$ is possible. Assume that $f_j \le D_j$ for each $j < i$. Then $f_j \le D_i$ for each $j < i$, so $S_i \le D_i$. Hence
$$f_i \le S_i \sqcup f_i = S_i \sqcup (f_i \setminus S_i) = S_i \sqcup d_i \le D_i. \qquad \square$$

**Proposition (Uniqueness).** Let $e : \iota \to \alpha$ be a family with $e_i \sqcap e_j = \bot$ for all $i < j$, and with the same partial suprema as $f$. Then $e = d$.

*Proof.* Fix $i$ and put $T_i = \bigsqcup_{j < i} e_j$. For $j < i$, each $k \le j$ satisfies $k < i$, so $T_i$ is also the supremum of the partial suprema of $e$ at the points $j < i$. The same holds for $S_i$ and $f$. The partial suprema of $e$ and $f$ are equal, so $T_i = S_i$. Now $e_i \le \bigsqcup_{j \le i} e_j = F_i = f_i \sqcup S_i$, and $e_i \sqcap S_i = e_i \sqcap T_i = \bot$ by the hypothesis and distributivity. So
$$e_i = e_i \setminus S_i \le (f_i \sqcup S_i) \setminus S_i = f_i \setminus S_i = d_i.$$
In the other direction, $f_i \le F_i = e_i \sqcup T_i = e_i \sqcup S_i$, so $d_i = f_i \setminus S_i \le (e_i \sqcup S_i) \setminus S_i \le e_i$. The steps use the formula $(x \sqcup y) \setminus y = x \setminus y$ and the monotonicity of $x \mapsto x \setminus y$, both true in the Boolean algebra $[\bot, x \sqcup y]$ of the lemma. $\square$

**Corollary (The supremum of all terms).** Suppose that $\alpha$ is a complete Boolean algebra. Then $\bigsqcup_{i \in \iota} d_i = \bigsqcup_{i \in \iota} f_i$.

*Proof.* Each $f_i$ is below $F_i = \bigsqcup_{j \le i} d_j$ by the proposition, so it is below $\bigsqcup_i d_i$. The other inequality follows from $d_i \le f_i$. $\square$

**Corollary (A finite type of indices).** Suppose that $\iota$ is finite. Then $\bigsqcup_{i \in \iota} d_i = \bigsqcup_{i \in \iota} f_i$, as finite suprema in $\alpha$.

*Proof.* The proof of the previous corollary applies, since all the suprema are finite. $\square$

**Corollary (Disjoint refinement of a finite family).** Let $\iota$ be a finite set with no order, and let $f : \iota \to \alpha$. There is a family $g$ with $g_i \le f_i$ for each $i$, $g_i \sqcap g_j = \bot$ for all $i \ne j$, and $\bigsqcup_i g_i = \bigsqcup_i f_i$.

*Proof.* Choose a bijection of $\iota$ with $\{0, 1, \dots, n - 1\}$. It gives a linear order on $\iota$, and each set $\{j \mid j < i\}$ is finite. Take for $g$ the disjointed family of $f$. Then $g \le f$ by the definition, $g$ is pairwise disjoint by the first proposition, and the suprema agree by the previous corollary. $\square$

::: mathlib
`partialSups_disjointed` · `Mathlib.Order.Disjointed`

The proposition on partial suprema is `partialSups_disjointed`, an equation of the monotone maps `partialSups (disjointed f) = partialSups f`. Disjointness is `disjoint_disjointed`, stated as `Pairwise (Disjoint on disjointed f)` for a linear order. The uniqueness is `disjointed_unique`, and the three corollaries are `iSup_disjointed`, `Fintype.sup_disjointed` and `Fintype.exists_disjointed_le`.

<?decl partialSups_disjointed?>
:::

### Examples

**Example (Sets).** For $s = \{1, 2, 3\}$ and $t = \{3, 4\}$, $s \mathbin{\Delta} t = \{1, 2\} \cup \{4\} = \{1, 2, 4\}$. With $r = \{1, 4\}$, $(s \mathbin{\Delta} t) \mathbin{\Delta} r = \{2\}$ and $t \mathbin{\Delta} r = \{1, 3\}$, so $s \mathbin{\Delta} (t \mathbin{\Delta} r) = \{2\}$, as associativity says. The point $2$ is the only point in an odd number of the three sets.

**Example (Propositions and parity).** For propositions, $p \mathbin{\Delta} q$ is the exclusive or (`symmDiff_eq_xor`). For finite sets, the number of elements of $s \mathbin{\Delta} t$ is $|s| + |t| - 2|s \cap t|$. So $|s \mathbin{\Delta} t|$ and $|s| + |t|$ have the same parity, and $s \mapsto |s| \bmod 2$ is a group homomorphism from $(\mathcal{P}(X), \Delta)$ to $\mathbb{Z}/2$ for a finite set $X$.

**Example (Initial intervals).** Let $f_n = \{0, 1, \dots, n\} \subseteq \mathbb{N}$. Then $S_n = \{0, \dots, n - 1\}$, so $d_n = \{n\}$. The disjointed family consists of the singletons, and its partial suprema are again the sets $f_n$.

**Example (Multiples).** Let $f_n$ be the set of the multiples of $n + 2$ in $\mathbb{N}$. Then $d_0$ is the set of the even numbers, $d_1$ the odd multiples of $3$, and $d_2 = \emptyset$, since each multiple of $4$ is even.

**Counterexample (An order that is not linear).** Let $\iota = \{0, x, y\}$ with $0 < x$, $0 < y$, and $x$, $y$ incomparable. Let $f_0 = \emptyset$ and $f_x = f_y = \{1\}$. Then $d_x = d_y = \{1\}$, and the family is not disjoint. So the first proposition needs a linear order.

### The library around it

- `symmDiff_comm`: the commutativity $a \mathbin{\Delta} b = b \mathbin{\Delta} a$, for a generalized co-Heyting algebra.
- `disjoint_disjointed`: for a linear order of indices, the terms of `disjointed f` are pairwise disjoint.
- `disjointed_unique`: a family $e$ with $e_i$, $e_j$ disjoint for $i < j$ and the partial suprema of $f$ is `disjointed f`.
- `iSup_disjointed`: in a complete Boolean algebra, $\bigsqcup_i d_i = \bigsqcup_i f_i$.
- `Fintype.sup_disjointed`: for a finite type of indices, the finite supremum of `disjointed f` is that of $f$.
- `Fintype.exists_disjointed_le`: a family over a finite type has a pairwise disjoint family below it with the same supremum.

### Exercises

1. (A) Compute $\{1, 2\} \mathbin{\Delta} \{2, 3\} \mathbin{\Delta} \{3, 1\}$, and prove that $a \mathbin{\Delta} b = a \sqcup b$ when $a \sqcap b = \bot$.
2. (A) Compute the disjointed family of $f_n = \{k \in \mathbb{N} \mid k \le 2n\}$.
3. (B) Prove that $a \mathbin{\Delta} c \le (a \mathbin{\Delta} b) \sqcup (b \mathbin{\Delta} c)$ in a generalized Boolean algebra.
4. (B) Prove that $x \sqcap (y \mathbin{\Delta} z) = (x \sqcap y) \mathbin{\Delta} (x \sqcap z)$, and deduce that a Boolean algebra is a Boolean ring.
5. (B) Show that $d = f$ when the terms $f_i$ are already pairwise disjoint.

### Notes and history

The disjointed sequence is the standard step in the proof of the countable additivity of a measure from finite additivity. The references are Halmos, *Lectures on Boolean Algebras*, and Davey and Priestley, *Introduction to Lattices and Order*.

### Reference

<?reference?>
