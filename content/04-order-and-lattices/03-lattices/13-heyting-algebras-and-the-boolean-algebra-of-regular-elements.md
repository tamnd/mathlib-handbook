---
title: Heyting algebras and the Boolean algebra of regular elements
kind: theory
modules:
  - Mathlib.Order.Heyting.Basic
  - Mathlib.Order.Heyting.Regular
explains:
  E3: [HeytingAlgebra, Heyting.Regular]
  E2: [GeneralizedHeytingAlgebra, GeneralizedCoheytingAlgebra, CoheytingAlgebra, Heyting.IsRegular, BiheytingAlgebra]
  E1: auto
lower:
  GeneralizedHeytingAlgebra: "the class HeytingAlgebra without the bottom element and the pseudo-complement; HeytingAlgebra extends it and all its theory is in HeytingAlgebra"
  GeneralizedCoheytingAlgebra: "the order dual of GeneralizedHeytingAlgebra, a lattice with a bottom and a difference; its theory is the dual of the theory of HeytingAlgebra"
  CoheytingAlgebra: "the order dual of HeytingAlgebra, by the instances OrderDual.instCoheytingAlgebra and OrderDual.instHeytingAlgebra"
  Heyting.IsRegular: "the predicate that defines the elements of the subtype Heyting.Regular, which has the E3 treatment"
  BiheytingAlgebra: "the class of the lattices that are both HeytingAlgebra and CoheytingAlgebra, with no new axiom"
families: []
requires: [V04.C01, V04.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Heyting algebras and the Boolean algebra of regular elements

### Overview

A Boolean algebra is the algebra of classical logic. A Heyting algebra is the algebra of intuitionistic logic, in which the law of excluded middle $a \sqcup \neg a = \top$ can fail. Section 2 of this chapter defines Heyting algebras and proves that they are distributive. Section 7 is a guide to the Mathlib library for them. This section gives the theory: the definition with its first properties, the dual notion of a co-Heyting algebra, and the main theorem, which says that the regular elements of a Heyting algebra form a Boolean algebra.

An element $a$ is *regular* if $\neg \neg a = a$. In a Boolean algebra each element is regular. In a Heyting algebra the map $a \mapsto \neg \neg a$ sends each element to the least regular element above it, and the regular elements form a Boolean algebra for a new join. So each Heyting algebra contains a Boolean algebra, and the double negation is the way to go from the first to the second. In logic, this is the double negation translation of classical logic into intuitionistic logic. In topology, the regular elements of the Heyting algebra of open sets are the regular open sets.

This section writes $a^c$ for the pseudo-complement $a \Rightarrow \bot$, as Section 7 and Mathlib do. Section 2 writes $\neg a$ for the same element. The section uses distributive lattices, complements and Boolean algebras from Section 2.

### Definitions

**Definition (Heyting algebra).** A *Heyting algebra* is a bounded lattice $\alpha$ with a binary operation $\Rightarrow$, the *implication*, such that for all $a, b, x \in \alpha$
$$x \le (a \Rightarrow b) \iff x \sqcap a \le b.$$
The *pseudo-complement* of $a$ is $a^c = (a \Rightarrow \bot)$.

The axiom says that $a \Rightarrow b$ is the greatest element $x$ with $x \sqcap a \le b$. So the implication is unique when it exists: it is determined by the order. A finite nonempty distributive lattice always has it, since the set $\{x \mid x \sqcap a \le b\}$ is finite, nonempty and closed under $\sqcup$ by distributivity, so its supremum is its greatest element. The first properties follow from the axiom with a suitable $x$.

1. *Modus ponens*: $a \sqcap (a \Rightarrow b) \le b$. Take $x = a \Rightarrow b$.
2. $a \Rightarrow b = \top$ if and only if $a \le b$. Take $x = \top$: then $\top \le (a \Rightarrow b)$ if and only if $a \le b$.
3. $a^c$ is the greatest element disjoint from $a$, since $x \le a^c$ if and only if $x \sqcap a \le \bot$.
4. The map $x \mapsto x^c$ is antitone: if $a \le b$, then $b^c \sqcap a \le b^c \sqcap b = \bot$, so $b^c \le a^c$.
5. $\bot^c = \top$ and $\top^c = \bot$: each $x$ is disjoint from $\bot$, and only $\bot$ is disjoint from $\top$.
6. $\alpha$ is a distributive lattice, by the theorem *Heyting algebras are distributive* of Section 2.

::: mathlib
`HeytingAlgebra` · `Mathlib.Order.Heyting.Basic`

The class `HeytingAlgebra α` extends `GeneralizedHeytingAlgebra α`, `OrderBot α` and `Compl α`. The implication is `a ⇨ b`, its axiom is `le_himp_iff` in the form $a \le (b \Rightarrow c) \iff a \sqcap b \le c$, and the axiom `himp_bot` says that `aᶜ` is $a \Rightarrow \bot$. The constructor `HeytingAlgebra.ofHImp` builds the structure from a bounded distributive lattice and an implication.

<?decl HeytingAlgebra?>
:::

**Definition (Generalized Heyting algebra).** A *generalized Heyting algebra* is a lattice with a top element and an implication that satisfies the axiom of a Heyting algebra. It need not have a bottom element.

This class holds the part of the theory that does not need $\bot$, such as the rules for $\Rightarrow$ and the distributive law. The interval $(0, 1]$ of $\mathbb{R}$ is an example without a bottom element, with $a \Rightarrow b = 1$ for $a \le b$ and $a \Rightarrow b = b$ for $a > b$.

**Definition (Co-Heyting algebra).** A *co-Heyting algebra* is a bounded lattice with a binary operation $\setminus$, the *difference*, such that for all $a, b, c$
$$a \setminus b \le c \iff a \le b \sqcup c.$$
The *negation* of $a$ is ${\sim} a = \top \setminus a$. A *generalized co-Heyting algebra* is a lattice with a bottom element and a difference with the same axiom.

The axiom is the axiom of a Heyting algebra in the order dual: the difference $a \setminus b$ of $\alpha$ is the implication $b \Rightarrow a$ of the dual. So each theorem about Heyting algebras gives a theorem about co-Heyting algebras. The closed sets of a topological space form a co-Heyting algebra, and the finite sets of a type form a generalized co-Heyting algebra with the set difference.

**Definition (Bi-Heyting algebra).** A *bi-Heyting algebra* is a bounded lattice that is both a Heyting algebra and a co-Heyting algebra. Each Boolean algebra and each bounded linear order is a bi-Heyting algebra.

**Definition (Regular element).** An element $a$ of a Heyting algebra is *regular* if $a^{cc} = a$.

The predicate selects the elements that behave as in a Boolean algebra. Since $a \le a^{cc}$ always holds, by the lemma below, $a$ is regular exactly when $a^{cc} \le a$.

**Definition (The algebra of regular elements).** Let $\alpha$ be a Heyting algebra. The set of its regular elements, with the order of $\alpha$, is
$$\operatorname{Reg}(\alpha) = \{a \in \alpha \mid a^{cc} = a\}.$$

The algebra $\operatorname{Reg}(\alpha)$ is the Boolean part of $\alpha$. Its first properties are in the lemma below: it contains each pseudo-complement $b^c$, it contains $\bot$ and $\top$, and it is closed under $\sqcap$ and $\Rightarrow$. It is not closed under the join of $\alpha$, so it is not a sublattice in general. The main theorem gives it a new join, $(a \sqcup b)^{cc}$, and with this join it is a Boolean algebra.

::: mathlib
`Heyting.Regular` · `Mathlib.Order.Heyting.Regular`

The type `Heyting.Regular α` is the subtype of the elements `a` with `Heyting.IsRegular a`, for `[HeytingAlgebra α]`. The coercion is `Heyting.Regular.val`, and it is injective by `Heyting.Regular.coe_injective`. The instance `Heyting.Regular.instBooleanAlgebra` is the main theorem of this section.

<?decl Heyting.Regular?>
:::

### Theorems and proofs

**Lemma (The double pseudo-complement).** Let $\alpha$ be a Heyting algebra and let $a, b \in \alpha$.

1. $a \le a^{cc}$.
2. $a^{ccc} = a^c$. So each pseudo-complement is regular.
3. If $a \le b$, then $a^{cc} \le b^{cc}$.
4. $(a \sqcup b)^c = a^c \sqcap b^c$.

*Proof.* 1. By property 3 of the definition, $a \le a^{cc}$ means $a \sqcap a^c = \bot$, and this is true because $a^c$ is disjoint from $a$. 2. Part 1 for $a^c$ gives $a^c \le a^{ccc}$. The map $x \mapsto x^c$ is antitone, so part 1 gives $a^{ccc} \le a^c$. 3. Apply the antitone map $x \mapsto x^c$ two times. 4. An element $x$ is disjoint from $a \sqcup b$ if and only if it is disjoint from $a$ and from $b$, because $x \sqcap (a \sqcup b) = (x \sqcap a) \sqcup (x \sqcap b)$ by distributivity. So $x \le (a \sqcup b)^c$ if and only if $x \le a^c$ and $x \le b^c$, that is $x \le a^c \sqcap b^c$. Two elements with the same lower bounds are equal. $\square$

The other law of De Morgan, $(a \sqcap b)^c = a^c \sqcup b^c$, is false in general. In the Heyting algebra of open sets of $\mathbb{R}$, the open sets $(-\infty, 0)$ and $(0, \infty)$ have pseudo-complements $(0, \infty)$ and $(-\infty, 0)$. Their intersection is empty, so $(a \sqcap b)^c = \mathbb{R}$, but $a^c \cup b^c = \mathbb{R} \setminus \{0\}$.

**Lemma (Closure properties of the regular elements).** Let $\alpha$ be a Heyting algebra and let $a, b \in \alpha$ be regular. Then $\bot$, $\top$, $a \sqcap b$ and $a \Rightarrow b$ are regular.

*Proof.* By property 5 of the definition, $\bot^{cc} = \top^c = \bot$ and $\top^{cc} = \bot^c = \top$. Next, $a \sqcap b \le a$, so part 3 of the previous lemma gives $(a \sqcap b)^{cc} \le a^{cc} = a$, and in the same way $(a \sqcap b)^{cc} \le b$. So $(a \sqcap b)^{cc} \le a \sqcap b$, and part 1 gives the equality. For the implication, let $i = a \Rightarrow b$ and $z = a \sqcap b^c$. Then $z \sqcap i \le (a \sqcap i) \sqcap b^c \le b \sqcap b^c = \bot$ by modus ponens, so $z \le i^c$. So $i^{cc} \sqcap z \le i^{cc} \sqcap i^c = \bot$, that is $(i^{cc} \sqcap a) \sqcap b^c = \bot$. This says $i^{cc} \sqcap a \le b^{cc} = b$, and the axiom gives $i^{cc} \le a \Rightarrow b = i$. $\square$

The proof for the implication uses only that $b$ is regular. So $a \Rightarrow b$ is regular for each $a$ when $b$ is regular, and in particular $a^c = (a \Rightarrow \bot)$ is regular, which is part 2 of the previous lemma again.

::: mathlib
`Heyting.IsRegular` · `Mathlib.Order.Heyting.Regular`

The predicate `Heyting.IsRegular a` is the equation `aᶜᶜ = a`, and it needs only `[Compl α]`. The lemmas `Heyting.isRegular_bot`, `Heyting.isRegular_top`, `Heyting.IsRegular.inf` and `Heyting.IsRegular.himp` are the closure lemma, and `Heyting.isRegular_compl` is part 2 of the previous lemma.

<?decl Heyting.IsRegular?>
:::

**Theorem (The regular elements form a Boolean algebra).** Let $\alpha$ be a Heyting algebra. With the order of $\alpha$, the set $\operatorname{Reg}(\alpha)$ is a Boolean algebra. Its bottom and top are $\bot$ and $\top$, the meet of $a$ and $b$ is $a \sqcap b$, the join of $a$ and $b$ is $(a \sqcup b)^{cc}$, and the complement of $a$ is $a^c$.

*Proof.* The proof has four steps.

*Step 1: the bounds and the meet.* By the closure lemma, $\bot$, $\top$ and $a \sqcap b$ are in $\operatorname{Reg}(\alpha)$ for $a, b \in \operatorname{Reg}(\alpha)$. An element that is the least or the greatest element of $\alpha$, or the greatest lower bound of $a$ and $b$ in $\alpha$, keeps this property in a subset that contains it. So these are the bounds and the meet of $\operatorname{Reg}(\alpha)$.

*Step 2: the join.* Let $a, b \in \operatorname{Reg}(\alpha)$ and let $j = (a \sqcup b)^{cc}$. By part 2 of the first lemma, $j$ is a pseudo-complement, so $j$ is regular. By part 1, $a \le a \sqcup b \le j$, and also $b \le j$. Let $c \in \operatorname{Reg}(\alpha)$ with $a \le c$ and $b \le c$. Then $a \sqcup b \le c$, so $j \le c^{cc} = c$ by part 3. So $j$ is the least upper bound of $a$ and $b$ in $\operatorname{Reg}(\alpha)$, and $\operatorname{Reg}(\alpha)$ is a bounded lattice.

*Step 3: distributivity.* Let $a, b \in \operatorname{Reg}(\alpha)$. By the closure lemma, $a \Rightarrow b \in \operatorname{Reg}(\alpha)$. For $x \in \operatorname{Reg}(\alpha)$, the axiom of $\alpha$ says $x \le (a \Rightarrow b)$ if and only if $x \sqcap a \le b$, and $x \sqcap a$ is the meet in $\operatorname{Reg}(\alpha)$ by Step 1. So the implication of $\alpha$ satisfies the axiom of a Heyting algebra in $\operatorname{Reg}(\alpha)$. By the theorem *Heyting algebras are distributive* of Section 2, $\operatorname{Reg}(\alpha)$ is a distributive lattice.

*Step 4: complements.* Let $a \in \operatorname{Reg}(\alpha)$. Then $a^c \in \operatorname{Reg}(\alpha)$, and $a \sqcap a^c = \bot$. For the join, part 4 of the first lemma gives $(a \sqcup a^c)^c = a^c \sqcap a^{cc}$, and this is $\bot$ because $a^{cc}$ is the pseudo-complement of $a^c$. So the join of $a$ and $a^c$ in $\operatorname{Reg}(\alpha)$ is $(a \sqcup a^c)^{cc} = \bot^c = \top$. So $a^c$ is a complement of $a$ in $\operatorname{Reg}(\alpha)$.

A distributive bounded lattice in which each element has a complement is a Boolean algebra, by the definition of Section 2. $\square$

The proof also shows that the map $a \mapsto a^{cc}$ from $\alpha$ to $\operatorname{Reg}(\alpha)$ sends $a$ to the least regular element above $a$. Indeed, $a \le a^{cc}$, and if $c$ is regular with $a \le c$, then $a^{cc} \le c^{cc} = c$. Chapter 6 calls a pair of maps of this kind a Galois insertion.

**Corollary (When a Heyting algebra is Boolean).** For a Heyting algebra $\alpha$, the following are equivalent.

1. $\alpha$ is a Boolean algebra with complement $a \mapsto a^c$.
2. Each element of $\alpha$ is regular.
3. $a \sqcup a^c = \top$ for each $a \in \alpha$.

*Proof.* If 1 holds, $a^c$ is the complement of $a$, and $a$ is a complement of $a^c$. By the uniqueness of complements in a distributive lattice, Section 2, $a^{cc} = a$. If 2 holds, then $\operatorname{Reg}(\alpha) = \alpha$, the join $(a \sqcup b)^{cc}$ is $a \sqcup b$, and the theorem gives 1, which contains 3. If 3 holds, then $a^{cc} = a^{cc} \sqcap (a \sqcup a^c) = (a^{cc} \sqcap a) \sqcup (a^{cc} \sqcap a^c) = a \sqcup \bot = a$, with $a^{cc} \sqcap a = a$ by part 1 of the first lemma. So 2 holds. $\square$

**Proposition (Duality).** The order dual of a Heyting algebra is a co-Heyting algebra, with $a \setminus b = (b \Rightarrow a)$ and ${\sim} a = a^c$. The order dual of a co-Heyting algebra is a Heyting algebra.

*Proof.* In the dual order $\le'$, the meet is $\sqcup$ and the join is $\sqcap$. Define $a \setminus b = (b \Rightarrow a)$. Then $a \setminus b \le' c$ means $c \le (b \Rightarrow a)$, which holds if and only if $c \sqcap b \le a$, that is $a \le' b \sqcup' c$. The top of the dual is $\bot$, so ${\sim} a = (a \Rightarrow \bot) = a^c$. The second claim has the same proof with the roles exchanged. $\square$

### Examples

**Example (A chain with three elements).** Let $\alpha = \{0, 1, 2\}$ with $0 < 1 < 2$. Each bounded linear order is a Heyting algebra, with $a \Rightarrow b = 2$ if $a \le b$ and $a \Rightarrow b = b$ if $a > b$: for $a > b$, $\min(x, a) \le b$ holds if and only if $x \le b$. So $0^c = 2$, $1^c = 0$ and $2^c = 0$. The element $1$ is not regular, since $1^{cc} = 0^c = 2$. So $\operatorname{Reg}(\alpha) = \{0, 2\}$, the Boolean algebra with two elements. The law of excluded middle fails at $1$: $1 \sqcup 1^c = 1 \ne 2$.

**Example (The divisors of 12).** Let $\alpha$ be the set of the divisors of $12$ under divisibility, with $\sqcap = \gcd$, $\sqcup = \operatorname{lcm}$, $\bot = 1$ and $\top = 12$. It is a finite distributive lattice, so it is a Heyting algebra. The pseudo-complement $a^c$ is the greatest divisor of $12$ that is coprime to $a$. So $1^c = 12$, $2^c = 3$, $3^c = 4$, $4^c = 3$, $6^c = 1$ and $12^c = 1$. Then $2^{cc} = 4$ and $6^{cc} = 12$, so $2$ and $6$ are not regular, and
$$\operatorname{Reg}(\alpha) = \{1, 3, 4, 12\}.$$
This is a Boolean algebra with four elements, with complements $3^c = 4$ and $4^c = 3$. The join of $3$ and $4$ in $\operatorname{Reg}(\alpha)$ is $\operatorname{lcm}(3, 4)^{cc} = 12$. In this example the join of $\alpha$ is also a join in $\operatorname{Reg}(\alpha)$, but the double complement of $2$ is not $2$: the regular elements forget the difference between $2$ and $4$.

**Example (The open sets of the real line).** The open subsets of $\mathbb{R}$ form a Heyting algebra, by Section 2. The pseudo-complement $U^c$ is the interior of $\mathbb{R} \setminus U$, the largest open set disjoint from $U$. So $U^{cc}$ is the interior of the closure of $U$, and the regular elements are the *regular open sets*, the open sets that are the interior of their closure. An open interval is regular. Let $U = (0, 1)$ and $V = (1, 2)$. Then $U \cup V$ is not regular: its closure is $[0, 2]$, with interior $(0, 2)$. So the join of $U$ and $V$ in $\operatorname{Reg}(\alpha)$ is $(0, 2)$, and it is not the union. The theorem gives the result that the regular open sets of $\mathbb{R}$ form a Boolean algebra, with the complement $U \mapsto$ the interior of $\mathbb{R} \setminus U$.

**Example (A generalized co-Heyting algebra).** The finite subsets of $\mathbb{N}$ form a lattice with bottom $\emptyset$ and no top. The set difference satisfies $s \setminus t \subseteq u$ if and only if $s \subseteq t \cup u$, so they form a generalized co-Heyting algebra. They do not form a co-Heyting algebra, because there is no top element.

### The library around it

The classes are in `Mathlib.Order.Heyting.Basic`. The axiom of the implication is `le_himp_iff`, the axiom of the pseudo-complement is `himp_bot`, and the distributive law is the instance `GeneralizedHeytingAlgebra.toDistribLattice`. For the dual notions the axioms are `sdiff_le_iff` and `top_sdiff'`. The instance `Order.Frame.toHeytingAlgebra` makes each frame of Chapter 4 a Heyting algebra, and `Prop.instHeytingAlgebra` gives the propositions, with the formulas `himp_iff_imp` and `compl_iff_not`.

- `GeneralizedHeytingAlgebra`: the class of a lattice with a top and an implication `⇨` that satisfies `le_himp_iff`; `HeytingAlgebra.toGeneralizedHeytingAlgebra` is the forgetful instance.
- `GeneralizedCoheytingAlgebra`: the class of a lattice with a bottom and a difference `\` that satisfies `sdiff_le_iff`, with the instance `GeneralizedBooleanAlgebra.toGeneralizedCoheytingAlgebra` for the finite sets.
- `CoheytingAlgebra`: the class of a bounded lattice with a difference and a negation such that $\top \setminus a$ is the negation of $a$; `OrderDual.instCoheytingAlgebra` and `OrderDual.instHeytingAlgebra` are the proposition on duality.
- `BiheytingAlgebra`: the class that extends `HeytingAlgebra` and `CoheytingAlgebra`, with the instance `BooleanAlgebra.toBiheytingAlgebra` and the definition `LinearOrder.toBiheytingAlgebra` of Section 7.

The first lemma of this section is `le_compl_compl`, `compl_compl_compl`, `compl_anti` and `compl_sup_distrib`. The property of $a^c$ as the greatest disjoint element is `le_compl_iff_disjoint_right`, and the other law of De Morgan holds in one direction, `compl_sup_compl_le`. The lemma `himp_eq_top_iff` is property 2 of the definition, and `inf_himp_le` is modus ponens.

The module `Mathlib.Order.Heyting.Regular` has the algebra of regular elements. The lemmas `Heyting.Regular.coe_inf`, `Heyting.Regular.coe_himp`, `Heyting.Regular.coe_compl`, `Heyting.Regular.coe_bot` and `Heyting.Regular.coe_top` say that these operations are computed in $\alpha$, and `Heyting.Regular.coe_sup` gives the join $(a \sqcup b)^{cc}$. The order is the order of $\alpha$, by `Heyting.Regular.coe_le_coe`. The map $a \mapsto a^{cc}$ is `Heyting.Regular.toRegular`, and `Heyting.Regular.gi` is the Galois insertion of the remark after the theorem. The corollary is in two lemmas: `Heyting.isRegular_of_boolean` says that each element of a Boolean algebra is regular, and the constructor `BooleanAlgebra.ofRegular` makes a Boolean algebra from a Heyting algebra in which each $a \sqcup a^c$ is regular.

### Exercises

1. (A) In the chain $\{0, 1, 2, 3\}$, compute $a^c$ and $a^{cc}$ for each $a$, and find $\operatorname{Reg}(\alpha)$.
2. (A) Show that $(a \sqcap b)^c = (a \Rightarrow b^c)$ in a Heyting algebra.
3. (B) Prove $(a \sqcap b)^{cc} = a^{cc} \sqcap b^{cc}$ in a Heyting algebra. *Hint:* use Exercise 2 and the method of the closure lemma.
4. (B) Find the regular elements of the Heyting algebra of the divisors of $72$, and check that they form a Boolean algebra with four elements.
5. (B) Let $\alpha$ be a finite distributive lattice in which each element is regular. Show that $\alpha$ is a Boolean algebra, and give the complement of each element.
6. (B) Show that the regular open sets of $\mathbb{R}$ are not closed under finite unions, and that the join of $(0, 1)$ and $(2, 3)$ in $\operatorname{Reg}(\alpha)$ is their union.
7. (C) Let $\alpha$ be a Heyting algebra. Show that the map $a \mapsto a^{cc}$ from $\alpha$ to $\operatorname{Reg}(\alpha)$ keeps $\sqcap$, $\Rightarrow$, $\bot$ and $\top$, and that it sends the join of $\alpha$ to the join of $\operatorname{Reg}(\alpha)$.

### Notes and history

Heyting algebras carry the name of Arend Heyting. They are the algebraic models of intuitionistic logic. The Lindenbaum algebra of intuitionistic propositional logic is a Heyting algebra, and the open sets of a topological space give its standard models. The theorem on regular elements is the algebraic form of the theorem of Glivenko: a formula of propositional logic is a classical tautology if and only if its double negation is an intuitionistic tautology. The Boolean algebra of the regular open sets of a space is a standard tool in set theory, in the method of forcing.

### Reference

<?reference?>
