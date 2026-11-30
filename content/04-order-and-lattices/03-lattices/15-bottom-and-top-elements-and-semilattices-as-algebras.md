---
title: Bottom and top elements and semilattices as algebras
kind: theory
modules:
  - Mathlib.Order.Notation
  - Mathlib.Order.BoundedOrder.Basic
  - Mathlib.Order.Lattice
  - Mathlib.Order.Atoms
  - Mathlib.Order.Atoms.Finite
explains:
  E2: [Bot, Top, OrderBot, OrderTop, SemilatticeSup.mk', Compl, IsAtom, IsCoatom, isAtom_dual_iff_isCoatom, isCoatom_dual_iff_isAtom, isSimpleOrder_iff_isCoatom_bot, Finite.to_isCoatomic]
  E1: auto
lower:
  Bot: "the notation class of the symbol for the bottom, with no axiom, used by OrderBot"
  Top: "the notation class of the symbol for the top, with no axiom, used by OrderTop"
  OrderBot: "the bottom half of BoundedOrder, which Section 1 treats"
  OrderTop: "the top half of BoundedOrder, which Section 1 treats"
  SemilatticeSup.mk': "the form of Lattice.mk' for one operation, with the same proof"
  Compl: "the notation class of the complement symbol, with no axiom, used by BooleanAlgebra and HeytingAlgebra"
  IsAtom: "an element that covers the bottom by bot_covBy_iff, with its library in Section 5"
  IsCoatom: "the order dual of IsAtom"
  isAtom_dual_iff_isCoatom: "a restatement of IsCoatom through the dual order, true by definition"
  isCoatom_dual_iff_isAtom: "the dual form of isAtom_dual_iff_isCoatom"
  isSimpleOrder_iff_isCoatom_bot: "the order dual of isSimpleOrder_iff_isAtom_top of Section 5"
  Finite.to_isCoatomic: "the dual of Finite.to_isAtomic of Section 5"
families: []
requires: [V04.C01]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Bottom and top elements and semilattices as algebras

### Overview

Section 1 defined a bounded order as a partial order with a least element $\bot$ and a greatest element $\top$. Many orders have only one of the two. The natural numbers have $0$ as least element and no greatest element, and the finite subsets of $\mathbb{N}$ have $\emptyset$ as least element and no greatest element. So the two halves of a bounded order are useful alone. This section separates them. It also separates the symbol from the axiom: Mathlib has a class that only gives a name to an element $\bot$, and a second class that says that this element is below each element.

The second part of the section is the analogue of the theorem of Section 1 on lattices as algebras, for one operation. A join semilattice is the same thing as a set with a binary operation that is commutative, associative and idempotent. With a bottom element, it is the same thing as a commutative monoid in which each element is idempotent. This view lets an order be built from an operation, as for the least common multiple on $\mathbb{N}$.

The third part treats the atoms, the elements just above $\bot$, and the coatoms, the elements just below $\top$. Section 5 is the guide to their library. This section proves the duality of atoms and coatoms, the description of the simple orders by one coatom, and that a finite order is coatomic.

### Definitions

**Definition (Bottom and top symbols).** A *bottom symbol* on a type $\alpha$ is a distinguished element of $\alpha$, written $\bot$. A *top symbol* is a distinguished element written $\top$. No axiom relates them to an order.

The symbols are shared by many structures. The least filter, the trivial subgroup and the empty set are all written $\bot$, and the meaning comes from the type. The axioms are added by the next definition.

::: mathlib
`Bot` · `Mathlib.Order.Notation`

The class `Bot α` has the one field `Bot.bot`, with the notation `⊥`. It has no axiom and needs no order on `α`. The dual instance `OrderDual.instTopOfBot` gives `Top αᵒᵈ` from `Bot α`.

<?decl Bot?>
:::

::: mathlib
`Top` · `Mathlib.Order.Notation`

The class `Top α` has the one field `Top.top`, with the notation `⊤`, and no axiom. The module `Mathlib.Order.Notation` also declares the other symbols of the lattice chapters.

<?decl Top?>
:::

**Definition (Order with a bottom element).** Let $\alpha$ be a type with a relation $\le$. An *order with a bottom element* is a bottom symbol $\bot$ with $\bot \le a$ for each $a \in \alpha$. Dually, an *order with a top element* is a top symbol $\top$ with $a \le \top$ for each $a$.

A bounded order of Section 1 is an order with both. The first properties, for a partial order, are proved below: the bottom element is unique, it is the only minimal element, and $a \le \bot$ only for $a = \bot$. An order with a bottom element on $\alpha$ is the same as an order with a top element on the dual order $\alpha^{\mathrm{op}}$.

::: mathlib
`OrderBot` · `Mathlib.Order.BoundedOrder.Basic`

The class `OrderBot α` needs `LE α`, extends `Bot α`, and has the field `OrderBot.bot_le`, which the lemma `bot_le` restates. The instance `OrderDual.instOrderTopOfOrderBot` gives the dual form. The class `BoundedOrder α` extends `OrderTop α` and `OrderBot α`.

<?decl OrderBot?>
:::

::: mathlib
`OrderTop` · `Mathlib.Order.BoundedOrder.Basic`

The class `OrderTop α` extends `Top α` with the field `OrderTop.le_top`, restated by `le_top`. The instance `OrderDual.instOrderBotOfOrderTop` makes `αᵒᵈ` an order with a bottom element.

<?decl OrderTop?>
:::

**Definition (Semilattice operation).** A *semilattice operation* on a set $S$ is a binary operation $\sqcup$ that is commutative, associative and idempotent: for all $a, b, c \in S$,
$$a \sqcup b = b \sqcup a, \qquad (a \sqcup b) \sqcup c = a \sqcup (b \sqcup c), \qquad a \sqcup a = a.$$

The join of a join semilattice of Section 1 is a semilattice operation, by the laws of a lattice proved there for the join alone. The theorem below gives the converse.

**Definition (Complement symbol).** A *complement symbol* on a type $\alpha$ is a function $\alpha \to \alpha$, written $a \mapsto a^c$. No axiom relates it to an order.

The symbol is the complement of a set, the negation of a proposition and the complement in a Boolean algebra of Section 2. The laws $a \sqcap a^c = \bot$ and $a \sqcup a^c = \top$ come only with the class of Boolean algebras. A Heyting algebra uses the same symbol for its pseudo-complement $a \Rightarrow \bot$, and there $a \sqcup a^c = \top$ can fail.

::: mathlib
`Compl` · `Mathlib.Order.Notation`

The class `Compl α` has the one field `Compl.compl`, with the postfix notation `aᶜ`, and no axiom. The instances `Set.instCompl`, `Prop.instCompl` and `Pi.instCompl` give the complement of a set, the negation of a proposition and the pointwise complement of a function.

<?decl Compl?>
:::

**Definition (Atom and coatom).** Let $\alpha$ be a partial order with a bottom element. An *atom* of $\alpha$ is an element $a \ne \bot$ such that each $b < a$ satisfies $b = \bot$. Dually, in a partial order with a top element, a *coatom* is an element $a \ne \top$ such that each $b > a$ satisfies $b = \top$. The order is *atomic* if each $b \ne \bot$ is above an atom, and *coatomic* if each $b \ne \top$ is below a coatom. A bounded order is *simple* if it has at least two elements and each element is $\bot$ or $\top$.

In the subsets of a set, the atoms are the singletons and the coatoms are their complements. In the positive integers ordered by divisibility, the bottom is $1$ and the atoms are the primes.

::: mathlib
`IsAtom` · `Mathlib.Order.Atoms`

The definition `IsAtom a` needs `Preorder α` and `OrderBot α`, and it is the conjunction `a ≠ ⊥ ∧ ∀ b, b < a → b = ⊥`. The classes `IsAtomic`, `IsCoatomic` and `IsSimpleOrder` give the other notions of the definition.

<?decl IsAtom?>
:::

::: mathlib
`IsCoatom` · `Mathlib.Order.Atoms`

The definition `IsCoatom a` needs `OrderTop α`, and the `to_dual` attribute makes it from `IsAtom`.

<?decl IsCoatom?>
:::

### Theorems and proofs

**Proposition (First properties of a bottom element).** Let $\alpha$ be a partial order with a bottom element $\bot$, and let $a \in \alpha$. Then:

1. if an element $b$ satisfies $b \le x$ for each $x \in \alpha$, then $b = \bot$;
2. $a \le \bot$ if and only if $a = \bot$;
3. $a$ is a minimal element of $\alpha$ if and only if $a = \bot$;
4. $\bot < a$ if and only if $a \ne \bot$.

*Proof.* 1. The hypothesis gives $b \le \bot$, and the axiom gives $\bot \le b$. So $b = \bot$ by antisymmetry. 2. If $a \le \bot$, then $a = \bot$ by antisymmetry with $\bot \le a$. The converse is reflexivity. 3. Suppose that $a$ is minimal: each $b \le a$ satisfies $a \le b$. The element $b = \bot$ is below $a$, so $a \le \bot$, and $a = \bot$ by 2. Conversely, let $b \le \bot$. Then $b = \bot$ by 2, so $\bot \le b$, and $\bot$ is minimal. 4. In a partial order, $\bot < a$ means $\bot \le a$ and $a \ne \bot$. The first condition always holds. $\square$

The dual statements hold for a top element, with the maximal elements in place of the minimal elements. Part 1 says that the bottom element is unique. So an order has at most one structure of an order with a bottom element, and the symbol $\bot$ has the same value in each instance.

::: mathlib
`le_bot_iff` · `Mathlib.Order.BoundedOrder.Basic`

Part 2 is `le_bot_iff`, and its one direction `bot_unique` is the usual way to prove $a = \bot$. Part 3 is `isMin_iff_eq_bot` and part 4 is `bot_lt_iff_ne_bot`. The duals are `top_unique` and `isMax_iff_eq_top`. The instance `OrderBot.instSubsingleton` is part 1 for the structures: a partial order has at most one `OrderBot` structure.

<?decl le_bot_iff?>
:::

**Theorem (Semilattices as algebras).** Let $S$ be a set with a semilattice operation $\sqcup$. Define $a \le b$ when $a \sqcup b = b$. Then $\le$ is a partial order on $S$, and $a \sqcup b$ is the least upper bound of $a$ and $b$ for this order. So $S$ is a join semilattice with join $\sqcup$. Conversely, in each join semilattice, $a \le b$ holds if and only if $a \sqcup b = b$.

*Proof.* The relation is reflexive, because $a \sqcup a = a$. It is transitive: if $a \sqcup b = b$ and $b \sqcup c = c$, then
$$a \sqcup c = a \sqcup (b \sqcup c) = (a \sqcup b) \sqcup c = b \sqcup c = c.$$
It is antisymmetric: if $a \sqcup b = b$ and $b \sqcup a = a$, then $a = b \sqcup a = a \sqcup b = b$ by commutativity.

The element $a \sqcup b$ is an upper bound of $a$: by associativity and idempotence, $a \sqcup (a \sqcup b) = (a \sqcup a) \sqcup b = a \sqcup b$. It is an upper bound of $b$: by commutativity, associativity and idempotence, $b \sqcup (a \sqcup b) = (a \sqcup b) \sqcup b = a \sqcup (b \sqcup b) = a \sqcup b$. It is the least upper bound: if $a \le c$ and $b \le c$, then $(a \sqcup b) \sqcup c = a \sqcup (b \sqcup c) = a \sqcup c = c$, so $a \sqcup b \le c$.

For the converse, let $S$ be a join semilattice. If $a \le b$, then $b$ is an upper bound of $a$ and $b$, so $a \sqcup b \le b$. Also $b \le a \sqcup b$, and antisymmetry gives $a \sqcup b = b$. If $a \sqcup b = b$, then $a \le a \sqcup b = b$. $\square$

The two constructions are inverse to each other. The order of a join semilattice is fixed by its join, by the converse part. The join of a partial order is fixed by the order, because a least upper bound is unique. Dually, a commutative, associative and idempotent operation $\sqcap$ gives a meet semilattice, with $a \le b$ when $a \sqcap b = a$.

::: mathlib
`SemilatticeSup.mk'` · `Mathlib.Order.Lattice`

The constructor takes `Max α` and the three laws, and returns `SemilatticeSup α` with the order `a ≤ b ↔ a ⊔ b = b`. The dual `SemilatticeInf.mk'` defines $b \le a$ by $a \sqcap b = b$. The converse part of the theorem is `sup_eq_right`. Use these constructors only for a type with no order yet, as for `Lattice.mk'` in Section 1.

<?decl SemilatticeSup.mk'?>
:::

**Corollary (Bottom elements as neutral elements).** Let $S$ be a join semilattice and let $e \in S$. Then $e \sqcup a = a$ for each $a \in S$ if and only if $e$ is a bottom element of $S$. A top element $\top$ satisfies $a \sqcup \top = \top$ for each $a$.

*Proof.* By the converse part of the theorem, $e \sqcup a = a$ holds if and only if $e \le a$. So the equation holds for each $a$ exactly when $e$ is below each element. For the top, $a \le \top$ gives $a \sqcup \top = \top$ by the same part. $\square$

So a join semilattice with a bottom element is the same thing as a commutative monoid in which each element is idempotent: the operation is $\sqcup$ and the neutral element is $\bot$. The top element, when it exists, is an absorbing element. In Mathlib these equations are `bot_sup_eq`, `sup_bot_eq` and `sup_top_eq`, and the dual equations for a meet semilattice are `top_inf_eq`, `inf_top_eq` and `bot_inf_eq`.

**Proposition (Atoms and the dual order).** Let $\alpha$ be a partial order with a top element, and let $a \in \alpha$. Then $a$ is a coatom of $\alpha$ if and only if $a$ is an atom of the dual order $\alpha^{\mathrm{op}}$. Dually, if $\alpha$ has a bottom element, then $a$ is an atom of $\alpha$ if and only if $a$ is a coatom of $\alpha^{\mathrm{op}}$.

*Proof.* The top of $\alpha$ is the bottom of $\alpha^{\mathrm{op}}$, and $b > a$ in $\alpha$ means $b < a$ in $\alpha^{\mathrm{op}}$. So the two conditions for a coatom of $\alpha$ are the two conditions for an atom of $\alpha^{\mathrm{op}}$. The second statement is the first one for $\alpha^{\mathrm{op}}$, because the dual of $\alpha^{\mathrm{op}}$ is $\alpha$. $\square$

So each result on atoms gives a result on coatoms.

**Proposition (Simple orders).** A bounded partial order $\alpha$ is simple if and only if $\bot$ is a coatom.

*Proof.* Let $\alpha$ be simple. Then $\bot \ne \top$, because $\alpha$ has two distinct elements and each one is $\bot$ or $\top$. Each $b > \bot$ is not $\bot$, so it is $\top$. So $\bot$ is a coatom. Conversely, let $\bot$ be a coatom. Then $\bot \ne \top$, so $\alpha$ has at least two elements. Each $b$ satisfies $b = \bot$ or $\bot < b$, and in the second case $b = \top$. $\square$

Section 5 gives the dual form: $\alpha$ is simple if and only if $\top$ is an atom.

**Proposition (Finite orders are coatomic).** A finite partial order with a top element is coatomic.

*Proof.* Let $b \ne \top$. The set $\{x \mid b \le x < \top\}$ is finite and contains $b$, so it has a maximal element $a$. Then $b \le a$ and $a \ne \top$. If $a < c$ and $c \ne \top$, then $c$ is in the set and above $a$, which is not possible. So $a$ is a coatom. $\square$

### Examples

**Example (The natural numbers).** The order $\le$ on $\mathbb{N}$ has the bottom element $0$ and no top element: for each $n$, the element $n + 1$ is above $n$. So $\mathbb{N}$ is an order with a bottom element but not a bounded order. In Mathlib the instance is `Nat.instOrderBot`, and `Nat.bot_eq_zero` says $\bot = 0$. The join is $\max$, and the corollary gives $\max(0, n) = n$.

**Example (The least common multiple).** On the positive integers, the operation $a \sqcup b = \operatorname{lcm}(a, b)$ is commutative, associative and idempotent. By the theorem it defines a partial order: $a \le b$ when $\operatorname{lcm}(a, b) = b$, that is, when $a$ divides $b$. So the divisibility order comes from the operation alone. The element $1$ satisfies $\operatorname{lcm}(1, a) = a$, so it is the bottom element, by the corollary. There is no top element, because $\operatorname{lcm}(a, 2a) = 2a \ne a$ for each $a$.

**Example (Finite sets).** The finite subsets of $\mathbb{N}$, with union as the operation, form a join semilattice. The order of the theorem is inclusion, since $s \cup t = t$ holds exactly when $s \subseteq t$. The empty set is the bottom element: `Finset.instOrderBot` gives the instance, and `Finset.bot_eq_empty` says $\bot = \emptyset$. A top element would contain each finite set, so it would contain $\mathbb{N}$, and it would not be finite. So there is no top element.

**Counterexample (A minimal element that is not a bottom).** Let $\alpha = \{a, b\}$ with $a$ and $b$ incomparable. Then $a$ and $b$ are both minimal, and neither is a bottom element. So part 3 of the proposition needs the hypothesis that a bottom element exists. With a bottom element, the proposition shows that there is exactly one minimal element.

**Counterexample (An operation that is not idempotent).** The addition on $\mathbb{N}$ is commutative and associative, with the neutral element $0$. It is not idempotent, since $1 + 1 \ne 1$. The relation $a + b = b$ holds only for $a = 0$, so it is not reflexive, and the theorem does not apply. Idempotence is the law that makes the relation reflexive.

**Counterexample (A bounded order with no coatom).** In the interval $[0, 1]$ of $\mathbb{R}$, each $b < 1$ is below $(b + 1)/2 < 1$. So no element is a coatom, and the proposition on finite orders needs finiteness.

### The library around it

The module `Mathlib.Order.Notation` holds only symbols: `Bot`, `Top` and `Compl` of this section, and `HImp` and `HNot` for the Heyting implication and the co-Heyting negation of Section 7. The module `Mathlib.Order.BoundedOrder.Basic` adds the axioms and the first lemmas. The predicates `IsBot` and `IsMin` of `Mathlib.Order.Max` say that an element is a least element or a minimal element without a class, and `isBot_bot` and `isTop_top` connect them with the classes. The lemma `ne_bot_of_gt` says that an element above another element is not $\bot$, and `bot_ne_top` says that $\bot \ne \top$ in a bounded order with at least two elements.

The bottom element passes to new orders. The instances `Pi.instOrderBot` and `Prod.instOrderBot` give the bottom of a product, with $\bot$ in each coordinate. The constructor `OrderBot.lift` pulls a bottom element back along a map $f$ that reflects the order and sends $\bot$ to $\bot$, and `OrderTop.lift` is its dual. The type `WithBot α` adds a new bottom element to each order, and `WithTop α` adds a new top element.

For the algebraic view, `le_iff_exists_sup` says that $a \le b$ if and only if $b = a \sqcup c$ for some $c$. This is the form of the order that the theory of ordered monoids uses, with $\sqcup$ in place of $+$.

- `isAtom_dual_iff_isCoatom`: the first statement of the proposition on the dual order.
- `isCoatom_dual_iff_isAtom`: the second statement of that proposition.
- `isSimpleOrder_iff_isCoatom_bot`: the proposition on simple orders.
- `Finite.to_isCoatomic`: the proposition on finite orders, as an instance.

### Exercises

1. (A) Let $\alpha$ be a partial order with a bottom element. Prove that $\bot$ is the least upper bound of the empty set.
2. (A) Prove that the product of two orders with a bottom element has the bottom element $(\bot, \bot)$, and that a pair $(a, b)$ is minimal in the product if and only if $a = \bot$ and $b = \bot$.
3. (A) Show that the operation $\gcd$ on the positive integers is a semilattice operation, and describe the meet semilattice that the dual of the theorem gives. Does it have a bottom element? Does it have a top element?
4. (B) Let $S$ be a set with a semilattice operation $\sqcup$ and let $\le$ be the order of the theorem. Prove that $a \le b$ holds if and only if $b = a \sqcup c$ for some $c \in S$.
5. (B) Let $f : \alpha \to \beta$ be an injective map, and let $\beta$ be a partial order with a bottom element. Suppose that $\bot$ is in the range of $f$. Define $a \le a'$ on $\alpha$ by $f(a) \le f(a')$. Show that $\alpha$ has a bottom element, and compare with `OrderBot.lift`.
6. (B) Let $M$ be a commutative monoid in which each element is idempotent. Prove that the neutral element is the bottom element of the order of the theorem, and that an absorbing element, if it exists, is the top element.
7. (B) Let $S$ be a finite join semilattice that is not empty. Prove that $S$ has a top element. Give an example of a finite join semilattice with no bottom element.
8. (A) Find the atoms and the coatoms of the divisors of $12$ ordered by divisibility.

### Notes and history

The textbooks call the bottom and the top elements the zero and the unit of the order, and write $0$ and $1$ for them. The algebraic description of a semilattice as a commutative idempotent semigroup is standard, and a semilattice with a neutral element is also called a bounded semilattice. The references are Davey and Priestley, *Introduction to Lattices and Order*, and Birkhoff, *Lattice Theory*. The split of a symbol class from an axiom class is a choice of Mathlib: it lets one symbol $\bot$ serve for filters, subgroups and sets, with the axioms given where the order exists.

### Reference

<?reference?>
