---
title: Minimal axioms, the argument of Eckmann and Hilton and the Klein four group
kind: theory
modules:
  - Mathlib.Algebra.Group.Monoid
  - Mathlib.Algebra.Group.Defs
  - Mathlib.Algebra.Group.DivInvMonoid
  - Mathlib.Algebra.Group.MinimalAxioms
  - Mathlib.GroupTheory.EckmannHilton
  - Mathlib.GroupTheory.SpecificGroups.KleinFour
explains:
  E3: [EckmannHilton.commMonoid, IsKleinFour]
  E2: [MulOneClass, sq, AddMonoid, AddCommMonoid, AddGroup, AddCommGroup, DivInvOneMonoid, Group.ofLeftAxioms, Group.ofRightAxioms, EckmannHilton.commGroup, IsKleinFour.mulEquiv', IsKleinFour.mulEquiv]
  E1: auto
lower:
  MulOneClass: "the parent class of Monoid without associativity, a product with a two-sided unit as in the definition of Monoid"
  sq: "the case n = 2 of the recursion for powers in Monoid, the same statement as pow_two"
  AddMonoid: "the additive copy of Monoid, made by to_additive"
  AddCommMonoid: "the additive copy of CommMonoid, made by to_additive"
  AddGroup: "the additive copy of Group, made by to_additive"
  AddCommGroup: "the additive copy of CommGroup, made by to_additive"
  DivInvOneMonoid: "a class between DivInvMonoid and DivisionMonoid that adds only the axiom inv_one"
  Group.ofLeftAxioms: "a constructor of Group that packages the proof of mul_inv_cancel from the left axioms"
  Group.ofRightAxioms: "the mirror form of Group.ofLeftAxioms with the axioms on the right"
  EckmannHilton.commGroup: "the form of EckmannHilton.commMonoid for a type that is already a group"
  IsKleinFour.mulEquiv': "a step toward IsKleinFour.mulEquiv: the target needs only exponent 2"
  IsKleinFour.mulEquiv: "the uniqueness statement of the definition IsKleinFour, the case of IsKleinFour.mulEquiv' with a Klein four group as target"
families: []
requires: [V01.C04, V01.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Minimal axioms, the argument of Eckmann and Hilton and the Klein four group

### Overview

Section 1 builds a group from a chain of classes. This section looks at the chain from three other sides. The first side is the set of axioms. A group needs fewer axioms than a textbook lists: a left unit and left inverses are enough. Mathlib has two constructors for this, and the section proves that they are correct.

The second side is the interplay of two operations on one set. Suppose that a set has two products with units, and that each product is a homomorphism for the other one. Then the two products are equal, and the product is commutative and associative. This is the argument of Eckmann and Hilton. It is the main theorem of the section. It explains why a monoid whose product is a homomorphism must be commutative, and in topology it shows that the higher homotopy groups are commutative.

The third side is a concrete group. The Klein four group is the smallest group that is not cyclic. Mathlib describes it by a property, not by a table: a group with $4$ elements in which each square is $1$. The section proves that all such groups are isomorphic, and that each bijection that keeps the unit is already an isomorphism.

The section also states the additive copies of the classes of Section 1, the class of a product with a unit and no associativity, and the class of a monoid with an inverse that keeps the unit. These classes are small, but each lemma of the volume names one of them in its hypotheses.

### Definitions

**Definition (Unital magma).** A unital magma is a set $M$ with a product and an element $1$ such that $1 \cdot a = a$ and $a \cdot 1 = a$ for each $a \in M$. The product need not be associative.

A monoid is a unital magma with an associative product. The class is useful for the argument of Eckmann and Hilton below: that argument starts from two unital magmas and proves associativity.

**Definition (Additive monoid, additive group).** An additive monoid is a monoid with the product written $a + b$ and the unit written $0$. The power $a^n$ becomes the multiple $n \cdot a$, with $0 \cdot a = 0$ and $(n + 1) \cdot a = n \cdot a + a$. An additive group is a group with the same notation, and the inverse written $-a$. An additive commutative monoid and an additive commutative group add the axiom $a + b = b + a$.

These four classes carry no new mathematics. They exist because the notation is part of a class in Lean. The integers are a ring, so they carry both a product and a sum. The type `ℤ` needs one class for the sum and one for the product, and the two classes must have different names. The attribute `to_additive` makes each additive lemma from the multiplicative one. Each finite sum $\sum_{i \in I} a_i$ of Mathlib asks for an additive commutative monoid.

**Definition (Monoid with an inverse that keeps the unit).** Let $M$ be a monoid with an inverse $a \mapsto a^{-1}$ and a division $a / b = a b^{-1}$. It is a *division-inverse monoid with one* if $1^{-1} = 1$.

In a group, $1^{-1} = 1$ follows from the axioms. In a monoid with an arbitrary map $a \mapsto a^{-1}$ it does not. The class adds this one axiom. It is the first step from a monoid with an inverse toward a group with zero, where $0^{-1} = 0$ by convention and $1^{-1} = 1$ still holds.

**Definition (Klein four group).** A group $V$ is a *Klein four group* if it has exactly $4$ elements and exponent $2$: $a^2 = 1$ for each $a \in V$, and $V$ is not trivial.

The definition does not give a table. It gives two numbers. Two first properties follow at once. Each element is its own inverse, since $a a = 1$. The group is commutative, by the theorem on exponent two of Section 1. A third property needs a short count. Let $a$ and $b$ be two distinct elements of $V$, both different from $1$. Then $a b$ is not $1$, since $a b = 1$ gives $b = a^{-1} = a$. It is not $a$, since $a b = a$ gives $b = 1$. It is not $b$ for the same reason. So $a b$ is the third element $c$ different from $1$. The product of two of the three elements different from $1$ is the remaining one. This fixes the full table: it is the table of the example in Section 1. A Klein four group is not cyclic, since a generator would have order $4$, and each element has order $1$ or $2$.

::: mathlib
`IsKleinFour` · `Mathlib.GroupTheory.SpecificGroups.KleinFour`

A mixin class on a type with `[Group G]`. Its two fields are `IsKleinFour.card_four`, which states `Nat.card G = 4`, and `IsKleinFour.exponent_two`, which states `Monoid.exponent G = 2`. The additive form is `IsAddKleinFour`, and Mathlib gives the instance for `ZMod 2 × ZMod 2`. The lemmas `IsKleinFour.inv_eq_self`, `IsKleinFour.mul_self`, `IsKleinFour.not_isCyclic` and `IsKleinFour.isMulCommutative` give the first properties above.

<?decl IsKleinFour?>
:::

### Theorems and proofs

**Lemma (The square).** In a monoid, $a^2 = a \cdot a$.

*Proof.* By the recursion of the powers, $a^2 = a^1 \cdot a = (a^0 \cdot a) \cdot a = (1 \cdot a) \cdot a = a \cdot a$. $\square$

The lemma is the bridge between the notation $a^2$ and a product. A computation with squares often starts with it.

**Proposition (Left axioms).** Let $G$ be a set with an associative product, an element $1$ and a map $a \mapsto a^{-1}$, such that $1 \cdot a = a$ and $a^{-1} \cdot a = 1$ for each $a$. Then $G$ is a group: $a \cdot 1 = a$ and $a \cdot a^{-1} = 1$ hold too.

*Proof.* The proof of the theorem on the right inverse in Section 1 uses only the left unit, the left inverse and associativity. So it gives $a a^{-1} = 1$ here. Then $a \cdot 1 = a (a^{-1} a) = (a a^{-1}) a = 1 \cdot a = a$. $\square$

**Proposition (Right axioms).** Let $G$ be a set with an associative product, an element $1$ and a map $a \mapsto a^{-1}$, such that $a \cdot 1 = a$ and $a \cdot a^{-1} = 1$ for each $a$. Then $G$ is a group.

*Proof.* Define the reversed product $a \circ b = b \cdot a$ on $G$. It is associative, $1 \circ a = a$ and $a^{-1} \circ a = 1$. By the proposition on left axioms, $(G, \circ)$ is a group. So $a \circ 1 = a$ and $a \circ a^{-1} = 1$, that is, $1 \cdot a = a$ and $a^{-1} \cdot a = 1$. $\square$

The two propositions do not mix sides. A left unit with right inverses does not give a group, by the counterexample on axioms on mixed sides in Section 1.

**Theorem (Eckmann and Hilton).** Let $X$ be a set with two binary operations $\circ$ and $\cdot$. Let $e$ be a two-sided unit for $\circ$, and let $1$ be a two-sided unit for $\cdot$. Assume the interchange law
$$(a \cdot b) \circ (c \cdot d) = (a \circ c) \cdot (b \circ d) \quad \text{for all } a, b, c, d \in X.$$
Then $e = 1$, the two operations are equal, and the operation $\cdot$ is commutative and associative. So $(X, \cdot)$ is a commutative monoid.

The idea is to put units into the interchange law in four ways. Each choice of units turns the law into one of the claims.

*Proof.* Step 1: the units agree. Put $a = d = 1$ and $b = c = e$ in the interchange law. The left side is $(1 \cdot e) \circ (e \cdot 1) = e \circ e = e$. The right side is $(1 \circ e) \cdot (e \circ 1) = 1 \cdot 1 = 1$. So $e = 1$. Below, $1$ is the unit of both operations.

Step 2: the operations agree. Let $a, d \in X$. Put $b = c = 1$. The left side is $(a \cdot 1) \circ (1 \cdot d) = a \circ d$. The right side is $(a \circ 1) \cdot (1 \circ d) = a \cdot d$. So $a \circ d = a \cdot d$.

Step 3: commutativity. Let $b, c \in X$. Put $a = d = 1$. The left side is $(1 \cdot b) \circ (c \cdot 1) = b \circ c$. The right side is $(1 \circ c) \cdot (b \circ 1) = c \cdot b$. By Step 2, $b \circ c = b \cdot c$. So $b \cdot c = c \cdot b$.

Step 4: associativity. Let $a, b, d \in X$. Put $c = 1$. The left side is $(a \cdot b) \circ (1 \cdot d) = (a \cdot b) \circ d$. The right side is $(a \circ 1) \cdot (b \circ d) = a \cdot (b \circ d)$. Replace $\circ$ by $\cdot$ with Step 2. Then $(a \cdot b) \cdot d = a \cdot (b \cdot d)$.

Steps 3 and 4, with the unit $1$, say that $(X, \cdot)$ is a commutative monoid. $\square$

Each hypothesis is needed. The units are used in each step. Without them the law can hold for a product that is not commutative, as a counterexample below shows. The theorem asks for no associativity at all: it proves associativity.

::: mathlib
`EckmannHilton.commMonoid` · `Mathlib.GroupTheory.EckmannHilton`

The input is an operation `m₁` with a unit `e₁`, as the predicate `EckmannHilton.IsUnital`, a `MulOneClass` structure on the same type, and the interchange law `m₁ (a * b) (c * d) = m₁ a c * m₁ b d`. The output is a `CommMonoid` with the product `*`. The four steps of the proof are the separate lemmas `EckmannHilton.one`, `EckmannHilton.mul`, `EckmannHilton.mul_comm` and `EckmannHilton.mul_assoc`.

<?decl EckmannHilton.commMonoid?>
:::

**Corollary (Eckmann and Hilton for groups).** Let $G$ be a group, and let $\circ$ be a binary operation on $G$ with a two-sided unit that satisfies the interchange law with the product of $G$. Then $G$ is commutative.

*Proof.* The group $G$ is a unital magma, so the theorem applies, and its product is commutative. $\square$

**Proposition (Bijections of Klein four groups).** Let $V$ be a Klein four group and let $W$ be a group of exponent $2$. Let $f : V \to W$ be a bijection with $f(1) = 1$. Then $f$ is an isomorphism of groups.

*Proof.* It is enough to show $f(x y) = f(x) f(y)$ for all $x, y \in V$. If $x = 1$ or $y = 1$, this follows from $f(1) = 1$. If $x = y$, then $x y = x^2 = 1$, and $f(x)^2 = 1$ because $W$ has exponent $2$. So both sides are $1$. In the last case $x$ and $y$ are distinct and both differ from $1$. By the count after the definition, $x y = z$ is the third element of $V$ different from $1$. The group $W$ has $4$ elements, since $f$ is a bijection, so $f(x)$, $f(y)$ and $f(z)$ are the three elements of $W$ different from $1$. The same count in $W$ uses only $w^2 = 1$ for each $w$. So $f(x) f(y)$ is the element of $W$ different from $1$, $f(x)$ and $f(y)$. That element is $f(z) = f(x y)$. $\square$

**Corollary (Uniqueness of the Klein four group).** Any two Klein four groups $V$ and $W$ are isomorphic. Each bijection $V \to W$ that maps $1$ to $1$ is an isomorphism.

*Proof.* A Klein four group has exponent $2$, so the proposition gives the second claim. A bijection with $f(1) = 1$ exists: both sets have $4$ elements, so map $1$ to $1$ and the three other elements of $V$ to the three other elements of $W$ in any order. $\square$

The corollary justifies the article in "the Klein four group". It also counts the automorphisms. A bijection $V \to V$ with $f(1) = 1$ is a permutation of the three elements different from $1$. So $V$ has exactly $6$ automorphisms.

### Examples

**Example (A product that is a homomorphism).** Let $M$ be a monoid. Give $M \times M$ the product $(a, b)(c, d) = (a c, b d)$. Suppose that the map $\mu : M \times M \to M$, $\mu(a, b) = a b$, is a homomorphism of monoids. Then $\mu\big((a, b)(c, d)\big) = \mu(a, b)\, \mu(c, d)$, that is, $(a c)(b d) = (a b)(c d)$. This is the interchange law for $\circ = \cdot$, with the letters $b$ and $c$ of the theorem exchanged. So the theorem of Eckmann and Hilton applies, and $M$ is commutative. Conversely, in a commutative monoid $(a c)(b d) = (a b)(c d)$ holds. So the product of a monoid is a homomorphism exactly when the monoid is commutative.

**Example (Pointwise operations).** Let $X = \mathbb{Z}^2$ with $\cdot$ the sum of pairs and $\circ$ also the sum of pairs. The interchange law is $(a + b) + (c + d) = (a + c) + (b + d)$, and it holds because the sum is commutative and associative. The theorem gives nothing new here. Its content is the converse direction: the law forces these properties.

**Counterexample (No units).** Let $X$ be a set with at least two elements, and let both operations be $a \cdot b = a \circ b = a$. Then $(a \cdot b) \circ (c \cdot d) = a$ and $(a \circ c) \cdot (b \circ d) = a$, so the interchange law holds. But $a \cdot b = a \neq b = b \cdot a$ for $a \neq b$. The product is not commutative. The theorem fails because there is no unit: $e \cdot b = e$ for each $e$, so no $e$ satisfies $e \cdot b = b$ for all $b$.

**Example (Units modulo 8).** The units of $\mathbb{Z}/8$ are $1, 3, 5, 7$. The squares are $9 = 1$, $25 = 1$ and $49 = 1$ modulo $8$. So $(\mathbb{Z}/8)^\times$ has $4$ elements and exponent $2$, and it is a Klein four group. The products are $3 \cdot 5 = 15 = 7$, $3 \cdot 7 = 21 = 5$ and $5 \cdot 7 = 35 = 3$, as the count after the definition predicts.

**Example (Symmetries of a rectangle).** Let $R$ be a rectangle that is not a square, with center at the origin. Its symmetries are the identity, the rotation $r$ by the angle $\pi$, the reflection $s$ in the horizontal axis and the reflection $t$ in the vertical axis. Each of $r$, $s$, $t$ applied twice gives the identity. So the group $D$ of these symmetries has $4$ elements and exponent $2$, and it is a Klein four group. The map $\mathbb{Z}/2 \times \mathbb{Z}/2 \to D$ with $(1, 0) \mapsto s$, $(0, 1) \mapsto t$, $(1, 1) \mapsto r$ and $(0, 0) \mapsto \mathrm{id}$ is a bijection that keeps the unit. By the corollary it is an isomorphism, with no table to check.

**Counterexample (Four elements are not enough).** The group $\mathbb{Z}/4$ has $4$ elements, but $1 + 1 = 2 \neq 0$. So its exponent is $4$, and it is not a Klein four group. The bijection $\mathbb{Z}/2 \times \mathbb{Z}/2 \to \mathbb{Z}/4$ with $(0, 0) \mapsto 0$, $(1, 0) \mapsto 1$, $(0, 1) \mapsto 2$, $(1, 1) \mapsto 3$ keeps the unit but is not a homomorphism: $(1, 0) + (1, 0) = (0, 0)$, while $1 + 1 = 2$. The proposition needs exponent $2$ in the target.

**Example (The left axioms on a small set).** Let $G = \{1, g\}$ with $g g = 1$ and $g^{-1} = g$. The left axioms hold: $1 \cdot a = a$ and $a^{-1} a = 1$ for both elements. Associativity holds because the product is the sum of $\mathbb{Z}/2$ in disguise. The proposition on left axioms then gives the right axioms with no further check.

### The library around it

- `MulOneClass`: a type with `*` and `1` and the fields `one_mul` and `mul_one`, with no associativity.
- `sq`: the lemma $a^2 = a \cdot a$ in a monoid, with the same statement as `pow_two`.
- `AddMonoid`: the additive copy of `Monoid`, with `+`, `0` and the multiple `n • a`.
- `AddCommMonoid`: the additive copy of `CommMonoid`, the class that each finite sum asks for.
- `AddGroup`: the additive copy of `Group`, with the axiom `neg_add_cancel`.
- `AddCommGroup`: the additive copy of `CommGroup`, the class of the abelian groups in additive notation.
- `DivInvOneMonoid`: a `DivInvMonoid` with the field `DivInvOneMonoid.inv_one`, which states $1^{-1} = 1$.
- `Group.ofLeftAxioms`: builds a `Group` from associativity, `1 * a = a` and `a⁻¹ * a = 1`.
- `Group.ofRightAxioms`: builds a `Group` from associativity, `a * 1 = a` and `a * a⁻¹ = 1`.
- `EckmannHilton.commGroup`: a `Group` with a unital operation that satisfies the interchange law is a `CommGroup`.
- `IsKleinFour.mulEquiv'`: a bijection `e` from a Klein four group to a group of exponent $2$ with `e 1 = 1` gives a `MulEquiv`.
- `IsKleinFour.mulEquiv`: the same for two Klein four groups. The lemma `IsKleinFour.nonempty_mulEquiv` states that an isomorphism exists.

### Exercises

1. (A) Show that $1^{-1} = 1$ in a group. Then give a monoid with an inverse map in which $1^{-1} \neq 1$. Hint: on $(\mathbb{N}, \cdot)$, put $a^{-1} = 0$ for each $a$.
2. (A) Show that $\{1, 3, 5, 7\}$ under the product modulo $8$ and $\{1, 5, 7, 11\}$ under the product modulo $12$ are isomorphic.
3. (B) Let $V$ be a Klein four group. Show that each automorphism of $V$ permutes the three elements different from $1$, and that this gives a bijection from the automorphisms of $V$ to the permutations of a set of $3$ elements.
4. (B) Prove the corollary of Eckmann and Hilton for groups directly: from $(a b) \circ (c d) = (a \circ c)(b \circ d)$, deduce $a b = b a$ in four lines.
5. (B) Let $G$ be a group with $4$ elements that is not cyclic. Show that $G$ is a Klein four group. Hint: by the theorem of Lagrange in Chapter 4, each element has order $1$, $2$ or $4$.
6. (B) Show that the operation $a \circ b = a + b - a b$ on $\mathbb{Z}$ has the unit $0$. Does it satisfy the interchange law with the usual product? Use the theorem of Eckmann and Hilton to answer without a long computation.
7. (C) Let $G$ be a set with an associative product, an element $1$ with $1 \cdot a = a$, and for each $a$ an element $b$ with $a b = 1$. Show by an example that $G$ need not be a group.

### Notes and history

The argument carries the names of Beno Eckmann and Peter Hilton. Its first use was the proof that the higher homotopy groups $\pi_n$ for $n \ge 2$ are commutative. The Klein four group carries the name of Felix Klein, who called it the Vierergruppe.

### Reference

<?reference?>
