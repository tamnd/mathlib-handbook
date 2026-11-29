---
title: Boolean algebras, weaker ring axioms and subsemirings
kind: theory
modules:
  - Mathlib.Algebra.Ring.Defs
  - Mathlib.Algebra.Ring.BooleanRing
  - Mathlib.Algebra.Ring.Associator
  - Mathlib.Algebra.Ring.MinimalAxioms
  - Mathlib.Algebra.Ring.Subring.Basic
  - Mathlib.Algebra.Ring.Subsemiring.Basic
explains:
  E3: [BooleanRing.toBooleanAlgebra]
  E2: [BooleanAlgebra.toBooleanRing, AsBoolAlg, AsBoolRing, Distrib, HasDistribNeg, NonUnitalNonAssocRing, associator, CommRing.ofMinimalAxioms, Subring.gi, RingHom.rangeS, Subsemiring.center]
  E1: auto
lower:
  BooleanAlgebra.toBooleanRing: "the inverse construction of BooleanRing.toBooleanAlgebra, with the symmetric difference symmDiff as the addition"
  AsBoolAlg: "a type synonym that carries the Boolean algebra of BooleanRing.toBooleanAlgebra, with the maps toBoolAlg and ofBoolAlg"
  AsBoolRing: "a type synonym that carries the Boolean ring of BooleanAlgebra.toBooleanRing, with the maps toBoolRing and ofBoolRing"
  Distrib: "the class of the two distributive laws alone; NonUnitalNonAssocSemiring and all the ring classes extend it"
  HasDistribNeg: "the class of the rule of signs neg_mul and mul_neg without an addition, used for the units of a ring and for sets"
  NonUnitalNonAssocRing: "the weakest class of rings with negation in the chain that leads to Ring; NonUnitalRing adds associativity"
  associator: "the trilinear map that measures the failure of associativity; associator_eq_zero_iff_associative is its main property"
  CommRing.ofMinimalAxioms: "the commutative form of the constructor Ring.ofMinimalAxioms, which drops the laws that follow from commutativity"
  Subring.gi: "the Galois insertion of Subring.closure and the coercion to sets, built from Subring.closure_le and Subring.closure_eq"
  RingHom.rangeS: "the form of RingHom.range for semirings, as a Subsemiring; RingHom.mem_rangeS gives its elements"
  Subsemiring.center: "the form of Subring.center for semirings; Subsemiring.mem_center_iff gives its elements"
families: []
requires: [V04, V05.C01, V05.C02, V05.C03]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Boolean algebras, weaker ring axioms and subsemirings

### Overview

Sections 1 to 3 of this chapter define rings, ring homomorphisms and subrings. This section looks at the same axioms from three other sides.

First, a Boolean ring and a Boolean algebra are the same structure, seen in two ways. The main theorem of this section turns each Boolean ring into a Boolean algebra, with $a \sqcap b = a b$ and $a \sqcup b = a + b + a b$. The symmetric difference turns each Boolean algebra back into a Boolean ring, and the two constructions are inverse to each other.

Second, Mathlib splits the ring axioms into small classes. The class of the two distributive laws, the class of the rule of signs, and the class of the rings without a unit and without associativity are the first steps of the chain that leads to `Ring`. The associator measures how far a multiplication is from associative. In the other direction, a constructor builds a commutative ring from seven laws, since the other laws follow from them.

Third, the subrings of Section 3 have a form for semirings. The range of a homomorphism of semirings and the center of a semiring are subsemirings, with the same proofs as for rings, and the generated subring is the left half of a Galois insertion.

### Definitions

**Definition (Boolean algebra of a Boolean ring).** Let $R$ be a Boolean ring: a ring with $a^2 = a$ for each $a$. Define, for $a, b \in R$,

$$a \sqcap b = a b, \qquad a \sqcup b = a + b + a b, \qquad \bot = 0, \qquad \top = 1, \qquad a^c = 1 + a,$$

and $a \le b$ if and only if $a b = a$.

::: mathlib
`BooleanRing.toBooleanAlgebra` · `Mathlib.Algebra.Ring.BooleanRing`

A definition, not an instance: it gives `BooleanAlgebra α` for `[BooleanRing α]`. The formulas are `BooleanRing.inf_def` and `BooleanRing.sup_def`. It is an instance only in the scope BooleanAlgebraOfBooleanRing, because a type that is a ring and a lattice at once can have two different orders. The safe way is the type synonym `AsBoolAlg`.

<?decl BooleanRing.toBooleanAlgebra?>
:::

The motivation is the power set. In the ring $\mathcal{P}(X)$ of the subsets of a set $X$, with the symmetric difference as the sum and the intersection as the product, the formulas give the union, the intersection, the complement and the inclusion. The theorem below shows that the formulas always give a Boolean algebra. The first properties come from Section 1: a Boolean ring is commutative and $a + a = 0$ (`BooleanRing.toCommRing`, `BooleanRing.add_self`). So $a^c = 1 + a = 1 - a$, and the complement is the familiar $1 - a$ of an idempotent.

**Definition (Boolean ring of a Boolean algebra).** Let $B$ be a Boolean algebra. Define $a + b = a \mathbin{\Delta} b = (a \sqcap b^c) \sqcup (a^c \sqcap b)$, $a b = a \sqcap b$, $-a = a$, $0 = \bot$ and $1 = \top$.

::: mathlib
`BooleanAlgebra.toBooleanRing` · `Mathlib.Algebra.Ring.BooleanRing`

A definition that gives `BooleanRing α` for `[BooleanAlgebra α]`, with `symmDiff` as the addition and the meet as the multiplication. It is an instance only in the scope BooleanRingOfBooleanAlgebra. The type synonym `AsBoolRing` carries it as a true instance.

<?decl BooleanAlgebra.toBooleanRing?>
:::

**Definition (The type synonyms).** For a type $\alpha$, the types `AsBoolAlg α` and `AsBoolRing α` are copies of $\alpha$. If $\alpha$ is a Boolean ring, the copy `AsBoolAlg α` carries the Boolean algebra of the first definition. If $\alpha$ is a Boolean algebra, the copy `AsBoolRing α` carries the Boolean ring of the second definition.

::: mathlib
`AsBoolAlg` · `Mathlib.Algebra.Ring.BooleanRing`

The equivalences `toBoolAlg : α ≃ AsBoolAlg α` and `ofBoolAlg` move an element between the two copies. The lemmas `toBoolAlg_mul` and `toBoolAlg_add` say that the product becomes the infimum and the sum becomes the symmetric difference. For `AsBoolRing` the maps are `toBoolRing` and `ofBoolRing`, with `ofBoolRing_add`.

<?decl AsBoolAlg?>
:::

**Definition (Distributive multiplication).** A set with an addition and a multiplication has a distributive multiplication if $a (b + c) = a b + a c$ and $(a + b) c = a c + b c$ for all $a, b, c$.

::: mathlib
`Distrib` · `Mathlib.Algebra.Ring.Defs`

The class `Distrib R` extends `Mul R` and `Add R` with the two laws as fields. The lemmas for users are `left_distrib` and `right_distrib`. The class `NonUnitalNonAssocSemiring` extends it, so every semiring and ring has it.

<?decl Distrib?>
:::

**Definition (Distributive negation).** A set with a multiplication and a negation has a distributive negation if $-(-a) = a$, $(-a) b = -(a b)$ and $a (-b) = -(a b)$ for all $a, b$.

::: mathlib
`HasDistribNeg` · `Mathlib.Algebra.Ring.Defs`

The class `HasDistribNeg α` extends `InvolutiveNeg α` with the fields `neg_mul` and `mul_neg`. It needs no addition. So it applies to the group of units of a ring (`Units.instHasDistribNeg`) and to the sets in a ring (`Set.hasDistribNeg`), where the rule of signs holds but there is no ring.

<?decl HasDistribNeg?>
:::

**Definition (Non-unital non-associative ring).** A non-unital non-associative ring is an abelian group $(R, +, 0)$ with a distributive multiplication. The multiplication need not be associative and need not have a unit.

::: mathlib
`NonUnitalNonAssocRing` · `Mathlib.Algebra.Ring.Defs`

The class extends `AddCommGroup` and `NonUnitalNonAssocSemiring`. The class `NonUnitalRing` adds associativity, and `NonAssocRing` adds a unit. The Lie rings of Volume 29 and the Jordan rings of Chapter 8 are non-associative rings.

<?decl NonUnitalNonAssocRing?>
:::

**Definition (Associator).** In a non-unital non-associative ring, the associator of $x, y, z$ is $[x, y, z] = (x y) z - x (y z)$.

::: mathlib
`associator` · `Mathlib.Algebra.Ring.Associator`

The function `associator x y z`, with the formula `associator_apply`. The bundled form `AddMonoidHom.associator` is the associator as a map that is additive in each of the three arguments. Chapter 1, Section 4 states the identity `associator_cocycle`.

<?decl associator?>
:::

**Definition (Range as a subsemiring).** Let $f : R \to S$ be a homomorphism of semirings. Its range is $f(R) = \{f(x) : x \in R\}$.

::: mathlib
`RingHom.rangeS` · `Mathlib.Algebra.Ring.Subsemiring.Basic`

The range as a `Subsemiring S`, with `RingHom.mem_rangeS` for its elements. The letter S is for semiring. For rings the range is the subring `RingHom.range` of Section 3. The restriction to the range is `RingHom.rangeSRestrict`.

<?decl RingHom.rangeS?>
:::

**Definition (Center of a semiring).** The center of a semiring $R$ is $Z(R) = \{z \in R : z a = a z \text{ for all } a \in R\}$.

::: mathlib
`Subsemiring.center` · `Mathlib.Algebra.Ring.Subsemiring.Basic`

The center as a `Subsemiring R`, defined from the set `Set.center`. The rule `Subsemiring.mem_center_iff` gives its elements in a semiring. The instance `Subsemiring.center.commSemiring` makes it a commutative semiring. For rings, `Subring.center` of Section 3 has the same carrier (`Subring.center_toSubsemiring`).

<?decl Subsemiring.center?>
:::

### Theorems and proofs

**Theorem (A Boolean ring is a Boolean algebra).** Let $R$ be a Boolean ring. With the operations of the first definition, $R$ is a Boolean algebra. Its order is $a \le b \iff a b = a$, its least element is $0$, its greatest element is $1$, and the complement of $a$ is $1 + a$.

*Proof.* By Section 1 of this chapter, $R$ is commutative and $a + a = 0$ for each $a$. The idea of the proof is to check each axiom of a Boolean algebra (Volume 4, Chapter 3, Section 2) by an expansion, with $a^2 = a$ and $a + a = 0$.

The meet. The operation $a \sqcap b = a b$ is commutative and associative, since the multiplication is, and $a \sqcap a = a^2 = a$.

The join. The operation $a \sqcup b = a + b + a b$ is commutative. For associativity, expand

$$(a \sqcup b) \sqcup c = (a + b + a b) + c + (a + b + a b) c = a + b + c + a b + a c + b c + a b c.$$

The right side is symmetric in $a, b, c$, so it is also $a \sqcup (b \sqcup c)$.

Absorption. $a \sqcup (a \sqcap b) = a + a b + a \cdot a b = a + a b + a b = a$, and $a \sqcap (a \sqcup b) = a (a + b + a b) = a + a b + a b = a$.

Two commutative and associative operations with the two absorption laws make a lattice, in which $a \le b$ means $a \sqcap b = a$. So the order is $a \le b \iff a b = a$.

Distributivity. $a \sqcap (b \sqcup c) = a (b + c + b c) = a b + a c + a b c$. On the other side, $(a \sqcap b) \sqcup (a \sqcap c) = a b + a c + a b \cdot a c = a b + a c + a b c$. The two sides agree.

Bounds. $0 \cdot a = 0$, so $0 \le a$. $a \cdot 1 = a$, so $a \le 1$.

Complements. $a \sqcap (1 + a) = a + a^2 = a + a = 0$. Also $a (1 + a) = 0$, so $a \sqcup (1 + a) = a + 1 + a + 0 = 1$. So $1 + a$ is a complement of $a$. A bounded distributive lattice in which each element has a complement is a Boolean algebra. $\square$

**Proposition (A Boolean algebra is a Boolean ring).** Let $B$ be a Boolean algebra. With the operations of the second definition, $B$ is a Boolean ring.

*Proof idea.* The symmetric difference is associative, $a \mathbin{\Delta} \bot = a$ and $a \mathbin{\Delta} a = \bot$. So $(B, \Delta, \bot)$ is an abelian group in which each element is its own negative. The meet is associative with the unit $\top$, and it distributes over the symmetric difference. Each square is $a \sqcap a = a$. These are the lemmas `symmDiff_assoc`, `symmDiff_bot`, `symmDiff_self` and `inf_symmDiff_distrib_left` of `Mathlib.Order.SymmDiff`, which Volume 4, Chapter 3, Section 2 describes. $\square$

**Proposition (The two constructions are inverse).** Let $R$ be a Boolean ring. The Boolean ring of the Boolean algebra of $R$ is $R$ again. Let $B$ be a Boolean algebra. The order of the Boolean algebra of the Boolean ring of $B$ is the order of $B$.

*Proof.* The product in both directions is the meet, so only the sum needs a check. In the Boolean algebra of $R$, put $x = a \sqcap b^c = a (1 + b) = a + a b$ and $y = a^c \sqcap b = b + a b$. Then $x y = a b + a b + a b + a b = 0$, so $a \mathbin{\Delta} b = x \sqcup y = x + y + x y = a + b$. For the second claim, the order of a lattice is fixed by its meet: $a \le b \iff a \sqcap b = a$. The product of the ring of $B$ is the meet of $B$, so $a b = a$ holds if and only if $a \le b$ in $B$. $\square$

The library has the two claims as the ring isomorphism `RingEquiv.asBoolRingAsBoolAlg` and the order isomorphism `OrderIso.asBoolAlgAsBoolRing`. A ring homomorphism of Boolean rings gives a bounded lattice homomorphism (`RingHom.asBoolAlg`), and conversely (`BoundedLatticeHom.asBoolRing`).

**Proposition (Minimal axioms for a commutative ring).** Let $R$ have operations $+$, $\cdot$, $-$ and elements $0$, $1$ with these seven laws: $+$ is associative, $0 + a = a$, $-a + a = 0$, $\cdot$ is associative and commutative, $1 a = a$, and $a (b + c) = a b + a c$. Then $R$ is a commutative ring.

*Proof.* By commutativity, $a 1 = 1 a = a$, and $(a + b) c = c (a + b) = c a + c b = a c + b c$. So all the laws of `Ring.ofMinimalAxioms` of Section 5 hold. The first three laws make $(R, +, 0)$ a group. Indeed, let $b = -a$ and $c = -b$. Then $a + b = (c + b) + (a + b) = c + ((b + a) + b) = c + b = 0$, and $a + 0 = a + (b + a) = (a + b) + a = a$. The addition is commutative by the theorem on the commutativity of the addition in Section 1: expand $(1 + 1)(a + b)$ in two ways and cancel. $\square$

This is `CommRing.ofMinimalAxioms`. It is a definition, used as `instance : CommRing R := CommRing.ofMinimalAxioms ...` for a new type.

**Proposition (The associator).** In a non-unital non-associative ring, the associator $[x, y, z]$ is additive in each argument. It is $0$ for all $x, y, z$ if and only if the multiplication is associative.

*Proof.* By the two distributive laws, $(x + x') y = x y + x' y$ and the same for each other position, so both $(x y) z$ and $x (y z)$ are additive in each argument, and so is their difference. The second claim is the definition: $[x, y, z] = 0$ means $(x y) z = x (y z)$. $\square$

The second claim is `associator_eq_zero_iff_associative`. In a `NonUnitalRing` the associator is $0$ (`associator_eq_zero`).

**Proposition (The closure is a Galois insertion).** Let $R$ be a ring. For a set $s \subseteq R$ and a subring $T$, $\langle s \rangle \subseteq T$ if and only if $s \subseteq T$. For each subring $T$, $\langle T \rangle = T$.

*Proof.* If $\langle s \rangle \subseteq T$, then $s \subseteq \langle s \rangle \subseteq T$. Conversely, if $s \subseteq T$, then $T$ is one of the subrings in the intersection that defines $\langle s \rangle$ (Section 3), so $\langle s \rangle \subseteq T$. For the second claim, take $s = T$: then $\langle T \rangle \subseteq T$ by the first claim, and $T \subseteq \langle T \rangle$. $\square$

The first claim says that the closure and the coercion to sets form a Galois connection, and the second makes it a Galois insertion (Volume 4, Chapter 6). This is `Subring.gi`, built from `Subring.closure_le` and `Subring.closure_eq`.

**Proposition (Range and center of a semiring).** Let $f : R \to S$ be a homomorphism of semirings. Then $f(R)$ is a subsemiring of $S$. The center $Z(R)$ is a subsemiring of $R$, and it is a commutative semiring.

*Proof.* $0 = f(0)$ and $1 = f(1)$ are in $f(R)$, and $f(x) + f(y) = f(x + y)$ and $f(x) f(y) = f(x y)$. For the center, $0$ and $1$ commute with each element. If $z, w \in Z(R)$, then $(z + w) a = z a + w a = a z + a w = a (z + w)$, and $(z w) a = z a w = a (z w)$, by the distributive laws and associativity. Two elements of $Z(R)$ commute with each other, so $Z(R)$ is commutative. $\square$

### Examples

**Example (The power set).** Let $X$ be a set and $R = \mathcal{P}(X)$, with $A + B = A \mathbin{\Delta} B$ and $A B = A \cap B$. Then $A^2 = A$, so $R$ is a Boolean ring with $0 = \varnothing$ and $1 = X$. The theorem gives $A \sqcap B = A \cap B$ and

$$A \sqcup B = A \mathbin{\Delta} B \mathbin{\Delta} (A \cap B) = A \cup B,$$

since a point of $A \cup B$ is in one or in all three of $A$, $B$ and $A \cap B$, and so it is in an odd number of them. The complement is $1 + A = X \mathbin{\Delta} A = X \setminus A$, and $A \le B$ means $A \cap B = A$, that is $A \subseteq B$. So the Boolean algebra of the ring $\mathcal{P}(X)$ is the usual algebra of subsets.

**Example (A product of copies of $\mathbb{Z}/2$).** Let $R = (\mathbb{Z}/2)^3$, a Boolean ring, since $0^2 = 0$ and $1^2 = 1$ in each component. Take $a = (1, 0, 1)$ and $b = (1, 1, 0)$. Then $a \sqcap b = a b = (1, 0, 0)$ and

$$a \sqcup b = a + b + a b = (0, 1, 1) + (1, 0, 0) = (1, 1, 1).$$

The complement of $a$ is $1 + a = (0, 1, 0)$. It is the algebra of the subsets of a set with three points.

**Example (The cross product).** Let $R = \mathbb{R}^3$ with the sum of vectors and the cross product $x \times y$. The cross product is bilinear, so $R$ is a non-unital non-associative ring. With the standard basis $e_1, e_2, e_3$, where $e_1 \times e_2 = e_3$, $e_2 \times e_3 = e_1$ and $e_3 \times e_1 = e_2$, the associator is

$$[e_1, e_1, e_2] = (e_1 \times e_1) \times e_2 - e_1 \times (e_1 \times e_2) = 0 - e_1 \times e_3 = e_2 \neq 0.$$

So the cross product is not associative. In Mathlib the cross product is `crossProduct`.

**Example (A range that is not a subring).** The inclusion $\mathbb{N} \to \mathbb{Z}$ is a homomorphism of semirings. Its range, as a subsemiring, is the set $\mathbb{N}$ of nonnegative integers. It is not a subring, since $-1 \notin \mathbb{N}$.

### The library around it

- `BooleanRing.mul_add_mul`: $a b + b a = 0$ in a Boolean ring, the key step in the proof that it is commutative.
- `ofBoolAlg_mul_ofBoolAlg_eq_left_iff`: $a b = a$ if and only if $a \le b$, the order of the theorem.
- `toBoolRing_symmDiff` and `ofBoolRing_mul`: the sum and the product of `AsBoolRing` in terms of the Boolean algebra.
- `Subring.closure_le` and `Subsemiring.closure_le`: the property of the closure behind the Galois insertion `Subring.gi`.
- `RingHom.map_rangeS`: the image of a range is the range of the composite.
- `Subsemiring.centerCongr`: isomorphic semirings have isomorphic centers.

### Exercises

1. (A) In the Boolean ring $\mathcal{P}(\{1, 2, 3, 4\})$, compute $\{1, 2\} \sqcup \{2, 3\}$ with the formula $a + b + a b$, and check that it is the union.
2. (A) Show that $\mathbb{Z}/2$ is the only Boolean ring that is a field.
3. (B) Let $R$ be a Boolean ring. Show that $a \le b$ if and only if $a + b + a b = b$, so the two usual definitions of the order of a lattice agree here.
4. (B) Let $R$ be a Boolean ring and $a \in R$. Show that $a R = \{a x : x \in R\}$ is a Boolean ring with the unit $a$, and that it is the interval $[0, a]$ of the Boolean algebra of $R$.
5. (B) Show that a ring homomorphism $f : R \to S$ of Boolean rings keeps $\sqcup$, $\sqcap$ and the complement.
6. (B) Show that in a non-unital non-associative ring the associator satisfies $[x, y, z] = 0$ when the multiplication is commutative and $x = z$. Hint: compute $(x y) x - x (y x)$.
7. (B) Find the center of the semiring of the $2 \times 2$ matrices over $\mathbb{N}$.
8. (C) Let $B$ be a Boolean algebra. Show directly that $a \sqcap (b \mathbin{\Delta} c) = (a \sqcap b) \mathbin{\Delta} (a \sqcap c)$, with $b \mathbin{\Delta} c = (b \sqcap c^c) \sqcup (b^c \sqcap c)$.

### Notes and history

The correspondence between Boolean rings and Boolean algebras is due to Stone in the textbooks, and it is the first step of the representation theorem of Stone, by which each Boolean algebra is an algebra of sets.

### Reference

<?reference?>
