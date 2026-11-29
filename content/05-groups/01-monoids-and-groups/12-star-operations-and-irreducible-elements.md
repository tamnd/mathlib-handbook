---
title: Star operations and irreducible elements
kind: theory
modules:
  - Mathlib.Algebra.Notation.Defs
  - Mathlib.Algebra.Group.Irreducible.Defs
explains:
  E3: [Star, Irreducible]
  E2: []
  E1: auto
families: []
requires: [V01.C04, V02.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Star operations and irreducible elements

### Overview

This section studies two notions that live in a monoid and that depend on the units of the monoid. The first one is a star operation: a map $x \mapsto x^*$ that behaves like the inverse of a group, or like the conjugation of complex numbers, or like the transpose of matrices. The second one is an irreducible element: an element that is not a unit and that has no factorization into two elements that are not units. The prime numbers are the irreducible elements of the monoid $(\mathbb{N}, \cdot)$.

The two notions meet in one theorem. A star operation that reverses products sends units to units, and so it sends irreducible elements to irreducible elements. The section also proves that each natural number $n \ge 2$ is a product of irreducible elements, and it gives a monoid in which such a factorization is not unique. That monoid shows why unique factorization in $\mathbb{N}$ is a theorem and not a formal consequence of the definitions.

In Mathlib the class `Star` is only notation: it gives a map `star` and no axioms. The axioms come in the classes `InvolutiveStar` and `StarMul`, which Volume 6 uses for rings with an involution. The predicate `Irreducible` is defined for each monoid. It asks for no zero and no commutativity.

### Definitions

**Definition (Star operation).** Let $M$ be a set. A star operation on $M$ is a map $M \to M$, written $x \mapsto x^*$. On a monoid, a star operation is involutive if $(x^*)^* = x$ for each $x$, and it reverses products if $(x y)^* = y^* x^*$ for all $x, y$. A star monoid is a monoid with an involutive star operation that reverses products.

The motivation is the common form of three operations. In a group the inverse satisfies $(x^{-1})^{-1} = x$ and $(x y)^{-1} = y^{-1} x^{-1}$, by Section 1 of this chapter. On the complex numbers the conjugation satisfies $\bar{\bar z} = z$ and $\overline{z w} = \bar z \bar w = \bar w \bar z$. On the square matrices the transpose satisfies $(A^T)^T = A$ and $(A B)^T = B^T A^T$. A star monoid is the setting in which the facts that these three operations share can be proved once. The order of the factors in $(x y)^* = y^* x^*$ is the order of the inverse, not the order of the original product. In a commutative monoid the two orders agree.

The first properties of a star monoid are in the first theorem below: the star of $1$ is $1$, the star of a power is the power of the star, and the star of a unit is a unit. An involutive star operation is a bijection, because it is its own inverse map.

::: mathlib
`Star` · `Mathlib.Algebra.Notation.Defs`

The class `Star R` has one field, the map `star : R → R`, and no axioms. The class `InvolutiveStar` adds `star (star r) = r`, and `StarMul` adds `star (r * s) = star s * star r`, the field `StarMul.star_mul`. These two classes are in `Mathlib.Algebra.Star.Basic`, in Volume 6. The textbook word "involution" covers both axioms at once, while Mathlib splits them so that a class can ask for exactly what it uses.

<?decl Star?>
:::

**Definition (Irreducible element).** Let $M$ be a monoid. An element $p \in M$ is irreducible if $p$ is not a unit, and if for each factorization $p = a b$ with $a, b \in M$ the factor $a$ or the factor $b$ is a unit.

The definition captures the elements that cannot be split into smaller pieces. A unit can always be split, since $u = (u v)(v^{-1})$ for each unit $v$, so the definition leaves the units out. A factorization $p = a b$ with a unit factor, such as $p = (p u^{-1}) u$, is trivial: it only moves a unit from one factor to the other. So $p$ is irreducible exactly when $p$ is not a unit and each factorization of $p$ is trivial. The first properties follow from the definition at once. The unit $1$ is not irreducible, because it is a unit. If $p$ is irreducible and $u$ is a unit, then $u p$ is irreducible. Indeed $u p$ is not a unit, since otherwise $p = u^{-1}(u p)$ would be a unit. If $u p = a b$, then $p = (u^{-1} a) b$, so $u^{-1} a$ or $b$ is a unit, and so $a$ or $b$ is a unit. A group has no irreducible element at all, because each element of a group is a unit.

::: mathlib
`Irreducible` · `Mathlib.Algebra.Group.Irreducible.Defs`

A structure with the two fields `Irreducible.not_isUnit` and `Irreducible.isUnit_or_isUnit`, and `irreducible_iff` restates it. It needs only `[Monoid M]`. The statement with a unit factor is `irreducible_units_mul`, and `not_irreducible_one` says that $1$ is not irreducible. A textbook often defines irreducible elements only in an integral domain; Mathlib uses the same definition in each monoid, and `Irreducible.ne_zero` adds that $p \neq 0$ when there is a zero.

<?decl Irreducible?>
:::

### Theorems and proofs

**Theorem (A star monoid respects the unit, powers and units).** Let $M$ be a star monoid. Then $1^* = 1$, and $(x^n)^* = (x^*)^n$ for each $x \in M$ and $n \in \mathbb{N}$. An element $x$ is a unit if and only if $x^*$ is a unit, and then $(x^*)^{-1} = (x^{-1})^*$.

*Proof.* Put $e = 1^*$. Let $x \in M$. Since the star operation is involutive, $x = (x^*)^*$. So
$$e x = 1^* (x^*)^* = (x^* \cdot 1)^* = (x^*)^* = x.$$
The second step uses the rule $(y z)^* = z^* y^*$ with $y = x^*$ and $z = 1$. So $e a = a$ for each $a \in M$. By the lemma on the uniqueness of the unit in Section 1 of this chapter, $e = 1$.

For the powers, use induction on $n$. For $n = 0$ both sides are $1$, by the first claim. Assume $(x^n)^* = (x^*)^n$. The powers of one element commute with each other, so $x^{n+1} = x \cdot x^n$. Then
$$(x^{n+1})^* = (x \cdot x^n)^* = (x^n)^* x^* = (x^*)^n x^* = (x^*)^{n+1}.$$

For the units, let $x$ be a unit with inverse $y$, so $x y = 1$ and $y x = 1$. Apply the star operation to both equations. Then $y^* x^* = (x y)^* = 1^* = 1$ and $x^* y^* = (y x)^* = 1^* = 1$. So $x^*$ is a unit with inverse $y^* = (x^{-1})^*$. Conversely, if $x^*$ is a unit, then the same argument shows that $(x^*)^* = x$ is a unit. $\square$

::: mathlib
`isUnit_star` · `Mathlib.Algebra.Star.Basic`

The equivalence `IsUnit (star a) ↔ IsUnit a`, for a monoid with `[StarMul R]`. The other claims are `star_one` and `star_pow`, and `star_inv` gives the inverse in a group.

<?decl isUnit_star?>
:::

**Theorem (The star of an irreducible element).** Let $M$ be a star monoid and let $p \in M$ be irreducible. Then $p^*$ is irreducible.

*Proof.* First, $p^*$ is not a unit. Otherwise $p = (p^*)^*$ is a unit, by the previous theorem, and an irreducible element is not a unit. Next, let $p^* = a b$ with $a, b \in M$. Apply the star operation. Then
$$p = (p^*)^* = (a b)^* = b^* a^*.$$
Since $p$ is irreducible, $b^*$ or $a^*$ is a unit. By the previous theorem, $b$ or $a$ is a unit. So each factorization of $p^*$ has a unit factor, and $p^*$ is irreducible. $\square$

Both axioms of a star monoid enter the proof. The rule for products turns a factorization of $p^*$ into a factorization of $p$. The involution brings $p$ back from $p^*$.

**Theorem (Irreducible natural numbers).** In the monoid $(\mathbb{N}, \cdot)$, a number $p$ is irreducible if and only if $p$ is prime.

*Proof.* The only unit of $(\mathbb{N}, \cdot)$ is $1$. Indeed, if $a b = 1$ in $\mathbb{N}$, then $a \ne 0$ and $b \ne 0$, so $a \ge 1$ and $b \ge 1$, and $a = b = 1$ since $a b = 1$.

Let $p$ be irreducible. Then $p \ne 1$, since $1$ is a unit. Also $p \ne 0$, because $0 = 0 \cdot 0$ is a factorization in which no factor is a unit. So $p \ge 2$. Let $a$ divide $p$, say $p = a b$. Then $a = 1$ or $b = 1$, since $1$ is the only unit. If $b = 1$, then $a = p$. So the only divisors of $p$ are $1$ and $p$, and $p$ is prime.

Conversely, let $p$ be prime. Then $p \ge 2$, so $p$ is not the unit $1$. Let $p = a b$. Then $a$ divides $p$, so $a = 1$ or $a = p$. If $a = p$, then $p = p b$ with $p \ne 0$, so $b = 1$ by cancellation in $\mathbb{N}$. In both cases a factor is the unit $1$. So $p$ is irreducible. $\square$

::: mathlib
`Nat.irreducible_iff_nat_prime` · `Mathlib.Data.Nat.Prime.Defs`

The theorem above: `Irreducible a ↔ Nat.Prime a`. The unit of $\mathbb{N}$ is unique by `Nat.isUnit_iff`. Mathlib defines `Nat.Prime p` as `Irreducible p` in the monoid `ℕ`, so the proof of this lemma is the definition, and the textbook form with divisors is the lemma `Nat.prime_def`.

<?decl Nat.irreducible_iff_nat_prime?>
:::

**Theorem (Factorization into irreducible elements in $\mathbb{N}$).** Each natural number $n \ge 2$ is a product of finitely many irreducible elements of $(\mathbb{N}, \cdot)$.

*Proof.* Use strong induction on $n$. Let $n \ge 2$, and assume the claim for each $m$ with $2 \le m < n$. The number $n$ is not a unit, because $n \ne 1$. If $n$ is irreducible, then $n$ is a product with one factor. Otherwise $n$ has a factorization $n = a b$ in which neither $a$ nor $b$ is a unit. Then $a \ne 1$ and $b \ne 1$. Also $a \ne 0$ and $b \ne 0$, since $n \ne 0$. So $a \ge 2$ and $b \ge 2$. Then $n = a b \ge 2 a > a$, and in the same way $n > b$. By the hypothesis of induction, $a$ and $b$ are products of irreducible elements. So $n = a b$ is a product of irreducible elements. $\square$

The proof uses one property of $\mathbb{N}$ beyond the definitions: a nontrivial factor is smaller than the product. The proof says nothing about uniqueness. The uniqueness of the factorization in $\mathbb{N}$ needs a further idea: an irreducible number that divides a product divides one of the factors. Volume 2 proves it for the integers. The examples below show a monoid in which the existence holds by the same proof and the uniqueness fails.

::: mathlib
`irreducible_or_factor` · `Mathlib.Algebra.Group.Irreducible.Defs`

The step of the proof: a non-unit is irreducible, or it is a product of two non-units. The general existence theorem is `WfDvdMonoid.exists_factors`, for a commutative monoid with zero in which strict divisibility is well founded. For the natural numbers, `Nat.prod_primeFactorsList` states that the list of the prime factors of $n \neq 0$ has the product $n$.

<?decl irreducible_or_factor?>
:::

### Examples

**Example (Three star monoids).** The first one is a group $G$ with $x^* = x^{-1}$. This star operation is involutive and reverses products, by the theorem on the inverses of inverses and products of Section 1. Each element of $G$ is a unit, so $G$ has no irreducible element, and the theorem on the star of an irreducible element says nothing here. The second one is $(\mathbb{C}, \cdot)$ with $z^* = \bar z$. For $z = 1 + 2i$ and $w = 3 - i$, the product is $z w = 3 - i + 6i + 2 = 5 + 5i$, so $(z w)^* = 5 - 5i$. On the other side, $w^* z^* = (3 + i)(1 - 2i) = 3 - 6i + i + 2 = 5 - 5i$. The two sides agree. The third one is the monoid of the real $2 \times 2$ matrices with $A^* = A^T$. Let $A = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ and $B = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$. Then $A B = \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix}$, so $(A B)^T = \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix}$. Also $B^T A^T = A B$ here, since $B^T = A$ and $A^T = B$. But $A^T B^T = B A = \begin{pmatrix} 1 & 1 \\ 1 & 2 \end{pmatrix}$, which is not $(A B)^T$. So the transpose reverses products, and it does not keep their order.

**Counterexample (A star operation with no laws).** On $\mathbb{Z}$, put $x^* = 0$ for each $x$. This is a star operation in the sense of the definition, and it is an instance of the class `Star` of Mathlib, because that class asks for no axioms. It is not involutive: $(1^*)^* = 0 \ne 1$. The first theorem fails for it: $1^* = 0 \ne 1$. So each theorem of this section needs the two axioms of a star monoid, and the class `Star` alone gives none of them.

**Example (The irreducible integers).** In the monoid $(\mathbb{Z}, \cdot)$ the units are $1$ and $-1$. The irreducible elements are the numbers $\pm p$ with $p$ a prime. Indeed, let $n = a b$ in $\mathbb{Z}$. Then $|n| = |a| |b|$ in $\mathbb{N}$, and $a$ is a unit exactly when $|a| = 1$. So $n$ is irreducible in $\mathbb{Z}$ exactly when $|n|$ is irreducible in $\mathbb{N}$, that is, when $|n|$ is prime. For example, $-7$ is irreducible, $6 = 2 \cdot 3$ is not, and $0 = 0 \cdot 0$ is not.

**Example (A monoid without unique factorization).** Let $H = \{1, 5, 9, 13, 17, \dots\}$ be the set of the positive integers $n$ with $n \equiv 1 \pmod 4$. It is closed under the product: $(4 a + 1)(4 b + 1) = 4(4 a b + a + b) + 1$. So $H$ is a commutative monoid. Its only unit is $1$, since a unit of $H$ is a unit of $(\mathbb{N}, \cdot)$. An element $n > 1$ of $H$ is irreducible when it is not a product of two elements of $H$ that are both larger than $1$. The number $9$ is irreducible in $H$: its divisors in $\mathbb{N}$ are $1, 3, 9$, and $3 \notin H$. The number $21$ is irreducible in $H$: its divisors are $1, 3, 7, 21$, and $3 \equiv 7 \equiv 3 \pmod 4$. The number $49$ is irreducible in $H$, because its divisors are $1, 7, 49$. Now
$$441 = 9 \cdot 49 = 21 \cdot 21.$$
These are two factorizations of $441$ into irreducible elements of $H$. They are different, because $9$ is not a factor of the second one and $H$ has no unit other than $1$ to move between the factors. The proof of the existence theorem works in $H$ word for word, so each element of $H$ larger than $1$ is a product of irreducible elements, but the product is not unique.

### The library around it

The module `Mathlib.Algebra.Notation.Defs` holds the notation classes that come before any axiom: `Star` for `star`, and also the classes for the inverse, the division and the powers. Section 3 of this chapter gives the other notation classes. The axioms of a star operation are in `Mathlib.Algebra.Star.Basic`, in Volume 6. There `InvolutiveStar.star_involutive` states that the star operation is an involution, `star_injective` that it is injective, and `starMulEquiv` that a `StarMul` gives an isomorphism of $R$ with its opposite monoid `MulOpposite`. A commutative monoid with a `StarMul` gets an automorphism `starMulAut`, because in that case the opposite monoid is the monoid itself. The class `TrivialStar` says that the star operation is the identity, as for the star operation on `ℝ`. The lemma `IsUnit.star` is one direction of the first theorem.

The module `Mathlib.Algebra.Group.Irreducible.Defs` defines `Irreducible` and its additive copy `AddIrreducible`, and the lemmas `Irreducible.ne_one`, `not_irreducible_one` and `of_irreducible_mul`. Section 11 of this chapter gives the API of `Mathlib.Algebra.Group.Irreducible.Lemmas`: `irreducible_mul_iff` describes the irreducible products, and `Irreducible.not_isSquare` says that a square is not irreducible. An isomorphism of monoids preserves irreducible elements, by `MulEquiv.irreducible_iff`, and an element associated with an irreducible element is irreducible, by `Associated.irreducible`. The prime elements need a zero. In a commutative monoid with zero and no zero divisors, a prime element is irreducible, by `Prime.irreducible`, and Chapter 9 of this volume treats primes.

### Exercises

1. (A) Show that $0$ is not irreducible in $(\mathbb{N}, \cdot)$, and that $1$ is not irreducible in any monoid.
2. (A) List the irreducible elements of the monoid $H = \{1, 5, 9, 13, \dots\}$ of the examples that are smaller than $50$.
3. (A) Show that on a commutative monoid the identity map is a star operation that is involutive and reverses products. Show that on a monoid that is not commutative the identity map does not reverse products.
4. (B) Let $M$ be a star monoid and let $x \in M$. Show that $(x x^*)^* = x x^*$ and $(x^* x)^* = x^* x$.
5. (B) Let $f : M \to N$ be an isomorphism of monoids. Show that $f$ sends the units of $M$ onto the units of $N$, and that $p$ is irreducible in $M$ if and only if $f(p)$ is irreducible in $N$.
6. (B) Let $M$ be a commutative monoid, let $p$ be irreducible and let $u$ be a unit. Show that $p u$ is irreducible. Then prove that $p^2$ is never irreducible.
7. (C) In the monoid $H$ of the examples, show that $693 = 9 \cdot 77 = 21 \cdot 33$, and that $9$, $21$, $33$ and $77$ are irreducible in $H$. Then show that each element of $H$ larger than $1$ is a product of irreducible elements of $H$.
8. (C) Let $M$ be a star monoid. Show that the map $x \mapsto x^*$ is an isomorphism of $M$ with its opposite monoid, in which the product is $x \cdot y = y x$. Show that an element is irreducible in $M$ if and only if it is irreducible in the opposite monoid, and deduce the theorem on the star of an irreducible element from Exercise 5.

### Notes and history

The monoid $H$ of the integers congruent to $1$ modulo $4$ is often called the Hilbert monoid in textbooks of algebra and number theory. It is the standard example of a monoid in which factorizations into irreducible elements exist but are not unique. The same failure in the ring $\mathbb{Z}[\sqrt{-5}]$, with $6 = 2 \cdot 3 = (1 + \sqrt{-5})(1 - \sqrt{-5})$, led to the theory of ideals of Kummer and Dedekind.

The name star operation comes from the notation $x^*$ for the adjoint of an operator on a Hilbert space. The algebras with such an operation are the subject of the theory of operator algebras. Mathlib uses the one class `Star` for all these operations, from the inverse of a group to the adjoint of a matrix.

### Reference

<?reference?>
