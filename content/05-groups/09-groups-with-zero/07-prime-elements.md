---
title: Prime elements
kind: theory
modules:
  - Mathlib.Algebra.Prime.Defs
explains:
  E3: [Prime]
  E1: auto
families: []
requires: [V02.C02, V05.C01]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Prime elements

### Overview

A prime number $p$ has the property of Euclid: if $p$ divides a product $a b$, then $p$ divides $a$ or $b$. This property uses only the multiplication and the divisibility relation, so it makes sense in any commutative monoid with zero. Mathlib takes it as the definition of a prime element. This section proves the first theory of prime elements: primes divide a factor of each product that they divide, the primes of $\mathbb{Z}$ are the integers $\pm p$ with $p$ a prime number, and a factorization into primes is unique up to order and units. It also shows by examples how a prime element differs from an irreducible element.

Section 5 of this chapter describes the library of associated elements, primes and irreducible elements. It proves that a prime is irreducible in a cancellative monoid, as `Prime.irreducible`, and this section uses that result. The facts about prime numbers come from Volume 2, Chapter 2, Section 2.

In this section $M$ is a commutative monoid with zero. For $a, b \in M$, $a \mid b$ means $b = a c$ for some $c \in M$, and $a \sim b$ means $b = a u$ for a unit $u$.

### Definitions

**Definition (Prime element).** An element $p \in M$ is prime if $p \ne 0$, $p$ is not a unit, and for all $a, b \in M$, $p \mid a b$ implies $p \mid a$ or $p \mid b$.

::: mathlib
`Prime` · `Mathlib.Algebra.Prime.Defs`

`Prime p` is the conjunction `p ≠ 0 ∧ ¬IsUnit p ∧ ∀ a b, p ∣ a * b → p ∣ a ∨ p ∣ b`, for a type with `[CommMonoidWithZero M]`. The natural numbers also have the separate predicate `Nat.Prime`, and `Nat.prime_iff` says that the two agree on $\mathbb{N}$.

<?decl Prime?>
:::

The conditions $p \ne 0$ and "$p$ is not a unit" exclude trivial cases. The element $0$ has the divisibility property in a monoid without zero divisors, since $0 \mid a b$ forces $a = 0$ or $b = 0$, but it does not behave like a prime number. A unit $u$ divides each element, so it has the property for a trivial reason. The first properties are these. A prime is not $0$ and not $1$, by `not_prime_zero` and `not_prime_one`. If $p$ is prime and $p \sim q$, then $q$ is prime (Theorem 2 below). In a ring, a nonzero $p$ is prime if and only if the principal ideal $(p)$ is a prime ideal, by `Ideal.span_singleton_prime`; Volume 6 treats ideals.

**Definition (Irreducible element).** An element $p \in M$ is irreducible if $p$ is not a unit and $p = a b$ implies that $a$ or $b$ is a unit.

The class `Irreducible` of the monoid library states this definition for any monoid. Irreducible elements are the "atoms" of a factorization: they do not split into two non-units. The prime numbers are irreducible in $\mathbb{N}$, and Theorem 3 below shows that they are prime in $\mathbb{Z}$ up to sign. In a cancellative monoid each prime is irreducible, by `Prime.irreducible` of Section 5. The converse is false in general, by the example of $\mathbb{Z}[\sqrt{-5}]$ below.

### Theorems and proofs

**Theorem 1 (A prime divides a factor).** Let $p$ be prime and let $a_1, \dots, a_k \in M$ with $k \ge 1$. If $p \mid a_1 a_2 \cdots a_k$, then $p \mid a_i$ for some $i$. In particular, if $p \mid a^n$ for some $n$, then $p \mid a$.

*Proof.* Use induction on $k$. For $k = 1$ there is nothing to prove. Let $k \ge 2$ and write $a_1 \cdots a_k = (a_1 \cdots a_{k-1}) \, a_k$. By the definition, $p \mid a_1 \cdots a_{k-1}$ or $p \mid a_k$. In the first case the induction hypothesis gives $p \mid a_i$ for some $i \le k - 1$. For the second claim, $p \mid a^n$ with $n = 0$ means $p \mid 1$, so $p$ is a unit, which is false. So $n \ge 1$, and the first claim with $a_1 = \dots = a_n = a$ gives $p \mid a$. $\square$

The library form is `Prime.dvd_prod_iff` for the product of a list, and `Prime.dvd_of_dvd_pow` for powers.

**Theorem 2 (Associates of primes).** If $p$ is prime and $q = p u$ for a unit $u$, then $q$ is prime.

*Proof.* If $q = 0$, then $p = q u^{-1} = 0$, which is false. If $q$ is a unit, then $p = q u^{-1}$ is a unit, which is false. Let $q \mid a b$, so $a b = q c = p (u c)$. Then $p \mid a b$, so $p \mid a$ or $p \mid b$. Say $a = p d$. Then $a = q (u^{-1} d)$, so $q \mid a$. The other case is the same. $\square$

This is `Associated.prime`.

**Theorem 3 (The primes of $\mathbb{Z}$).** An integer $k$ is a prime element of $\mathbb{Z}$ if and only if $|k|$ is a prime number.

*Proof.* The units of $\mathbb{Z}$ are $\pm 1$, so $k \sim |k|$. By Theorem 2, $k$ is prime if and only if $|k|$ is prime. So let $k = n \ge 0$. First let $n$ be a prime element. Then $n \ne 0$ and $n \ne 1$, so $n \ge 2$. Let $n = a b$ with $a, b \in \mathbb{N}$. Then $n \mid a b$, so $n \mid a$ or $n \mid b$. Say $n \mid a$. Since $a \ne 0$, this gives $a \ge n = a b$, so $b \le 1$, and $b = 1$. So the only factorizations of $n$ are $1 \cdot n$ and $n \cdot 1$, and $n$ is a prime number. Conversely, let $n$ be a prime number. Then $n \ge 2$, so $n \ne 0$ and $n$ is not a unit. Let $n \mid a b$ with $a, b \in \mathbb{Z}$. Then $n \mid |a| \, |b|$ in $\mathbb{N}$. By Euclid's lemma (Volume 2, Chapter 2, Section 2), $n \mid |a|$ or $n \mid |b|$, so $n \mid a$ or $n \mid b$. $\square$

The library form is `Int.prime_iff_natAbs_prime`, with `Int.natAbs` for $|k|$.

**Theorem 4 (Uniqueness of prime factorizations).** Let $M$ be cancellative. Let $p_1, \dots, p_m$ and $q_1, \dots, q_n$ be primes with $p_1 \cdots p_m \sim q_1 \cdots q_n$. Then $m = n$, and after a change of the order of the $q_j$, $p_i \sim q_i$ for each $i$.

::: mathlib
`prime_factors_unique` · `Mathlib.RingTheory.UniqueFactorizationDomain.Basic`

The factorizations are multisets `f` and `g` of primes with `Associated f.prod g.prod`, and the conclusion is `Multiset.Rel Associated f g`: a matching of the two multisets by associated elements. A multiset is a list up to order, so no reordering is necessary.

<?decl prime_factors_unique?>
:::

*Proof.* Use induction on $m$. Write $p_1 \cdots p_m \, u = q_1 \cdots q_n$ with a unit $u$. Let $m = 0$. Then $q_1 \cdots q_n = u$ is a unit. If $n \ge 1$, then $q_1$ divides a unit, so $q_1$ is a unit, which is false. So $n = 0$. Now let $m \ge 1$. If $n = 0$, then $p_1 \cdots p_m u = 1$ and $p_m$ is a unit, which is false. So $n \ge 1$. The prime $p_m$ divides $q_1 \cdots q_n$, so by Theorem 1 it divides some $q_j$. Change the order so that $j = n$, and write $q_n = p_m c$. The prime $q_n$ is irreducible, by `Prime.irreducible`, and $p_m$ is not a unit, so $c$ is a unit and $p_m \sim q_n$. Now
$$p_1 \cdots p_{m-1} \, p_m \, u = q_1 \cdots q_{n-1} \, p_m \, c.$$
Since $p_m \ne 0$ and $M$ is cancellative, $p_1 \cdots p_{m-1} \, u = q_1 \cdots q_{n-1} \, c$. So $p_1 \cdots p_{m-1} \sim q_1 \cdots q_{n-1}$. By the induction hypothesis, $m - 1 = n - 1$ and, after a change of order, $p_i \sim q_i$ for $i \le m - 1$. $\square$

The theorem does not say that a factorization into primes exists. In $\mathbb{Z}$ it exists for each nonzero non-unit, by the fundamental theorem of arithmetic of Volume 2 and Theorem 3. Volume 9 studies the monoids in which it exists, the unique factorization monoids.

### Examples

**Example (Primes of $\mathbb{Z}$ and $\mathbb{N}$).** By Theorem 3 the primes of $\mathbb{Z}$ are $\pm 2, \pm 3, \pm 5, \pm 7, \dots$. The element $6$ is not prime: $6 \mid 2 \cdot 3$, but $6 \nmid 2$ and $6 \nmid 3$. The element $-1$ is a unit, so it is not prime. In the monoid with zero $\mathbb{N}$ the only unit is $1$, and the prime elements are the prime numbers, by `Nat.prime_iff`. The two factorizations $12 = 2 \cdot 2 \cdot 3$ and $-12 = (-3) \cdot 2 \cdot 2$ in $\mathbb{Z}$ illustrate Theorem 4: $12 \sim -12$, and the factors match as $2 \sim 2$, $2 \sim 2$ and $3 \sim -3$.

**Example (A field has no primes).** Let $K$ be a field. Each nonzero element of $K$ is a unit. So no element of $K$ satisfies both $p \ne 0$ and "$p$ is not a unit", and $K$ has no prime elements. The same holds in any group with zero.

**Example (Primes of $\mathbb{Z}/4$ and $\mathbb{Z}/6$).** In $\mathbb{Z}/4$ the units are $1$ and $3$, and $2 \mid x$ if and only if $x \in \{0, 2\}$, that is, $x$ is even. A product $a b$ is even if and only if $a$ or $b$ is even. So $2$ is prime in $\mathbb{Z}/4$. It is also irreducible: a product of two non-units lies in $\{0, 2\} \cdot \{0, 2\} = \{0\}$. In $\mathbb{Z}/6$ the same argument shows that $2$ is prime, since $2 \mid x$ if and only if $x$ is even. But $2 = 2 \cdot 4$ in $\mathbb{Z}/6$, and neither $2$ nor $4$ is a unit, since both are even. So $2$ is prime and not irreducible. This does not contradict `Prime.irreducible`, because $\mathbb{Z}/6$ is not cancellative: $2 \cdot 3 = 0 = 4 \cdot 3$.

**Counterexample (An irreducible element that is not prime).** Let $R = \mathbb{Z}[\sqrt{-5}] = \{a + b \sqrt{-5} : a, b \in \mathbb{Z}\}$, a subring of $\mathbb{C}$. The norm $N(a + b\sqrt{-5}) = a^2 + 5 b^2$ is the square of the absolute value, so $N(x y) = N(x) N(y)$. If $x y = 1$, then $N(x) = 1$, so $x = \pm 1$. The element $2$ is irreducible: if $2 = x y$ with non-units $x, y$, then $N(x) N(y) = 4$ with $N(x), N(y) \ne 1$, so $N(x) = 2$, but $a^2 + 5 b^2 = 2$ has no integer solution. The element $2$ is not prime: it divides $(1 + \sqrt{-5})(1 - \sqrt{-5}) = 6 = 2 \cdot 3$, but $2$ does not divide $1 + \sqrt{-5}$, since $\frac{1}{2} + \frac{1}{2} \sqrt{-5} \notin R$, and in the same way $2 \nmid 1 - \sqrt{-5}$. So the converse of `Prime.irreducible` fails, and Theorem 4 does not apply to factorizations into irreducible elements of $R$.

### The library around it

Section 5 of this chapter lists the lemmas on primes. The fields of the definition are `Prime.ne_zero`, `Prime.not_isUnit` and `Prime.dvd_or_dvd`, and `Prime.dvd_mul` is the form with "if and only if". The general monoid with zero has `Associated.prime_iff`, `Prime.irreducible` and `prime_mul_iff`. For the integers there is `Int.prime_iff_natAbs_prime`, and for the natural numbers `Nat.prime_iff`. The theory of unique factorization, with `prime_factors_unique`, lives in `Mathlib.RingTheory.UniqueFactorizationDomain.Basic`, which Volume 9 describes.

A proof that an element is prime usually goes through an equivalent condition. In a ring, `Ideal.span_singleton_prime` turns the question into a question about a prime ideal, and in $\mathbb{Z}$ the lemma `Int.prime_iff_natAbs_prime` turns it into a question about $\mathbb{N}$, where `Nat.Prime` is decidable.

### Exercises

1. (A) Show from the definition that $-7$ is prime in $\mathbb{Z}$, and that $0$, $-1$ and $15$ are not.
2. (A) Show that a group with zero has no prime elements.
3. (B) Find all the prime elements of $\mathbb{Z}/12$.
4. (B) Let $M$ be cancellative, let $p$ be prime and let $q$ be irreducible with $p \mid q$. Show that $p \sim q$.
5. (B) Let $p$ be prime and let $a, b \in M$ with $p \mid a^2 b$ and $p \nmid b$. Show that $p \mid a$.
6. (C) In $\mathbb{Z}[\sqrt{-5}]$ show that $3$, $1 + \sqrt{-5}$ and $1 - \sqrt{-5}$ are irreducible, and that the factorizations $6 = 2 \cdot 3 = (1 + \sqrt{-5})(1 - \sqrt{-5})$ do not match by associated elements.

### Notes and history

The property that defines a prime element is Euclid's lemma for the prime numbers, and textbooks name it after Euclid. Textbooks of algebra use the words "prime" and "irreducible" as in this section. In older texts on number theory the word "prime" often means "irreducible". The example of $\mathbb{Z}[\sqrt{-5}]$ is the standard first example of a ring without unique factorization.

### Reference

<?reference?>
