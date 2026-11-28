---
title: Unique factorization monoids and the factorization of an element
kind: theory
modules:
  - Mathlib.RingTheory.UniqueFactorizationDomain.Defs
  - Mathlib.RingTheory.UniqueFactorizationDomain.Basic
  - Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
explains:
  E3: [UniqueFactorizationMonoid, UniqueFactorizationMonoid.factors_unique, factorization]
  E1: [DvdNotUnit, WfDvdMonoid, WfDvdMonoid.exists_factors, UniqueFactorizationMonoid.irreducible_iff_prime, UniqueFactorizationMonoid.normalizedFactors, factorization_eq_count, factorization_mul, factorization_pow, associated_of_factorization_eq]
families: []
requires: [V06.C06, V09.C01]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Unique factorization monoids and the factorization of an element

### Overview

Volume 6, Chapter 6 defines a unique factorization domain by two conditions: every nonzero nonunit is a product of irreducible elements, and the product is unique up to order and units. It proves that a domain has these properties exactly when it satisfies the ascending chain condition on principal ideals and every irreducible element is prime. Mathlib takes this second form as the definition, and it states it for a commutative monoid with zero, so that $\mathbb{N}$ and the nonzero elements of a domain are covered too. This section states the definition of Mathlib, proves that it gives the existence and the uniqueness of factorizations, and defines the factorization of an element as a function that counts each normalized prime factor. With this function, divisibility, products and associates turn into statements about exponents, as for the integers.

### Definitions

Let $M$ be a commutative monoid with zero. It is cancellative if $ab = ac$ with $a \ne 0$ implies $b = c$. The definitions of associates, irreducible and prime elements of Volume 6, Chapter 6 apply in $M$ with no change. An element $a$ strictly divides $b$ if $a \ne 0$ and $b = ac$ for an element $c$ that is not a unit.

**Definition (Unique factorization monoid).** A cancellative commutative monoid with zero $M$ is a unique factorization monoid if:

1. strict divisibility is well-founded: there is no infinite sequence $a_1, a_2, a_3, \dots$ in $M$ in which $a_{i+1}$ strictly divides $a_i$ for every $i$;
2. every irreducible element of $M$ is prime.

The motivation is that the two conditions separate the two halves of unique factorization: condition 1 gives the existence of factorizations, and condition 2 gives their uniqueness. Both conditions are easy to check in examples. In a domain, condition 1 is a form of the ascending chain condition on principal ideals. The first properties are the theorems below: every nonzero nonunit is a product of irreducible elements, two such products for the same element agree up to order and units, and a domain is a unique factorization monoid if and only if it is a unique factorization domain in the sense of Volume 6.

::: mathlib
`UniqueFactorizationMonoid` · `Mathlib.RingTheory.UniqueFactorizationDomain.Defs`

`UniqueFactorizationMonoid α` is a `Prop` class over `CommMonoidWithZero α` that extends `IsCancelMulZero α`, with the fields `toWellFounded : WellFounded DvdNotUnit` and `irreducible_iff_prime`. Here `DvdNotUnit a b` is strict divisibility. Condition 1 alone is the class `WfDvdMonoid`, and the library has no separate class for unique factorization domains: a domain `R` with `[UniqueFactorizationMonoid R]` is one.

<?decl UniqueFactorizationMonoid?>
:::

**Definition (Factorization of an element).** Let $M$ be a unique factorization monoid with a normalization: a choice of one element $\operatorname{norm}(a)$ in each class of associates, with $\operatorname{norm}(ab) = \operatorname{norm}(a) \operatorname{norm}(b)$. For $a \ne 0$ let $\operatorname{nf}(a)$ be the multiset of normalized prime factors of $a$: the multiset of the elements $\operatorname{norm}(p_i)$ for a factorization $a \sim p_1 \cdots p_n$ into irreducible elements. The factorization of $a$ is the function
$$v(a) \colon M \to \mathbb{N}, \qquad v(a)(p) = \text{the number of times } p \text{ occurs in } \operatorname{nf}(a),$$
and $v(0) = 0$ by convention.

The motivation is the factorization $360 = 2^3 \cdot 3^2 \cdot 5$ of school arithmetic: the function $v(360)$ takes the values $3, 2, 1$ at $2, 3, 5$ and $0$ elsewhere. The multiset $\operatorname{nf}(a)$ is well defined by the uniqueness theorem below: two factorizations of $a$ have the same irreducible factors up to order and units, so the same normalized factors. The function $v(a)$ is nonzero only at finitely many normalized primes. The first properties are:

- $a \sim \prod_p p^{v(a)(p)}$ for $a \ne 0$, the product over the normalized primes $p$ with $v(a)(p) > 0$;
- $v(ab) = v(a) + v(b)$ for $a, b \ne 0$, and $v(a^n) = n \, v(a)$;
- two nonzero elements $a, b$ are associated if and only if $v(a) = v(b)$.

The theorem on the factorization function below proves them.

::: mathlib
`factorization` · `Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp`

`factorization n : α →₀ ℕ` is `Multiset.toFinsupp (normalizedFactors n)`, a finitely supported function, under `[NormalizationMonoid α]` and `[DecidableEq α]`. `factorization_eq_count` gives the value at `p`, and `factorization_zero` the convention at $0$. The natural numbers have their own function, `Nat.factorization`.

<?decl factorization?>
:::

### Theorems and proofs

**Theorem (Existence of factorizations).** Let $M$ be a cancellative commutative monoid with zero in which strict divisibility is well-founded. Then every nonzero nonunit $a \in M$ is a product of irreducible elements.

*Proof.* Let $S$ be the set of nonzero nonunits that are not products of irreducible elements, and suppose that $S$ is not empty. Strict divisibility is well-founded, so $S$ has a minimal element $a$: no element of $S$ strictly divides $a$. The element $a$ is not irreducible, since otherwise it is a product with one factor. It is nonzero and not a unit, so $a = bc$ with $b$ and $c$ not units. Both are nonzero, since $a \ne 0$. Then $b$ strictly divides $a$, as $a = bc$ with $c$ not a unit, and in the same way $c$ strictly divides $a$. By the minimality of $a$, neither $b$ nor $c$ lies in $S$, so both are products of irreducible elements. Then $a = bc$ is one too, a contradiction. $\square$

**Theorem (Uniqueness of factorizations).** Let $M$ be a unique factorization monoid. Let $p_1, \dots, p_n$ and $q_1, \dots, q_m$ be irreducible elements with $p_1 \cdots p_n \sim q_1 \cdots q_m$. Then $n = m$, and there is a permutation $\sigma$ of $\{1, \dots, n\}$ with $p_i \sim q_{\sigma(i)}$ for all $i$.

*Proof.* Use induction on $n$. Let $n = 0$, so $q_1 \cdots q_m \sim 1$ is a unit. If $m \ge 1$, then $q_1$ divides a unit and so is a unit, but an irreducible element is not a unit. So $m = 0$.

Let $n \ge 1$. By condition 2 the element $p_n$ is prime. It divides $q_1 \cdots q_m$ up to a unit, so it divides one factor. Renumber the $q_j$ so that $p_n \mid q_m$; this needs $m \ge 1$, since $p_n$ is not a unit. Write $q_m = p_n c$. Since $q_m$ is irreducible and $p_n$ is not a unit, $c$ is a unit, so $p_n \sim q_m$. Now $p_1 \cdots p_{n-1} \, p_n \cdot w = q_1 \cdots q_{m-1} \, p_n c$ for a unit $w$. The element $p_n$ is nonzero, and $M$ is cancellative, so $p_1 \cdots p_{n-1} \, w = q_1 \cdots q_{m-1} \, c$, that is, $p_1 \cdots p_{n-1} \sim q_1 \cdots q_{m-1}$. By induction $n - 1 = m - 1$, and a permutation matches the first $n - 1$ factors up to associates. Extend it by $n \mapsto m$. $\square$

::: mathlib
`UniqueFactorizationMonoid.factors_unique` · `Mathlib.RingTheory.UniqueFactorizationDomain.Basic`

For multisets `f g : Multiset α` of irreducible elements with `Associated f.prod g.prod`, it gives `Multiset.Rel Associated f g`: the two multisets can be matched one to one by associated elements. A multiset holds the factors with repetitions and without an order, so no permutation is needed. The proof reduces to `prime_factors_unique` by `irreducible_iff_prime`.

<?decl UniqueFactorizationMonoid.factors_unique?>
:::

**Theorem (Unique factorization monoids and unique factorization domains).** Let $R$ be a domain. Strict divisibility in $R$ is well-founded if and only if $R$ satisfies the ascending chain condition on principal ideals. So $R$ is a unique factorization monoid if and only if $R$ is a unique factorization domain in the sense of Volume 6, Chapter 6.

*Proof.* For nonzero $a, b \in R$, $b$ strictly divides $a$ if and only if $(a) \subsetneq (b)$. Indeed, if $a = bc$ with $c$ not a unit, then $(a) \subseteq (b)$, and $(a) = (b)$ would give $b = ad = bcd$, so $cd = 1$ after cancellation of $b$, a contradiction. Conversely, if $(a) \subsetneq (b)$, then $a = bc$, and $c$ is not a unit, since otherwise $(a) = (b)$.

Suppose that the chain condition fails: there is a chain $(a_1) \subsetneq (a_2) \subsetneq \cdots$. At most the first ideal is $(0)$, so after the removal of $a_1$ all $a_i$ are nonzero, and $a_{i+1}$ strictly divides $a_i$ for every $i$. So strict divisibility is not well-founded. Conversely, suppose that $a_1, a_2, \dots$ is a sequence with $a_{i+1}$ strictly dividing $a_i$. Then $a_i \ne 0$ for $i \ge 2$, by the definition of strict divisibility, and $(a_2) \subsetneq (a_3) \subsetneq \cdots$ is a chain that does not stop. A relation on $R$ is well-founded if and only if it has no infinite descending sequence; this fact of set theory is outside the subject and well known.

By the theorem on irreducible elements in a unique factorization domain (Volume 6, Chapter 6, Section 3), a domain is a unique factorization domain if and only if it satisfies the chain condition and every irreducible element is prime. With the first part this is the definition of a unique factorization monoid. $\square$

**Theorem (The factorization function).** Let $M$ be a unique factorization monoid with a normalization, and $a, b \in M$ nonzero.

1. $a \sim \prod_p p^{v(a)(p)}$.
2. $v(ab) = v(a) + v(b)$, and $v(a^n) = n \, v(a)$ for $n \ge 0$.
3. $a \sim b$ if and only if $v(a) = v(b)$.

*Proof.* (1) Write $a \sim p_1 \cdots p_n$ with irreducible $p_i$, by the existence theorem (a unit is the empty product). Each $p_i$ is associated to $\operatorname{norm}(p_i)$, so $a \sim \prod_i \operatorname{norm}(p_i)$. Group equal factors: the factor $p$ occurs $v(a)(p)$ times.

(2) Let $a \sim p_1 \cdots p_n$ and $b \sim q_1 \cdots q_m$ with irreducible factors. Then $ab \sim p_1 \cdots p_n q_1 \cdots q_m$ is a factorization of $ab$, and by uniqueness its normalized factors are those of this product. So $\operatorname{nf}(ab) = \operatorname{nf}(a) + \operatorname{nf}(b)$ as multisets, and the counts add. The formula for $a^n$ follows by induction on $n$, with $v(1) = 0$.

(3) If $a \sim b$, a factorization of $b$ is a factorization of $a$ after a change by a unit, so $\operatorname{nf}(a) = \operatorname{nf}(b)$ by uniqueness. If $v(a) = v(b)$, then part 1 gives $a \sim \prod_p p^{v(a)(p)} = \prod_p p^{v(b)(p)} \sim b$. $\square$

### Examples

**Example (The integers).** The ring $\mathbb{Z}$ is a Euclidean domain (Section 13), so a principal ideal domain, and a unique factorization domain by Volume 6, Chapter 6. Its normalization is $\operatorname{norm}(a) = |a|$. For $a = -360 = -1 \cdot 2^3 \cdot 3^2 \cdot 5$ the normalized factors are $\{2, 2, 2, 3, 3, 5\}$, and $v(-360)$ takes the values $3, 2, 1$ at $2, 3, 5$. The two factorizations $12 = 2 \cdot 2 \cdot 3 = (-3) \cdot 2 \cdot (-2)$ agree up to order and units, as the uniqueness theorem says, with $2 \sim -2$ and $3 \sim -3$.

**Example (Polynomials over $\mathbb{Q}$).** In $\mathbb{Q}[X]$ the normalization makes a polynomial monic, and the units are the nonzero constants. For $f = 2X^3 - 2X$:
$$f = 2 \cdot X \cdot (X - 1) \cdot (X + 1),$$
so $v(f)$ takes the value $1$ at $X$, $X - 1$ and $X + 1$, and $0$ elsewhere. The constant $2$ is a unit and does not appear. For $g = X^2 (X - 1)$, $v(fg) = v(f) + v(g)$ takes the values $3, 2, 1$ at $X$, $X - 1$, $X + 1$.

**Counterexample (Condition 2 fails in $\mathbb{Z}[\sqrt{-5}]$).** Let $R = \mathbb{Z}[\sqrt{-5}]$ with the norm $N(a + b\sqrt{-5}) = a^2 + 5b^2$, which is multiplicative. The units are $\pm 1$, the elements of norm $1$. If $x$ strictly divides $y \ne 0$, then $N(x) < N(y)$, since the cofactor has norm at least $2$. So condition 1 holds. But
$$6 = 2 \cdot 3 = (1 + \sqrt{-5})(1 - \sqrt{-5}).$$
No element has norm $2$ or $3$, as $a^2 + 5b^2 \in \{2, 3\}$ has no solution. So $2$, $3$ and $1 \pm \sqrt{-5}$, of norms $4, 9, 6, 6$, are irreducible. The element $2$ is not associated to $1 \pm \sqrt{-5}$, since the norms differ. So the conclusion of the uniqueness theorem fails, and $2$ is irreducible but not prime: $2 \mid (1 + \sqrt{-5})(1 - \sqrt{-5})$, and $2$ divides neither factor.

**Counterexample (Condition 1 fails).** Let $R = \mathbb{Z} + X \mathbb{Q}[X]$, the polynomials over $\mathbb{Q}$ with an integer constant term. A unit $f$ of $R$ has an inverse of degree $0$, so $f = \pm 1$. Then
$$X = 2 \cdot \frac{X}{2}, \qquad \frac{X}{2} = 2 \cdot \frac{X}{4}, \qquad \dots,$$
and $2$ is not a unit. So $X/2^{i+1}$ strictly divides $X/2^i$ for every $i$, and strict divisibility is not well-founded.

### The library around it

The existence theorem is `WfDvdMonoid.exists_factors`, and the function `UniqueFactorizationMonoid.factors` chooses a multiset of irreducible factors, with `UniqueFactorizationMonoid.factors_prod`. The normalized multiset is `UniqueFactorizationMonoid.normalizedFactors`. The library gives a unique factorization monoid from factorizations into primes, `UniqueFactorizationMonoid.of_exists_prime_factors`, and from a principal ideal domain, `PrincipalIdealRing.to_uniqueFactorizationMonoid`. The parts of the theorem on the factorization function are `factorization_mul`, `factorization_pow` and `associated_of_factorization_eq`, and `support_factorization` says that the support of `factorization n` is the set of normalized factors. A unique factorization monoid with a normalization is a normalized gcd monoid, `UniqueFactorizationMonoid.toNormalizedGCDMonoid`, so the gcd and lcm of Section 13 exist in it. Section 5 of this chapter is a guide to the rest of the library.

### Exercises

1. (A) Compute $v(-5040)$ in $\mathbb{Z}$. Compute $v(X^4 - 1)$ in $\mathbb{Q}[X]$ and in $\mathbb{C}[X]$, with monic normalized factors.
2. (A) Write $-12$ as a product of irreducible elements of $\mathbb{Z}$ in two ways, and give the matching of factors by associates that the uniqueness theorem gives.
3. (A) Show directly that strict divisibility in $\mathbb{Z}$ is well-founded: if $b$ strictly divides $a \ne 0$, then $|b| < |a|$.
4. (B) Let $k$ be a field. Show from the definition that $k[X]$ is a unique factorization monoid: use the degree for condition 1, and part 1 of the proposition on coprime elements of Section 13 for condition 2.
5. (B) Show that $3$ is irreducible and not prime in $\mathbb{Z}[\sqrt{-5}]$.
6. (B) Let $M$ be a unique factorization monoid with a normalization, and $a, b \in M$ nonzero. Show that $a \mid b$ if and only if $v(a)(p) \le v(b)(p)$ for every normalized prime $p$. Deduce that $\prod_p p^{\min(v(a)(p), v(b)(p))}$ is a greatest common divisor of $a$ and $b$.
7. (C) Let $R = \mathbb{Z} + X \mathbb{Q}[X]$. Show that an element of $R$ with constant term $0$ is not irreducible, and deduce that $X$ is not a product of irreducible elements of $R$.

### Notes and history

The uniqueness of the factorization of integers into primes is the fundamental theorem of arithmetic. The example $6 = 2 \cdot 3 = (1 + \sqrt{-5})(1 - \sqrt{-5})$ is the standard first example of a ring of integers without unique factorization of elements. In such rings the ideals of Dedekind have unique factorization.

### Reference

<?reference?>
