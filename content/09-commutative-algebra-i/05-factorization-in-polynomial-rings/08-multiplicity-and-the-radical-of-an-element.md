---
title: Multiplicity and the radical of an element
kind: api
modules:
  - Mathlib.RingTheory.Multiplicity
  - Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
  - Mathlib.RingTheory.UniqueFactorizationDomain.Moebius
  - Mathlib.RingTheory.Radical.Basic
  - Mathlib.RingTheory.Radical.NatInt
explains:
  E2: [pow_dvd_iff_le_emultiplicity, emultiplicity_mul, emultiplicity_add_eq_min, UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors, UniqueFactorizationMonoid.dvd_iff_multiplicity_le, IsRelPrime.moebius_mul, UniqueFactorizationMonoid.exists_dvd_pow_iff_radical_dvd, UniqueFactorizationMonoid.squarefree_radical, UniqueFactorizationMonoid.associated_iff_multiplicity_eq, UniqueFactorizationMonoid.radical, UniqueFactorizationMonoid.radical_dvd_self, UniqueFactorizationMonoid.radical_eq_of_associated, UniqueFactorizationMonoid.radical_mul, UniqueFactorizationMonoid.radical_mul_dvd, UniqueFactorizationMonoid.radical_mul_of_isUnit_left, UniqueFactorizationMonoid.radical_of_prime, UniqueFactorizationMonoid.radical_pow, UniqueFactorizationMonoid.radical_pow_of_prime, UniqueFactorizationMonoid.radical_prod, UniqueFactorizationMonoid.radical_prod_dvd]
  E1: auto
lower:
  UniqueFactorizationMonoid.associated_iff_multiplicity_eq: "a corollary of UniqueFactorizationMonoid.dvd_iff_multiplicity_le applied in both directions"
  UniqueFactorizationMonoid.radical: "a construction on top of the factorization of UniqueFactorizationMonoid: the product of UniqueFactorizationMonoid.primeFactors"
  UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors: "the link between emultiplicity and the multiset normalizedFactors, a computation rule that follows from the uniqueness of factorization in UniqueFactorizationMonoid"
  UniqueFactorizationMonoid.dvd_iff_multiplicity_le: "a consequence of emultiplicity_eq_count_normalizedFactors and dvd_iff_normalizedFactors_le_normalizedFactors: divisibility compared prime by prime"
  UniqueFactorizationMonoid.radical_dvd_self: "a first property of the definition UniqueFactorizationMonoid.radical: the product of the prime factors divides the element"
  UniqueFactorizationMonoid.radical_eq_of_associated: "the API of UniqueFactorizationMonoid.radical: the radical depends only on the class of the element up to associates"
  UniqueFactorizationMonoid.radical_mul: "the multiplicativity of UniqueFactorizationMonoid.radical on relatively prime elements, a computation rule"
  UniqueFactorizationMonoid.radical_mul_dvd: "the form of UniqueFactorizationMonoid.radical_mul without the hypothesis of relative primality, where only a divisibility holds"
  UniqueFactorizationMonoid.radical_mul_of_isUnit_left: "a special case of UniqueFactorizationMonoid.radical_eq_of_associated for a unit factor on the left"
  UniqueFactorizationMonoid.radical_of_prime: "the value of UniqueFactorizationMonoid.radical on a prime element, a computation rule"
  UniqueFactorizationMonoid.radical_pow: "the API of UniqueFactorizationMonoid.radical: the radical does not change under a positive power"
  UniqueFactorizationMonoid.radical_pow_of_prime: "a special case of UniqueFactorizationMonoid.radical_pow combined with UniqueFactorizationMonoid.radical_of_prime"
  UniqueFactorizationMonoid.radical_prod: "the form of UniqueFactorizationMonoid.radical_mul for a finite product of pairwise relatively prime elements"
  UniqueFactorizationMonoid.radical_prod_dvd: "the form of UniqueFactorizationMonoid.radical_mul_dvd for a finite product"
families: []
requires: [V06.C06, V09.C01]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Multiplicity and the radical of an element

### Overview

The multiplicity of $a$ in $b$ is the largest $n$ such that $a^n$ divides $b$. For integers it is the exponent of a prime in a factorization, and it is the source of the $p$-adic valuation. The radical of $b$ is the product of the distinct prime factors of $b$, each taken once. For example, the multiplicity of $2$ in $72 = 2^3 \cdot 3^2$ is $3$, and the radical of $72$ is $6$.

The library defines multiplicity in an arbitrary monoid, where the largest $n$ need not exist. It then proves the usual rules for prime elements, and it connects multiplicity with the multiset of normalized factors in a unique factorization monoid. The same factorization gives the radical of an element and the Möbius function of a unique factorization monoid. This section is a guide to these modules. It uses the normalized factors of Section 5.

### The library around it

**Two versions of multiplicity.** The module `Mathlib.RingTheory.Multiplicity` defines `emultiplicity a b`, a value in `ℕ∞`. It is the supremum of the $n$ with $a^n \mid b$, and it is $\top$ when every power of $a$ divides $b$. For example, the multiplicity of $1$ in any element is $\top$, and so is the multiplicity of any element in $0$. The predicate `FiniteMultiplicity a b` says that some power of $a$ does not divide $b$, and `finiteMultiplicity_iff_emultiplicity_ne_top` says that this is the same as `emultiplicity a b ≠ ⊤`. The function `multiplicity a b` is a natural number. It equals `emultiplicity a b` when the multiplicity is finite, `FiniteMultiplicity.emultiplicity_eq_multiplicity`, and it is $0$ otherwise, `multiplicity_eq_zero_of_not_finiteMultiplicity`. Use `emultiplicity` for statements that must hold in all cases, and use `multiplicity` when the finiteness is known and natural number arithmetic is more convenient.

The basic tool is the characterization by divisibility:
$$a^k \mid b \iff k \le \operatorname{emult}(a, b),$$
which is `pow_dvd_iff_le_emultiplicity`. Its finite version is `FiniteMultiplicity.pow_dvd_iff_le_multiplicity`. To compute a multiplicity, show that $a^k$ divides $b$ and that $a^{k+1}$ does not: `emultiplicity_eq_coe` states this as an equivalence, and `multiplicity_eq_of_dvd_of_not_dvd` gives the result for `multiplicity`. The value is positive exactly when $a \mid b$, `dvd_iff_multiplicity_pos`, and it is zero exactly when $a \nmid b$, `multiplicity_eq_zero`. Multiplicity cannot decrease under a monoid homomorphism, `le_emultiplicity_map`, and it is unchanged under an isomorphism, `emultiplicity_map_eq`.

**Finiteness.** In a monoid with zero where divisibility is well founded, `WfDvdMonoid`, the multiplicity of a non-unit in a nonzero element is finite, `FiniteMultiplicity.of_not_isUnit`, and in particular for a prime, `FiniteMultiplicity.of_prime_left`. For the integers the condition is explicit, `Int.finiteMultiplicity_iff`: the multiplicity of $a$ in $b$ is finite exactly when $|a| \neq 1$ and $b \neq 0$. The module `Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity` also proves `WfDvdMonoid.max_power_factor`: a nonzero $a_0$ and an irreducible $x$ give a decomposition $a_0 = x^n a$ with $x \nmid a$.

**Rules for a prime.** Let $p$ be prime in a cancellative commutative monoid with zero. Then multiplicity is additive on products:
$$\operatorname{emult}(p, a b) = \operatorname{emult}(p, a) + \operatorname{emult}(p, b),$$
which is `emultiplicity_mul`. The version `multiplicity_mul` needs the finiteness of the multiplicity in $a b$ as a hypothesis. Consequences are `emultiplicity_pow` and `multiplicity_pow`, $\operatorname{emult}(p, a^k) = k \operatorname{emult}(p, a)$, and `multiplicity_pow_self_of_prime`. For an irreducible element the multiplicity in itself is $1$, `Irreducible.multiplicity_self`. In a ring there is also a rule for sums. If the multiplicities of $p$ in $a$ and in $b$ differ, then
$$\operatorname{emult}(p, a + b) = \min(\operatorname{emult}(p, a), \operatorname{emult}(p, b)),$$
which is `emultiplicity_add_eq_min`. This rule does not need $p$ to be prime. The one-sided versions are `emultiplicity_add_of_gt` and `emultiplicity_sub_of_gt`. These are the rules of a valuation, and the $p$-adic valuations of the integers and of the rational numbers are built from them.

**Multiplicity and factorization.** In a unique factorization monoid with a normalization, the multiplicity of an irreducible $a$ in $b \neq 0$ is the number of times that the normalized form of $a$ occurs in the normalized factors of $b$:
$$\operatorname{emult}(a, b) = \operatorname{count}(\operatorname{normalize} a, \operatorname{normalizedFactors} b),$$
which is `UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors`. The version for `multiplicity` is `UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors`, and `UniqueFactorizationMonoid.le_emultiplicity_iff_replicate_le_normalizedFactors` compares a lower bound for the multiplicity with a sub-multiset of the factors. Divisibility is then a comparison of multiplicities at each prime:
$$a \mid b \iff \operatorname{mult}(p, a) \le \operatorname{mult}(p, b) \text{ for every prime } p,$$
for $a, b \neq 0$, which is `UniqueFactorizationMonoid.dvd_iff_multiplicity_le`. For natural numbers and integers the two notions agree through the cast: `Int.natCast_multiplicity` and `Int.multiplicity_natAbs`.

*Proof idea.* Write $b = u \, q_1 \cdots q_m$ with $u$ a unit and the $q_i$ normalized irreducible. An irreducible element of a unique factorization monoid is prime, so $a^k \mid b$ holds exactly when $a^k$ divides the product of the $q_i$ associated to $a$, by uniqueness of the factorization. So the largest such $k$ is the number of $q_i$ equal to the normalized form of $a$. For the second statement, uniqueness of the factorization gives $a \mid b$ if and only if the multiset of normalized factors of $a$ is contained in that of $b$ (Section 5, `UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors`). Containment of multisets is the comparison of the counts of each prime, and by the first statement each count is a multiplicity. $\square$

**Corollary (Associated elements).** Let $a, b \ne 0$ in a unique factorization monoid. Then $a$ and $b$ are associated if and only if $\operatorname{mult}(p, a) = \operatorname{mult}(p, b)$ for every prime $p$.

*Proof.* Associated elements divide each other. By the comparison of multiplicities above, $a \mid b$ and $b \mid a$ hold together exactly when the multiplicities agree at each prime. $\square$

In the library this is `UniqueFactorizationMonoid.associated_iff_multiplicity_eq`. It is the form of the fundamental theorem of arithmetic that a proof uses to show that two elements are equal up to a unit.

**The Möbius function.** The module `Mathlib.RingTheory.UniqueFactorizationDomain.Moebius` defines `UniqueFactorizationMonoid.moebius`, a function to $\mathbb{Z}$ on any unique factorization monoid. It is $0$ on elements that are not squarefree, `UniqueFactorizationMonoid.moebius_of_not_squarefree`, and on a squarefree $a$ it is $(-1)^k$ where $k$ is the number of prime factors, `Squarefree.moebius_eq`. It is multiplicative on relatively prime elements, `IsRelPrime.moebius_mul`, it takes the same value on associated elements, `Associated.moebius_eq`, and it is $-1$ on an irreducible element, `Irreducible.moebius_eq`. On the natural numbers it is the Möbius function of number theory, `Nat.moebius_eq`.

**The radical.** The module `Mathlib.RingTheory.Radical.Basic` defines `UniqueFactorizationMonoid.primeFactors a`, the finite set of normalized prime factors of $a$, and `UniqueFactorizationMonoid.radical a`, their product. The radical divides the element, `UniqueFactorizationMonoid.radical_dvd_self`, it is squarefree, `UniqueFactorizationMonoid.squarefree_radical`, and it has the same prime factors, `UniqueFactorizationMonoid.primeFactors_radical`. It does not change under powers, `UniqueFactorizationMonoid.radical_pow`, and it is multiplicative on relatively prime elements, `UniqueFactorizationMonoid.radical_mul`. The main property connects the radical with the radical of an ideal in Chapter 1: for $a \neq 0$,
$$(\exists n,\ a \mid b^n) \iff \operatorname{rad}(a) \mid b,$$
which is `UniqueFactorizationMonoid.exists_dvd_pow_iff_radical_dvd`. Hence the ideal $(\operatorname{rad} a)$ is the radical of the ideal $(a)$ in a principal ideal domain. In a Euclidean domain the quotient $a / \operatorname{rad}(a)$ has a name, `EuclideanDomain.divRadical`, with `EuclideanDomain.radical_mul_divRadical`. This quotient is used in the theorem of Mason and Stothers for polynomials. The module `Mathlib.RingTheory.Radical.NatInt` gives the forms for $\mathbb{N}$ and $\mathbb{Z}$: `Nat.radical_eq_prod_primeFactors` writes the radical as the product over `Nat.primeFactors`, `Nat.dvd_radical_pow_self` says that $n \mid \operatorname{rad}(n)^n$, and `Int.radical_natAbs_eq_radical` reduces the integer case to the natural numbers.

**Definition (Radical of an element).** Let $M$ be a unique factorization monoid with a normalization. The radical of $a \in M$ is
$$\operatorname{rad}(a) = \prod_{p \in P(a)} p,$$
where $P(a)$ is the finite set of normalized prime factors of $a$. For $a \ne 0$ it is the largest squarefree divisor of $a$ up to associates, and $\operatorname{rad}(0) = \operatorname{rad}(u) = 1$ for a unit $u$. In the library this is `UniqueFactorizationMonoid.radical`. Its value depends on the normalization, as the next part shows.

**Rules for the radical.** The next statements compute the radical in practice. Each one follows from the set $P(a)$ of normalized prime factors of $a$. Write $\operatorname{rad}$ for `UniqueFactorizationMonoid.radical`.

**Proposition.** For every $a$, $\operatorname{rad}(a) \mid a$.

*Proof.* If $a = 0$, then $\operatorname{rad}(a) = 1$, and $1$ divides $a$. If $a \neq 0$, the elements of $P(a)$ are pairwise non-associated primes, and each one divides $a$. So the multiplicity of each prime in $\operatorname{rad}(a)$ is at most $1$, and it is $0$ for a prime that does not divide $a$. By `UniqueFactorizationMonoid.dvd_iff_multiplicity_le`, the product divides $a$. $\square$

- `UniqueFactorizationMonoid.radical_dvd_self`: the radical of `a` divides `a`, with no hypothesis on `a`.

**Proposition.** If $a$ and $b$ are associated, then $\operatorname{rad}(a) = \operatorname{rad}(b)$. In particular $\operatorname{rad}(u a) = \operatorname{rad}(a)$ for a unit $u$.

*Proof.* Associated elements have the same normalized factors, so $P(a) = P(b)$, and the two products are equal. For a unit $u$, the element $u a$ is associated to $a$. $\square$

- `UniqueFactorizationMonoid.radical_eq_of_associated`: `Associated a b` gives `radical a = radical b`.
- `UniqueFactorizationMonoid.radical_mul_of_isUnit_left`: for `IsUnit u`, `radical (u * a) = radical a`.

**Proposition.** Let $p$ be prime and $n \ge 1$. Then $\operatorname{rad}(p^n) = \operatorname{rad}(p) = \operatorname{normalize}(p)$. For every $a$ and every $n \ge 1$, $\operatorname{rad}(a^n) = \operatorname{rad}(a)$.

*Proof.* A prime divides $a^n$ exactly when it divides $a$. So $a^n$ and $a$ have the same normalized prime factors for $n \ge 1$, and $P(a^n) = P(a)$. The only normalized prime factor of $p$ is $\operatorname{normalize}(p)$. So $P(p) = \{\operatorname{normalize}(p)\}$, and the product of this set is $\operatorname{normalize}(p)$. $\square$

- `UniqueFactorizationMonoid.radical_of_prime`: for `Prime a`, `radical a = normalize a`.
- `UniqueFactorizationMonoid.radical_pow_of_prime`: for `Prime a` and `n ≠ 0`, `radical (a ^ n) = normalize a`.
- `UniqueFactorizationMonoid.radical_pow`: for `n ≠ 0`, `radical (a ^ n) = radical a`.

**Proposition.** For all $a$ and $b$, $\operatorname{rad}(ab) \mid \operatorname{rad}(a) \operatorname{rad}(b)$. If $a$ and $b$ are relatively prime, then $\operatorname{rad}(ab) = \operatorname{rad}(a) \operatorname{rad}(b)$. For a finite family $(f_i)_{i \in s}$, $\operatorname{rad}(\prod_i f_i) \mid \prod_i \operatorname{rad}(f_i)$, with equality when the $f_i$ are pairwise relatively prime.

*Proof.* If $ab = 0$, the left side is $1$ and the divisibility holds. If $a$ and $b$ are also relatively prime, then one of them is $0$ and the other is a unit, so both sides are $1$. Now let $ab \neq 0$. A prime divides $ab$ exactly when it divides $a$ or $b$, so $P(ab) = P(a) \cup P(b)$. Each prime of the union occurs once in $\operatorname{rad}(ab)$ and at least once in $\operatorname{rad}(a) \operatorname{rad}(b)$, and this gives the divisibility. If $a$ and $b$ are relatively prime, no prime divides both, so the union is disjoint and the two products are equal. The statements for a finite family follow by induction on the size of $s$. $\square$

- `UniqueFactorizationMonoid.radical_mul_dvd`: `radical (a * b)` divides `radical a * radical b`, with no hypothesis.
- `UniqueFactorizationMonoid.radical_mul`: for `IsRelPrime a b`, `radical (a * b) = radical a * radical b`.
- `UniqueFactorizationMonoid.radical_prod_dvd`: the radical of a product over a `Finset` divides the product of the radicals.
- `UniqueFactorizationMonoid.radical_prod`: if the family is pairwise `IsRelPrime` on the `Finset`, the radical of the product is the product of the radicals.

#### Common errors

1. The multiplicity of $1$ in any element and of any element in $0$ is infinite. So `multiplicity 1 b` and `multiplicity a 0` are $0$, by the convention for the infinite case, and not the values that an informal argument expects. Prove `FiniteMultiplicity` first, or work with `emultiplicity`.
2. The additivity `multiplicity_mul` has the hypothesis `FiniteMultiplicity p (a * b)`. Without it, the equation can fail: for $a = 0$ and $b = p$ the left side is $0$, by the convention for the infinite case, and the right side is $0 + 1 = 1$. The `emultiplicity` version needs no such hypothesis.
3. The radical and the prime factors depend on a `NormalizationMonoid` instance. In $\mathbb{Z}$ the radical of $-12$ is $6$, not $-6$, because the factors are normalized to be positive.

### Exercises

1. (A) Compute `emultiplicity 3 162` and `UniqueFactorizationMonoid.radical 162` in $\mathbb{N}$, and state the lemmas of this section that justify each step.
2. (A) Prove from `pow_dvd_iff_le_emultiplicity` that $\operatorname{emult}(a, b) \le \operatorname{emult}(a, b c)$ for all $a, b, c$ in a commutative monoid.
3. (B) Let $p$ be a prime number and $n \ge 1$. Prove that the multiplicity of $p$ in $n!$ is $\sum_{k \ge 1} \lfloor n / p^k \rfloor$, using `emultiplicity_mul` and induction on $n$.
4. (B) Use `emultiplicity_mul` and `emultiplicity_pow` to prove that $\sqrt{2}$ is irrational: in an equation $a^2 = 2 b^2$ with $a, b \neq 0$, compare the multiplicities of $2$ on the two sides.
5. (B) Prove that an element $a \neq 0$ of a unique factorization monoid is squarefree exactly when it is associated to its radical.
6. (C) Let $K$ be a field and $f \in K[X]$ nonzero. Describe `UniqueFactorizationMonoid.radical f` in terms of the roots of $f$ in an algebraic closure when $K$ has characteristic $0$, and prove that $f$ divides $\operatorname{rad}(f)^{\deg f}$.

### Reference

<?reference?>
