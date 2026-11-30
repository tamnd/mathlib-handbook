---
title: Abundant numbers and the ADE inequality
kind: theory
modules:
  - Mathlib.NumberTheory.FactorisationProperties
  - Mathlib.NumberTheory.ADEInequality
explains:
  E3: [Nat.Abundant, ADEInequality.classification]
  E2: [Nat.Deficient, Nat.Pseudoperfect, Nat.Weird, Nat.Prime.deficient, Nat.infinite_deficient, ADEInequality.E6, ADEInequality.E7, ADEInequality.E8]
  E1: auto
lower:
  Nat.Deficient: "the complement of Nat.Abundant and Nat.Perfect among the positive numbers, by Nat.deficient_or_perfect_or_abundant"
  Nat.Pseudoperfect: "an auxiliary predicate of the module, used only to define Nat.Weird"
  Nat.Weird: "a curiosity defined from Nat.Abundant and Nat.Pseudoperfect, with the single example Nat.weird_seventy"
  Nat.Prime.deficient: "the case m = 1 of Nat.Prime.deficient_pow"
  Nat.infinite_deficient: "a direct corollary of Nat.Prime.deficient and the infinitude of primes"
  ADEInequality.E6: "one of the three exceptional solutions in ADEInequality.classification"
  ADEInequality.E7: "one of the three exceptional solutions in ADEInequality.classification"
  ADEInequality.E8: "one of the three exceptional solutions in ADEInequality.classification"
families: []
requires: [V02.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Abundant numbers and the ADE inequality

### Overview

Section 2 defined the perfect numbers: the $n > 0$ with $s(n) = n$, where $s(n)$ is the sum of the proper divisors of $n$. Perfect numbers are rare. Most numbers have $s(n) < n$, and the others have $s(n) > n$. This section names the two cases and proves their first properties. A deficient number has $s(n) < n$, and an abundant number has $s(n) > n$. The key fact is that abundance passes to multiples: a multiple of an abundant number is abundant. The tool is the abundancy index $\sigma(n)/n$, which grows along divisibility.

The second half of the section treats a different comparison with the same flavour: a sum of three unit fractions against $1$. The inequality $\frac1p + \frac1q + \frac1r > 1$ has two infinite families of solutions and exactly three more. The proof is an elementary case analysis. The answer is the list of the simply laced Dynkin diagrams $A_n$, $D_n$, $E_6$, $E_7$ and $E_8$, so the result is the arithmetic core of several classifications in algebra and geometry. Section 3 of this chapter gives the Mathlib API of both modules. This section gives the proofs.

### Definitions

Throughout, $\sigma(n) = \sum_{d \mid n} d$ is the sum of all divisors of $n$, and $s(n) = \sigma(n) - n$ is the sum of the proper divisors.

**Definition (Abundant number).** A natural number $n$ is abundant if $s(n) > n$, that is, if $\sigma(n) > 2n$.

The definition places $n$ against the perfect numbers of Section 2: a perfect number is at the border $s(n) = n$, and an abundant number is past it. The number $0$ is not abundant, because $s(0) = 0$ in Mathlib. Two first properties follow from the definition. A prime $p$ is not abundant, since $s(p) = 1 < p$. A number $n > 0$ is abundant if and only if its abundancy index $\sigma(n)/n$ is greater than $2$. The theorem on multiples below adds the main property: abundance passes to multiples.

::: mathlib
`Nat.Abundant` · `Mathlib.NumberTheory.FactorisationProperties`

The predicate `n < ∑ i ∈ properDivisors n, i`. The form with all divisors is `Nat.abundant_iff_sum_divisors`, and the form with the index is `Nat.abundant_iff_two_lt_abundancyIndex`, where `Nat.abundancyIndex n` is the rational number $\sigma(n)/n$. The predicate is decidable, so `decide` proves `Nat.abundant_twelve`.

<?decl Nat.Abundant?>
:::

**Definition (Deficient number).** A natural number $n$ is deficient if $s(n) < n$.

So a number $n > 0$ is deficient exactly when it is neither perfect nor abundant. The deficient numbers are the common case: each prime and each prime power is deficient.

**Definition (Pseudoperfect and weird numbers).** A number $n > 0$ is pseudoperfect if some set of proper divisors of $n$ has sum $n$. A number is weird if it is abundant and not pseudoperfect.

A perfect number is pseudoperfect: take all its proper divisors. An abundant number has more than enough proper divisors to reach $n$, so the natural question is whether some of them reach $n$ exactly. The weird numbers are the abundant numbers for which the answer is no.

**Definition (Admissible triples).** A multiset $\{p, q, r\}$ of positive integers is admissible if it is $\{1, q, r\}$ for some $q, r$, or $\{2, 2, r\}$ for some $r$, or one of the three exceptional triples
$$E_6 = \{2, 3, 3\}, \qquad E_7 = \{2, 3, 4\}, \qquad E_8 = \{2, 3, 5\}.$$

The triples are multisets, because the order of $p, q, r$ does not matter in the inequality, and a value can repeat. The families $\{1, q, r\}$ and $\{2, 2, r\}$ correspond to the Dynkin diagrams of types A and D, and the three exceptional triples to $E_6$, $E_7$ and $E_8$. A diagram of this kind is a tree with one branch point and three arms, and $p, q, r$ count the vertices on the arms, with the centre included.

### Theorems and proofs

**Lemma (The abundancy index).** For $n > 0$,
$$\frac{\sigma(n)}{n} = \sum_{e \mid n} \frac1e.$$

*Proof.* The map $d \mapsto n/d$ is a bijection of the set of divisors of $n$ onto itself. So $\sigma(n) = \sum_{d \mid n} d = \sum_{e \mid n} n/e$. Divide by $n$. $\square$

**Theorem (Multiples of abundant numbers).** If $m$ is abundant, $m \mid n$ and $n \neq 0$, then $n$ is abundant.

*Proof.* Since $m \mid n$, each divisor of $m$ is a divisor of $n$. By the lemma, $\sigma(m)/m = \sum_{e \mid m} 1/e \leq \sum_{e \mid n} 1/e = \sigma(n)/n$, because each term is positive. Since $m$ is abundant, $\sigma(m)/m > 2$. So $\sigma(n)/n > 2$, and $n$ is abundant. $\square$

So the abundant numbers are closed under multiples, and each multiple $12k$ with $k \geq 1$ is abundant. In Mathlib this is `Nat.Abundant.of_dvd`. The same argument shows that a proper divisor of a perfect number is deficient: Exercise 3.

**Proposition (Primes are deficient).** Each prime $p$ is deficient.

*Proof.* The only proper divisor of $p$ is $1$, so $s(p) = 1 < 2 \leq p$. $\square$

The same holds for prime powers: by the divisors of a prime power in Section 2, $s(p^m) = (p^m - 1)/(p - 1) \leq p^m - 1 < p^m$.

**Proposition (Infinitely many deficient numbers).** The set of deficient numbers is infinite.

*Proof.* For each $a$ there is a prime $p > a$ (Euclid, Volume 2, Chapter 2). It is deficient by the previous proposition. $\square$

**Theorem (The ADE inequality).** Let $p, q, r$ be positive integers. Then
$$\frac1p + \frac1q + \frac1r > 1$$
if and only if the multiset $\{p, q, r\}$ is admissible.

The idea of the proof is that a large value of the smallest number makes the sum small. So the smallest number is $1$ or $2$, then the middle number is small, and then the largest number is small.

*Proof.* First, each admissible triple satisfies the inequality. For $\{1, q, r\}$ the sum is $1 + \frac1q + \frac1r > 1$. For $\{2, 2, r\}$ it is $1 + \frac1r > 1$. For the exceptional triples,
$$\frac12 + \frac13 + \frac13 = \frac76, \qquad \frac12 + \frac13 + \frac14 = \frac{13}{12}, \qquad \frac12 + \frac13 + \frac15 = \frac{31}{30},$$
and each of these is greater than $1$.

Conversely, assume the inequality. The sum and the multiset do not depend on the order, so assume $p \leq q \leq r$. Then $\frac1r \leq \frac1q \leq \frac1p$.

Step 1: $p \leq 2$. If $p \geq 3$, then $q, r \geq 3$ too, and the sum is at most $\frac13 + \frac13 + \frac13 = 1$. This contradicts the inequality.

Step 2: the case $p = 1$. Then the multiset is $\{1, q, r\}$, which is admissible.

Step 3: the case $p = 2$. Then $q \geq 2$. If $q \geq 4$, then $r \geq 4$, and the sum is at most $\frac12 + \frac14 + \frac14 = 1$, a contradiction. So $q \in \{2, 3\}$. If $q = 2$, the multiset is $\{2, 2, r\}$, which is admissible.

Step 4: the case $p = 2$, $q = 3$. The inequality becomes $\frac1r > 1 - \frac12 - \frac13 = \frac16$, so $r < 6$. Since $r \geq q = 3$, $r \in \{3, 4, 5\}$, and the multiset is $E_6$, $E_7$ or $E_8$. $\square$

::: mathlib
`ADEInequality.classification` · `Mathlib.NumberTheory.ADEInequality`

The statement is `1 < sumInv {p, q, r} ↔ Admissible {p, q, r}` for `p q r : ℕ+`, where `ADEInequality.sumInv` sums the inverses of a `Multiset ℕ+` in `ℚ`. The direction from left to right is `ADEInequality.admissible_of_one_lt_sumInv`. Its proof sorts the multiset and uses the three bounds `ADEInequality.lt_three`, `ADEInequality.lt_four` and `ADEInequality.lt_six`, which are Steps 1, 3 and 4. The other direction is `ADEInequality.Admissible.one_lt_sumInv`.

<?decl ADEInequality.classification?>
:::

The hypothesis is a strict inequality. With equality there are more solutions, and the counterexample below lists them.

### Examples

**Example (An abundant number).** The proper divisors of $12$ are $1, 2, 3, 4, 6$, with sum $16 > 12$. So $12$ is abundant. By the theorem on multiples, $24$, $36$ and $60$ are abundant too. For $24$ the proper divisors are $1, 2, 3, 4, 6, 8, 12$, with sum $36 > 24$.

**Example (An odd abundant number).** Let $n = 945 = 3^3 \cdot 5 \cdot 7$. The function $\sigma$ is multiplicative (Chapter 2), so $\sigma(945) = \sigma(27)\sigma(5)\sigma(7) = 40 \cdot 6 \cdot 8 = 1920$. Since $1920 > 2 \cdot 945 = 1890$, the number $945$ is abundant. Each odd multiple of $945$ is an odd abundant number, by the theorem on multiples.

**Example (Deficient, pseudoperfect and weird).** The number $8$ is deficient: $1 + 2 + 4 = 7 < 8$. The number $12$ is pseudoperfect, since $2 + 4 + 6 = 12$. The number $70$ is weird. Its proper divisors are $1, 2, 5, 7, 10, 14, 35$, with sum $74 > 70$, so $70$ is abundant. A set of these divisors with sum $70$ leaves out a set with sum $74 - 70 = 4$. No set of these divisors has sum $4$, since the only divisors below $4$ are $1$ and $2$. So $70$ is not pseudoperfect.

**Example (The exceptional triples and the Platonic solids).** For an admissible triple, put $\frac1p + \frac1q + \frac1r - 1 = \frac2N$. For $E_6$, $E_7$ and $E_8$ the excesses are $\frac16$, $\frac1{12}$ and $\frac1{30}$, so $N = 12$, $24$ and $60$. These are the orders of the groups of rotations of the regular tetrahedron, octahedron and icosahedron. For $\{2, 2, r\}$ the excess is $\frac1r$, so $N = 2r$, the order of the dihedral group of a regular $r$-gon.

**Counterexample (The border case).** The triples $\{3, 3, 3\}$, $\{2, 4, 4\}$ and $\{2, 3, 6\}$ give the sum exactly $1$:
$$\frac13 + \frac13 + \frac13 = \frac12 + \frac14 + \frac14 = \frac12 + \frac13 + \frac16 = 1.$$
They are not admissible. So the theorem fails for the inequality $\geq 1$. The proof shows where: Steps 1, 3 and 4 use the strict inequality to exclude exactly these triples.

### The library around it

Section 3 of this chapter lists the API of both modules. The declarations of this section are these.

- `Nat.Deficient`: the predicate `∑ i ∈ properDivisors n, i < n`; `Nat.deficient_or_perfect_or_abundant` says that each `n ≠ 0` is deficient, abundant or perfect.
- `Nat.Pseudoperfect`: the predicate `0 < n ∧ ∃ s ⊆ properDivisors n, ∑ i ∈ s, i = n`; `Nat.Perfect.pseudoperfect` says that a perfect number satisfies it.
- `Nat.Weird`: the predicate `Abundant n ∧ ¬ Pseudoperfect n`; `Nat.weird_seventy` proves `Nat.Weird 70` with `decide`.
- `Nat.Prime.deficient`: `n.Prime → n.Deficient`; it is the case $m = 1$ of `Nat.Prime.deficient_pow`.
- `Nat.infinite_deficient`: the set `{n | n.Deficient}` is infinite; the proof takes a prime from `Nat.exists_infinite_primes`.
- `ADEInequality.E6`: the multiset `{2, 3, 3}` in `Multiset ℕ+`, defined as `ADEInequality.E' 3`.
- `ADEInequality.E7`: the multiset `{2, 3, 4}`, defined as `ADEInequality.E' 4`.
- `ADEInequality.E8`: the multiset `{2, 3, 5}`, defined as `ADEInequality.E' 5`.

The families are `ADEInequality.A'` and `ADEInequality.D'`, and `ADEInequality.Admissible` is the disjunction of the five cases. The value $0$ is a junk case in `Mathlib.NumberTheory.FactorisationProperties`: $0$ is neither abundant nor deficient nor perfect, so the trichotomy needs $n \neq 0$.

### Exercises

1. (A) Show that $18$, $20$ and $30$ are abundant, and that $16$ and $21$ are deficient.
2. (A) Check that $\frac12 + \frac13 + \frac17 < 1$, and explain with the theorem why $\{2, 3, 7\}$ is not admissible.
3. (B) Show that a proper divisor $d$ of a perfect number $n$ is deficient. Hint: compare $\sigma(d)/d$ with $\sigma(n)/n = 2$ as in the theorem on multiples, and show that the inequality is strict.
4. (B) Show that $2^k \cdot 3$ is abundant for $k \geq 2$, and that $2^k$ is deficient for each $k$.
5. (B) Show that each multiple of $6$ is pseudoperfect. Hint: if $6 \mid n$, then $n/2$, $n/3$ and $n/6$ are proper divisors of $n$.
6. (B) Find all multisets $\{p, q, r\}$ of positive integers with $\frac1p + \frac1q + \frac1r = 1$. Hint: follow the steps of the proof of the theorem.
7. (C) Show that $\frac1p + \frac1q + \frac1r < 1$ implies $\frac1p + \frac1q + \frac1r \leq \frac{41}{42}$, with equality only for $\{2, 3, 7\}$. Hint: sort the triple and follow the steps of the proof of the theorem.

### Notes and history

The abundant and deficient numbers come from the classical study of perfect numbers. The pseudoperfect numbers are also called semiperfect numbers. The name weird number is standard in the literature on divisor sums, and $70$ is the smallest one. It is an open question whether an odd weird number exists.

The ADE inequality appears in many classifications. The connected simply laced Dynkin diagrams, the finite subgroups of the rotation group $SO(3)$, the regular tilings of the sphere and the simple surface singularities are all indexed by the same list $A_n$, $D_n$, $E_6$, $E_7$, $E_8$. In each case the arithmetic step is the theorem of this section.

### Reference

<?reference?>
