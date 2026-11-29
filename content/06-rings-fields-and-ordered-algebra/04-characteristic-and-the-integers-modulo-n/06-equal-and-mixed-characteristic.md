---
title: Equal and mixed characteristic
kind: theory
modules:
  - Mathlib.Algebra.CharP.MixedCharZero
  - Mathlib.Algebra.CharP.Algebra
  - Mathlib.Algebra.CharP.LinearMaps
explains:
  E3: [MixedCharZero, split_equalCharZero_mixedCharZero]
  E2: [split_by_characteristic_domain, split_by_characteristic_localRing, charP_of_injective_algebraMap, Module.charP_end]
  E1: auto
lower:
  split_by_characteristic_domain: "the form of split_by_characteristic for a domain, with CharP.char_is_prime_or_zero in the first case"
  split_by_characteristic_localRing: "the form of split_by_characteristic for a local ring, with charP_zero_or_prime_power in the first case"
  charP_of_injective_algebraMap: "a transfer lemma of the class CharP along an injective algebraMap, the algebra form of charP_of_injective_ringHom"
  Module.charP_end: "a transfer lemma of the class CharP to the ring of linear maps, one of the constructions of Section 4"
families: []
requires: [V06.C01, V06.C02, V06.C03, V02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Equal and mixed characteristic

### Overview

The rings $\mathbb{Z}$, $\mathbb{Q}$ and $\mathbb{Q}[X]$ all have characteristic $0$, but they behave differently modulo their ideals. Each nonzero quotient of $\mathbb{Q}[X]$ still has characteristic $0$, while $\mathbb{Z}$ has the quotient $\mathbb{Z}/p$ of characteristic $p$. This difference is the first step of many proofs in commutative algebra and number theory. A proof often treats three cases separately: rings of characteristic $p > 0$, rings that contain $\mathbb{Q}$, and rings of characteristic $0$ with a quotient of characteristic $p$.

This section defines the third case, the rings of mixed characteristic $(0, p)$. Its main theorem says that the three cases cover all commutative rings. The key step is a characterization of the second case: a commutative ring is a $\mathbb{Q}$-algebra exactly when each of its nonzero quotients has characteristic $0$. The section ends with two transfer results for the characteristic, which Section 4 lists among the constructions: an injective algebra map keeps the characteristic, and so does the passage to the ring of linear maps of a faithful module.

The section uses the characteristic of Section 1, the quotient rings and maximal ideals of Chapter 2 and the fields of Chapter 3. All rings are commutative, and "the characteristic of $R$" is the natural number $\operatorname{char} R$ with $n \cdot 1 = 0 \iff \operatorname{char} R \mid n$.

### Definitions

**Definition (Mixed characteristic).** Let $R$ be a commutative ring and $p$ a natural number. The ring $R$ has mixed characteristic $(0, p)$ if $\operatorname{char} R = 0$ and there is an ideal $I \neq R$ with $\operatorname{char}(R/I) = p$. A ring of characteristic $0$ has equal characteristic zero if $\operatorname{char}(R/I) = 0$ for each ideal $I \neq R$.

The name describes a pair of characteristics: the ring has characteristic $0$, and a residue ring has characteristic $p$. The typical example is a ring of integers of number theory, such as $\mathbb{Z}$ or the $p$-adic integers, with its residue field $\mathbb{Z}/p$. The value $p = 0$ is allowed by the definition but it is not interesting: a nonzero ring of characteristic $0$ has the quotient $R/0 = R$ of characteristic $0$. The first properties are the following.

1. If $R$ has mixed characteristic $(0, p)$, then $p \neq 1$, since $R/I$ is not the zero ring.
2. If $R$ has mixed characteristic $(0, p)$ with $p > 0$, then $R$ has mixed characteristic $(0, q)$ for a prime $q$ that divides $p$.
3. If $p$ is prime, the ideal $I$ of the definition can be chosen maximal.

*Proof of 2 and 3.* Let $I \neq R$ with $\operatorname{char}(R/I) = p > 0$. Choose a maximal ideal $M \supseteq I$, by Chapter 2, Section 3. Then $R/M$ is a field, so its characteristic $q$ is $0$ or a prime, by Section 1. The map $R/I \to R/M$ is a ring homomorphism, so $p \cdot 1 = 0$ in $R/M$, and $q \mid p$. Since $p > 0$, $q \neq 0$, so $q$ is a prime that divides $p$. If $p$ is prime, then $q = p$, and $M$ is a maximal ideal with $\operatorname{char}(R/M) = p$. $\square$

::: mathlib
`MixedCharZero` · `Mathlib.Algebra.CharP.MixedCharZero`

`MixedCharZero R p` is a class with two fields: `MixedCharZero.toCharZero` gives `CharZero R`, and `MixedCharZero.charP_quotient` gives an ideal `I ≠ ⊤` with `CharP (R ⧸ I) p`. Property 2 is `MixedCharZero.reduce_to_p_prime` and property 3 is `MixedCharZero.reduce_to_maximal_ideal`. Mathlib has no class for equal characteristic zero, and states it as `∀ I : Ideal R, I ≠ ⊤ → CharZero (R ⧸ I)`.

<?decl MixedCharZero?>
:::

### Theorems and proofs

#### Equal characteristic zero

**Theorem (Equal characteristic zero).** Let $R$ be a commutative ring. Then $R$ is a $\mathbb{Q}$-algebra, that is, there is a ring homomorphism $\mathbb{Q} \to R$, exactly when $\operatorname{char}(R/I) = 0$ for each ideal $I \neq R$.

*Proof.* First let $\phi : \mathbb{Q} \to R$ be a ring homomorphism, and let $I \neq R$. The composition $\mathbb{Q} \to R \to R/I$ is a ring homomorphism to a nonzero ring. Its kernel is an ideal of the field $\mathbb{Q}$ that does not contain $1$, so it is $0$. So $n \cdot 1 \neq 0$ in $R/I$ for each $n \geq 1$, and $\operatorname{char}(R/I) = 0$.

Conversely, let each proper quotient have characteristic $0$, and let $n \geq 1$. Suppose that $n \cdot 1$ is not a unit of $R$. Then the ideal $I = (n \cdot 1)$ is not $R$, and $n \cdot 1 = 0$ in $R/I$, so $\operatorname{char}(R/I) \neq 0$. This contradicts the hypothesis. So $n \cdot 1$ is a unit for each $n \geq 1$, and also for each integer $n \neq 0$, since $(-n) \cdot 1 = -(n \cdot 1)$. Define $\phi(a/b) = (a \cdot 1)(b \cdot 1)^{-1}$ for $a, b \in \mathbb{Z}$ with $b \neq 0$. It is well defined: if $a/b = c/d$, then $ad = bc$, so $(a \cdot 1)(d \cdot 1) = (b \cdot 1)(c \cdot 1)$, and multiplication by $(b \cdot 1)^{-1}(d \cdot 1)^{-1}$ gives $\phi(a/b) = \phi(c/d)$. The rules $\phi(x + y) = \phi(x) + \phi(y)$ and $\phi(xy) = \phi(x)\phi(y)$ follow from the rules for the sum and the product of fractions, because $R$ is commutative. Last, $\phi(1) = 1$. $\square$

::: mathlib
`EqualCharZero.nonempty_algebraRat_iff` · `Mathlib.Algebra.CharP.MixedCharZero`

The statement is `Nonempty (Algebra ℚ R) ↔ ∀ I : Ideal R, I ≠ ⊤ → CharZero (R ⧸ I)`. The structure of a $\mathbb{Q}$-algebra is data, so Mathlib states its existence with `Nonempty`.

<?decl EqualCharZero.nonempty_algebraRat_iff?>
:::

#### The split into three cases

**Theorem (Equal or mixed characteristic).** Let $R$ be a commutative ring of characteristic $0$. Then $R$ is a $\mathbb{Q}$-algebra, or $R$ has mixed characteristic $(0, p)$ for a prime $p$. The two cases exclude each other.

*Proof.* Suppose that $R$ is not a $\mathbb{Q}$-algebra. By the theorem on equal characteristic zero, there is an ideal $I \neq R$ with $q = \operatorname{char}(R/I) \neq 0$. Since $\operatorname{char} R = 0$, the ring $R$ has mixed characteristic $(0, q)$ with $q > 0$. By property 2 of the definition, it has mixed characteristic $(0, p)$ for a prime $p$. For the second claim, let $R$ be a $\mathbb{Q}$-algebra. By the same theorem each proper quotient has characteristic $0$, so no proper quotient has characteristic $p > 0$. $\square$

The hypothesis $\operatorname{char} R = 0$ is needed. The ring $\mathbb{Z}/4$ is not a $\mathbb{Q}$-algebra, since $2$ is not a unit, and it does not have mixed characteristic, since its characteristic is $4$.

::: mathlib
`split_equalCharZero_mixedCharZero` · `Mathlib.Algebra.CharP.MixedCharZero`

Mathlib states the theorem as a rule of proof by cases. With `[CharZero R]`, to prove a proposition `P` it suffices to prove `P` from an instance `Algebra ℚ R`, and to prove `P` from `MixedCharZero R p` for each prime `p`. The exclusion is `EqualCharZero.iff_not_mixedCharZero`, and `isEmpty_algebraRat_iff_mixedCharZero` combines the two claims.

<?decl split_equalCharZero_mixedCharZero?>
:::

**Corollary (Three cases).** Let $R$ be a commutative ring. Then $\operatorname{char} R = p \neq 0$, or $R$ is a $\mathbb{Q}$-algebra, or $R$ has mixed characteristic $(0, p)$ for a prime $p$. If $R$ is a domain, then the $p$ of the first case is a prime. If $R$ is a local ring, then it is a prime power.

*Proof.* If $\operatorname{char} R \neq 0$, the first case holds. Otherwise the theorem applies. For a domain, the characteristic is $0$ or a prime, by `CharP.char_is_prime_or_zero` of Section 1. For a local ring, it is $0$ or a prime power, by `charP_zero_or_prime_power` of Section 4. $\square$

The general case is `split_by_characteristic` of Section 4. The two special cases have their own names.

::: mathlib
`split_by_characteristic_domain` · `Mathlib.Algebra.CharP.MixedCharZero`

The hypothesis is `[IsDomain R]`, and the first case asks for `Nat.Prime p` and `CharP R p`.

<?decl split_by_characteristic_domain?>
:::

::: mathlib
`split_by_characteristic_localRing` · `Mathlib.Algebra.CharP.MixedCharZero`

The hypothesis is `[IsLocalRing R]`, and the first case asks for `IsPrimePow p` and `CharP R p`.

<?decl split_by_characteristic_localRing?>
:::

#### Two transfer results

**Proposition (Injective algebra maps).** Let $A$ be an $R$-algebra whose structure map $R \to A$ is injective. Then $\operatorname{char} A = \operatorname{char} R$.

*Proof.* Let $f : R \to A$ be the structure map and $n \in \mathbb{N}$. Then $n \cdot 1_A = f(n \cdot 1_R)$, since $f$ is a ring homomorphism. Since $f$ is injective, $n \cdot 1_A = 0$ exactly when $n \cdot 1_R = 0$. So the two characteristics divide the same natural numbers, and they are equal. $\square$

::: mathlib
`charP_of_injective_algebraMap` · `Mathlib.Algebra.CharP.Algebra`

The statement takes `Function.Injective (algebraMap R A)` and `[CharP R p]` and gives `CharP A p`. The form for a ring homomorphism is `charP_of_injective_ringHom`.

<?decl charP_of_injective_algebraMap?>
:::

**Proposition (Linear maps).** Let $R$ be a commutative ring of characteristic $p$ and $M$ an $R$-module. Suppose that some $x \in M$ has zero annihilator: $rx = 0$ only for $r = 0$. Then the ring $\operatorname{End}_R(M)$ of $R$-linear maps $M \to M$ has characteristic $p$.

*Proof.* The element $n \cdot 1$ of $\operatorname{End}_R(M)$ is the map $m \mapsto (n \cdot 1_R) m$. If $p \mid n$, then $n \cdot 1_R = 0$, so this map is $0$. Conversely, if the map is $0$, then $(n \cdot 1_R) x = 0$, so $n \cdot 1_R = 0$ by the hypothesis on $x$, and $p \mid n$. $\square$

::: mathlib
`Module.charP_end` · `Mathlib.Algebra.CharP.LinearMaps`

The hypothesis on $x$ is `∃ x, Ideal.torsionOf R M x = ⊥`, where `Ideal.torsionOf R M x` is the annihilator of $x$. The ring is `M →ₗ[R] M`.

<?decl Module.charP_end?>
:::

### Examples

**Example (The integers).** The ring $\mathbb{Z}$ has characteristic $0$. For each prime $p$, the ideal $p\mathbb{Z}$ is proper and $\mathbb{Z}/p\mathbb{Z}$ has characteristic $p$. So $\mathbb{Z}$ has mixed characteristic $(0, p)$ for every prime $p$. It is not a $\mathbb{Q}$-algebra, in agreement with the theorem: $2$ is not a unit of $\mathbb{Z}$. The same holds for the polynomial ring $\mathbb{Z}[X]$, with the ideals $(p)$ and the quotients $(\mathbb{Z}/p)[X]$.

**Example (The rationals and their algebras).** The field $\mathbb{Q}$ has only one proper ideal, $0$, and $\mathbb{Q}/0 = \mathbb{Q}$ has characteristic $0$. So $\mathbb{Q}$ has equal characteristic zero. Each $\mathbb{Q}$-algebra, such as $\mathbb{Q}[X]$, $\mathbb{R}$ or $\mathbb{C}[X, Y]$, has equal characteristic zero by the theorem. For example, $\mathbb{Q}[X]/(X^2)$ is a nonzero quotient of $\mathbb{Q}[X]$, and it contains $\mathbb{Q}$, so its characteristic is $0$.

**Example (A local ring).** Let $p$ be a prime and let $\mathbb{Z}_{(p)} = \{a/b \in \mathbb{Q} : p \nmid b\}$. It is a subring of $\mathbb{Q}$, so its characteristic is $0$. The ideal $p\mathbb{Z}_{(p)}$ is proper, and the quotient is $\mathbb{Z}/p$: the map $a/b \mapsto a b^{-1} \bmod p$ is onto with this kernel. So $\mathbb{Z}_{(p)}$ has mixed characteristic $(0, p)$. It does not have mixed characteristic $(0, q)$ for a prime $q \neq p$. Indeed, $q$ is a unit of $\mathbb{Z}_{(p)}$, so a quotient in which $q \cdot 1 = 0$ is the zero ring. This agrees with the corollary for local rings, in its third case.

**Example (A product).** Let $R = \mathbb{Q} \times \mathbb{Z}$. Its characteristic is $0$. It is not a $\mathbb{Q}$-algebra, since $(1, 2)$ is not a unit. The ideal $\mathbb{Q} \times 3\mathbb{Z}$ is proper and the quotient is $\mathbb{Z}/3$, so $R$ has mixed characteristic $(0, 3)$, as the theorem predicts.

**Counterexample (A module with torsion).** Let $R = \mathbb{Z}$ and $M = \mathbb{Z}/2$. Each element $x$ of $M$ has $2x = 0$, so no element has zero annihilator. The ring $\operatorname{End}_{\mathbb{Z}}(M)$ has two elements, $0$ and the identity, so it is $\mathbb{Z}/2$ and has characteristic $2$, not $0$. So the hypothesis on $x$ in the proposition on linear maps is needed.

### The library around it

- `EqualCharZero.iff_not_mixedCharZero`: for a ring of characteristic $0$, equal characteristic zero holds exactly when no mixed characteristic $(0, p)$ with $p > 0$ holds.
- `isEmpty_algebraRat_iff_mixedCharZero`: a ring of characteristic $0$ is not a $\mathbb{Q}$-algebra exactly when it has mixed characteristic $(0, p)$ for some $p > 0$.
- `MixedCharZero.reduce_to_p_prime`: a statement for all $p > 0$ follows from the statement for the primes.
- `MixedCharZero.reduce_to_maximal_ideal`: for a prime $p$, the ideal can be maximal.
- `algebraRat.charZero`: a nonzero $\mathbb{Q}$-algebra has characteristic $0$.
- `split_by_characteristic`: the three cases for a general commutative ring, in Section 4.
- `charP_of_injective_ringHom`: the form of the transfer for an injective ring homomorphism.

### Exercises

1. (A) Show that $\mathbb{Z}[i] = \{a + bi : a, b \in \mathbb{Z}\}$ has mixed characteristic $(0, p)$ for each prime $p$.
2. (A) Show that $\mathbb{Z}[1/2] = \{a/2^k : a \in \mathbb{Z}, k \geq 0\}$ has mixed characteristic $(0, 3)$ but not $(0, 2)$.
3. (A) Let $K$ be a field of characteristic $0$. Show that $K[X]$ has equal characteristic zero.
4. (B) Let $S$ be a set of primes and let $R_S$ be the subring of $\mathbb{Q}$ of the fractions $a/b$ whose denominator $b$ has only prime factors in $S$. For which primes $q$ does $R_S$ have mixed characteristic $(0, q)$? When is $R_S$ a $\mathbb{Q}$-algebra?
5. (B) Prove that a ring $R$ with mixed characteristic $(0, p)$ for a prime $p$ has a maximal ideal $M$ with $p \in M$, and that $p$ is not a unit of $R$.
6. (B) Let $K$ be a field of characteristic $p$ and $V$ a nonzero vector space over $K$. Show that the ring of linear maps $V \to V$ has characteristic $p$.
7. (C) Let $R$ be a domain that is not a $\mathbb{Q}$-algebra and has characteristic $0$. Prove that the set of primes $p$ such that $R$ has mixed characteristic $(0, p)$ is not empty, and give an example where it has exactly one element.

### Notes and history

The words equal characteristic and mixed characteristic come from the theory of complete local rings, where the structure theorems of Cohen treat the two cases differently. A complete local ring of equal characteristic contains a field, while a typical complete local ring of mixed characteristic is the ring of $p$-adic integers $\mathbb{Z}_p$ or a ring of power series over it. Many proofs in commutative algebra first reduce to a local ring and then treat the three cases of the corollary one by one.

### Reference

<?reference?>
