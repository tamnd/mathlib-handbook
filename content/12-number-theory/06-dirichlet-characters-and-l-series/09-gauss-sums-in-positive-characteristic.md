---
title: Gauss sums in positive characteristic
kind: theory
modules:
  - Mathlib.NumberTheory.GaussSum
explains:
  E3: []
  E2: [MulChar.IsQuadratic.gaussSum_frob, Char.card_pow_card, FiniteField.two_pow_card]
  E1: auto
lower:
  MulChar.IsQuadratic.gaussSum_frob: "a step in the computation of the values of a quadratic character by Gauss sums, the key step of quadraticChar_odd_prime and of quadratic reciprocity"
  Char.card_pow_card: "a step of the Gauss sum proof of quadratic reciprocity, from gaussSum_sq and MulChar.IsQuadratic.gaussSum_frob, used for quadraticChar_card_card"
  FiniteField.two_pow_card: "the identity behind the second supplement to quadratic reciprocity for finite fields, quadraticChar_two and FiniteField.isSquare_two_iff"
families: []
requires: [V12.C03, V06.C04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Gauss sums in positive characteristic

### Overview

Section 1 defined the Gauss sum $g(\chi, \psi) = \sum_a \chi(a)\psi(a)$ of a multiplicative character $\chi$ and an additive character $\psi$ of a finite field $F$, and proved $g(\chi, \psi)^2 = \chi(-1)\lvert F \rvert$ for a nontrivial quadratic $\chi$ and a primitive $\psi$. In that section the values were complex numbers. This section takes the values in a field $F'$ of a prime characteristic $\ell$ different from the characteristic of $F$.

In characteristic $\ell$ the map $x \mapsto x^\ell$ is a ring homomorphism, the Frobenius map. Its action on a quadratic Gauss sum is a multiplication by $\chi(\ell)$. Together with the formula for $g^2$, this gives an identity in $F'$ that computes $\chi(\ell)$ from a power of $\chi(-1)\lvert F \rvert$. By Euler's criterion, which Chapter 3 proves for $\mathbb{Z}/q$ and which holds with the same proof in each finite field of odd order, this power is the quadratic character of $F'$ at $\chi(-1)\lvert F \rvert$. So the identity says that the quadratic character of $F$ at $\lvert F' \rvert$ equals the quadratic character of $F'$ at $\chi(-1)\lvert F \rvert$. For $F = \mathbb{Z}/p$ and $F' = \mathbb{Z}/q$ this is the law of quadratic reciprocity.

Mathlib proves quadratic reciprocity by this route. Chapter 3, Section 2 gives the elementary proof by the lemma of Gauss and states `quadraticChar_odd_prime`, which is the form for finite fields. This section proves the three steps of the Gauss sum route: the Frobenius identity, the identity in $F'$, and the special case of the prime $2$, where an $8$-th root of unity replaces the Gauss sum.

### Definitions

The objects are those of Section 1. Let $R$ be a finite commutative ring and $R'$ a commutative ring. A multiplicative character is $\chi : R \to R'$, an additive character is $\psi : R \to R'$ with $\psi(a + b) = \psi(a)\psi(b)$, and the Gauss sum is $g(\chi, \psi) = \sum_{a \in R}\chi(a)\psi(a)$.

**Definition (Primitive additive character with values in positive characteristic).** Let $F$ be a finite field of characteristic $p$ and $F'$ a field of characteristic $\ell \ne p$. A primitive additive character of $F$ with values in a finite extension of $F'$ is a character $\psi$ such that $a \mapsto \psi(ba)$ is nontrivial for each $b \ne 0$.

Such a character exists. The extension $F'(\zeta)$ by a primitive $p$-th root of unity $\zeta$ is finite, and $\zeta$ exists because $p \ne \ell$. The trace of $F$ over $\mathbb{F}_p$ is a nonzero linear form, and $\psi(a) = \zeta^{\operatorname{Tr}(a)}$ is primitive. Mathlib gives it as `AddChar.FiniteField.primitiveChar F F'`, with the hypothesis `ringChar F' ≠ ringChar F`. The hypothesis is needed: in characteristic $p$, $\zeta^p = 1$ gives $(\zeta - 1)^p = 0$, so $\zeta = 1$, and each additive character of $F$ with values in characteristic $p$ is trivial.

**Definition (The character $\chi_8$).** The character $\chi_8$ modulo $8$ has $\chi_8(1) = \chi_8(7) = 1$, $\chi_8(3) = \chi_8(5) = -1$, and $\chi_8$ is $0$ on the even classes. It is `ZMod.χ₈`, with values in $\mathbb{Z}$.

For an odd number $m$, $\chi_8(m) = 1$ if and only if $m \equiv \pm 1 \pmod 8$. Chapter 3 proves that $\chi_8(p)$ is the Legendre symbol of $2$ modulo an odd prime $p$.

### Theorems and proofs

Fix a prime $\ell$ and a commutative ring $R'$ of characteristic $\ell$. Then $(x + y)^\ell = x^\ell + y^\ell$ in $R'$, because the binomial coefficients $\binom{\ell}{i}$ with $0 < i < \ell$ are divisible by $\ell$.

**Lemma.** For any $\chi$ and $\psi$, $g(\chi, \psi)^\ell = g(\chi^\ell, \psi^\ell)$, where $\psi^\ell(a) = \psi(a)^\ell = \psi(\ell a)$.

*Proof.* The Frobenius map is additive and multiplicative, so $\left(\sum_a \chi(a)\psi(a)\right)^\ell = \sum_a \chi(a)^\ell\psi(a)^\ell$. Since $\psi$ is a homomorphism of the additive group, $\psi(a)^\ell = \psi(\ell a)$. $\square$

For a quadratic character the Lemma gives a multiple of the same Gauss sum.

**Proposition (Frobenius on a quadratic Gauss sum).** Let $R$ be a finite commutative ring in which $\ell$ is a unit, $\chi : R \to R'$ a quadratic character and $\psi$ any additive character. Then $g(\chi, \psi)^\ell = \chi(\ell)\,g(\chi, \psi)$.

*Proof.* The values of $\chi$ are $0$, $1$ and $-1$, and $(-1)^\ell = -1$ in $R'$ (for $\ell = 2$ because $-1 = 1$). So $\chi^\ell = \chi$, and the Lemma gives $g(\chi, \psi)^\ell = \sum_a \chi(a)\psi(\ell a)$. Substitute $b = \ell a$, which is a bijection of $R$ because $\ell$ is a unit. Then $\chi(a) = \chi(\ell)^{-1}\chi(b)$, and the sum is $\chi(\ell)^{-1}g(\chi, \psi)$. Finally $\chi(\ell)^{-1} = \chi(\ell)$, because $\chi(\ell) = \pm 1$. $\square$

::: mathlib
`MulChar.IsQuadratic.gaussSum_frob` · `Mathlib.NumberTheory.GaussSum`

The hypotheses are `[CharP R' p]`, `IsUnit (p : R)` and `χ.IsQuadratic`, and the conclusion is `gaussSum χ ψ ^ p = χ p * gaussSum χ ψ`. The Lemma is `gaussSum_frob`. The form for $\ell^n$, `MulChar.IsQuadratic.gaussSum_frob_iter`, follows by induction on $n$.

<?decl MulChar.IsQuadratic.gaussSum_frob?>
:::

Iteration gives $g^{\ell^n} = \chi(\ell)^n g = \chi(\ell^n)g$. Now take $R = F$ a finite field and $R' = F'$ a finite field with $q' = \ell^n$ elements, or a finite extension of it.

**Corollary.** Let $F$ and $F'$ be finite fields of different characteristics, with $\lvert F' \rvert$ odd, and $\chi : F \to F'$ a nontrivial quadratic character. Then
$$\left(\chi(-1)\lvert F \rvert\right)^{(\lvert F' \rvert - 1)/2} = \chi(\lvert F' \rvert) \quad \text{in } F'.$$

*Proof.* Let $\psi$ be a primitive additive character of $F$ with values in a finite extension $E$ of $F'$, and put $g = g(\chi, \psi) \in E$. By the Corollary on $g^2$ in Section 1, $g^2 = \chi(-1)\lvert F \rvert$. This is not $0$ in $E$: $\lvert F \rvert$ is a power of the characteristic of $F$, which is a unit in $F'$. The iterated Proposition, with $q' = \lvert F' \rvert$ a power of $\ell$, gives $g^{q'} = \chi(q')g$. Divide by $g \ne 0$: $\chi(q') = g^{q' - 1} = (g^2)^{(q' - 1)/2}$. Both ends lie in $F'$. $\square$

::: mathlib
`Char.card_pow_card` · `Mathlib.NumberTheory.GaussSum`

The statement is `(χ (-1) * Fintype.card F) ^ (Fintype.card F' / 2) = χ (Fintype.card F')`, for `χ ≠ 1`, `χ.IsQuadratic`, `ringChar F' ≠ ringChar F` and `ringChar F' ≠ 2`. The exponent `Fintype.card F' / 2` is the division of natural numbers, so it is $(\lvert F' \rvert - 1)/2$ for odd $\lvert F' \rvert$. The cast of `Fintype.card F` lands in `F'`.

<?decl Char.card_pow_card?>
:::

**Theorem (Quadratic reciprocity for finite fields).** Let $F$ and $F'$ be finite fields of odd and different characteristics, with quadratic characters $\chi_F$ and $\chi_{F'}$. Then $\chi_F(\lvert F' \rvert) = \chi_{F'}\left(\chi_F(-1)\lvert F \rvert\right)$.

*Proof.* Apply the Corollary to $\chi_F$, with values in $F'$. The left side is $x^{(\lvert F' \rvert - 1)/2}$ for $x = \chi_F(-1)\lvert F \rvert \in F'$, and $x \ne 0$. By Euler's criterion in $F'$ this is $\chi_{F'}(x)$. So $\chi_{F'}(x) = \chi_F(\lvert F' \rvert)$ in $F'$. Both sides are $\pm 1$, and $1 \ne -1$ in $F'$, so they are equal as integers. $\square$

For $F = \mathbb{Z}/p$ and $F' = \mathbb{Z}/q$ with odd primes $p \ne q$ this reads $(q/p) = \left(\left(\frac{-1}{p}\right)p / q\right)$. With $\left(\frac{-1}{p}\right) = (-1)^{(p - 1)/2}$ and $\left(\frac{-1}{q}\right) = (-1)^{(q - 1)/2}$ from Chapter 3, this is the law of quadratic reciprocity. Mathlib has the theorem as `quadraticChar_card_card`.

The prime $2$ needs a separate argument, because $\mathbb{Z}/2$ has no nontrivial quadratic character. An $8$-th root of unity takes the place of the Gauss sum.

**Proposition (The quadratic character of $2$).** Let $F$ be a finite field with $q$ elements, $q$ odd. Then $2^{(q - 1)/2} = \chi_8(q)$ in $F$.

*Proof.* The polynomial $X^8 - 1$ is separable over $F$, since $8$ is a unit in $F$. So a finite extension $E$ of $F$ has a primitive $8$-th root of unity $\zeta$. Put $\tau = \zeta + \zeta^{-1}$. Since $\zeta^4 = -1$, $\zeta^2$ is a square root of $-1$, so $\zeta^2 + \zeta^{-2} = \zeta^2 - \zeta^2 = 0$ and $\tau^2 = \zeta^2 + 2 + \zeta^{-2} = 2$. The Frobenius map $x \mapsto x^q$ fixes $F$ and is a ring homomorphism, so $\tau^q = \zeta^q + \zeta^{-q}$. This depends only on $q$ modulo $8$. For $q \equiv \pm 1$ it is $\tau$. For $q \equiv \pm 3$ it is $\zeta^3 + \zeta^{-3} = -\zeta^{-1} - \zeta = -\tau$, by $\zeta^4 = -1$. So $\tau^q = \chi_8(q)\tau$. Since $\tau^2 = 2 \ne 0$, division by $\tau$ gives $2^{(q - 1)/2} = \tau^{q - 1} = \chi_8(q)$. $\square$

::: mathlib
`FiniteField.two_pow_card` · `Mathlib.NumberTheory.GaussSum`

For `ringChar F ≠ 2`, `2 ^ (Fintype.card F / 2) = ZMod.χ₈ (Fintype.card F)`, with the integer value of `χ₈` cast to `F`. Mathlib uses the Gauss sum of `χ₈` with an additive character of `ZMod 8`, which is the sum $2\tau$ of the proof above. With Euler's criterion it gives `quadraticChar_two` and `FiniteField.isSquare_two_iff`.

<?decl FiniteField.two_pow_card?>
:::

### Examples

**Example (A Gauss sum in $\mathbb{F}_7$).** Let $F = \mathbb{F}_3$ and $F' = \mathbb{F}_7$. The quadratic character $\chi$ of $\mathbb{F}_3$ has $\chi(1) = 1$ and $\chi(2) = -1$. The element $2 \in \mathbb{F}_7$ has $2^3 = 8 = 1$, so it is a primitive cube root of unity, and $\psi(a) = 2^a$ is a primitive additive character of $\mathbb{F}_3$ with values in $\mathbb{F}_7$. No extension is needed here. Then $g = \chi(1)\psi(1) + \chi(2)\psi(2) = 2 - 4 = -2 = 5$. Check the formula of Section 1: $g^2 = 25 = 4 = -3 = \chi(-1) \cdot 3$, since $\chi(-1) = \chi(2) = -1$. Check the Proposition with $\ell = 7$: $g^7 = 5^7 = 5$ by the theorem of Fermat, and $\chi(7) = \chi(1) = 1$, so $g^7 = \chi(7)g$.

**Example (The Corollary for small fields).** For $F = \mathbb{F}_3$ and $F' = \mathbb{F}_7$: $(\chi(-1) \cdot 3)^{3} = (-3)^3 = -27 = 1$ in $\mathbb{F}_7$, and $\chi(7) = \chi(1) = 1$. For $F = \mathbb{F}_5$ and $F' = \mathbb{F}_3$: the squares modulo $5$ are $1$ and $4$, so $\chi(-1) = \chi(4) = 1$ and $\chi(3) = -1$. The Corollary says $5^{1} = -1$ in $\mathbb{F}_3$, which is correct. For $F = \mathbb{F}_3$ and $F' = \mathbb{F}_{25}$ the Corollary gives $(-3)^{12} = \chi(25) = \chi(1) = 1$, an identity in $\mathbb{F}_{25}$ between elements of $\mathbb{F}_5$: indeed $(-3)^{12} = 2^{12} = (2^4)^3 = 1$.

**Example (The character of $2$).** In $\mathbb{F}_7$, $2^3 = 8 = 1$ and $\chi_8(7) = 1$: $2 = 3^2$ is a square. In $\mathbb{F}_5$, $2^2 = 4 = -1$ and $\chi_8(5) = -1$: $2$ is not a square. In $\mathbb{F}_9$, $q = 9 \equiv 1 \pmod 8$, so the Proposition says $2^4 = 1$, which holds in $\mathbb{F}_3$. So $2 = -1$ is a square in $\mathbb{F}_9$, although it is not a square in $\mathbb{F}_3$. A square root is a root of $X^2 + 1$, which is irreducible over $\mathbb{F}_3$ and defines $\mathbb{F}_9$.

**Counterexample (A character that is not quadratic).** Let $F = \mathbb{F}_5$ and let $\chi$ have order $4$, with $\chi(2) = i$, values in a field of characteristic $\ell \equiv 3 \pmod 4$ that contains $i$, for example $\mathbb{F}_9$ with $\ell = 3$. Then $\chi^3 = \chi^{-1} \ne \chi$, and the Lemma gives $g(\chi, \psi)^3 = g(\chi^{-1}, \psi^3)$. This is a Gauss sum of the other character $\chi^{-1}$, not a multiple of $g(\chi, \psi)$ by a value of $\chi$. The step $\chi^\ell = \chi$ of the Proposition needs the values $\pm 1$.

### The library around it

The module `Mathlib.NumberTheory.GaussSum` works with a finite commutative ring `R` and a commutative ring `R'`. The general results on the product of two Gauss sums are the subject of Section 1. The results of this section are:

- `gaussSum_frob`: `gaussSum χ ψ ^ p = gaussSum (χ ^ p) (ψ ^ p)` when `R'` has characteristic `p`.
- `MulChar.IsQuadratic.gaussSum_frob`: the Proposition, `gaussSum χ ψ ^ p = χ p * gaussSum χ ψ`.
- `MulChar.IsQuadratic.gaussSum_frob_iter`: the same with $p^n$ in place of $p$.
- `Char.card_pow_char_pow`: the Corollary for a domain `R'` and a power $p^n$ of the characteristic, with the hypothesis `gaussSum χ ψ ^ 2 = χ (-1) * Fintype.card R` as an input.
- `Char.card_pow_card`: the Corollary for two finite fields.
- `FiniteField.two_pow_card`: the Proposition on $2^{(q - 1)/2}$.

The applications are in `Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum`. There `quadraticChar_card_card` is the Theorem of this section, `quadraticChar_odd_prime` is its case $F' = \mathbb{Z}/p$, and `quadraticChar_two` and `quadraticChar_neg_two` give the values at $2$ and $-2$ by `ZMod.χ₈` and `ZMod.χ₈'`. The forms with squares are `FiniteField.isSquare_two_iff`, `FiniteField.isSquare_neg_two_iff` and `FiniteField.isSquare_odd_prime_iff`. Chapter 3, Section 2 uses these to state quadratic reciprocity and the supplements.

### Exercises

1. (A) Compute the Gauss sum of the quadratic character of $\mathbb{F}_5$ with values in $\mathbb{F}_{11}$, with $\psi(a) = 3^a$. Check that $3$ is a primitive $5$-th root of unity in $\mathbb{F}_{11}$, that $g^2 = 5$, and that $g^{11} = \chi(11)g$.
2. (A) Use the Proposition on $2$ to decide whether $2$ is a square in $\mathbb{F}_{17}$, $\mathbb{F}_{19}$, $\mathbb{F}_{27}$ and $\mathbb{F}_{49}$. Find a square root in the cases where it exists in the prime fields.
3. (A) Deduce quadratic reciprocity in the form $(p/q)(q/p) = (-1)^{(p - 1)(q - 1)/4}$ from the Theorem, with the steps of the text.
4. (B) Show that $\zeta^2 + \zeta^{-2} = 0$ for a primitive $8$-th root of unity $\zeta$ in any field of odd characteristic, and that $\tau = \zeta + \zeta^{-1}$ lies in the base field if and only if $q \equiv \pm 1 \pmod 8$.
5. (B) Use the method of the Proposition on $2$ with $\tau = \zeta - \zeta^{-1}$ to prove $(-2)^{(q - 1)/2} = 1$ if and only if $q \equiv 1$ or $3 \pmod 8$.
6. (B) Let $\chi$ be the quadratic character of $\mathbb{F}_p$ and $q$ a power of a prime $\ell \ne p$. Prove that $g^{q} = \chi(q)g$, and conclude that $g$ lies in $\mathbb{F}_q$ if and only if $\chi(q) = 1$.
7. (C) Let $F = \mathbb{F}_p$ with $p \equiv 1 \pmod 4$, and let $\chi$ be a character of order $4$ with values in a field of characteristic $\ell \ne p$ that contains a square root $i$ of $-1$. Prove that $g(\chi, \psi)^{\ell} = \chi(\ell)^{-\ell}g(\chi^\ell, \psi)$, and describe $g(\chi, \psi)^{\ell^2}$.

### Notes and history

The route to quadratic reciprocity through Gauss sums goes back to Gauss, and the form with values in a finite field is in Ireland and Rosen, *A Classical Introduction to Modern Number Theory*, Chapter 6, Section 3, and in Lemmermeyer, *Reciprocity Laws*. Values in a finite field avoid complex numbers and algebraic integers: the congruences modulo $\ell$ in $\mathbb{Z}[\zeta]$ of the classical proof become identities in a field of characteristic $\ell$. Mathlib takes this form because it needs only finite fields and their extensions. The same method with characters of higher order gives the cubic and the biquadratic reciprocity laws.

### Reference

<?reference?>
