---
title: The normalised elliptic divisibility sequence
kind: theory
modules:
  - Mathlib.NumberTheory.EllipticDivisibilitySequence
explains:
  E3: [normEDS]
  E2: [preNormEDS', preNormEDS]
  E1: auto
lower:
  preNormEDS': "the auxiliary sequence on the natural numbers in the definition of normEDS, which avoids a division by b in the even step"
  preNormEDS: "the odd extension to the integers of preNormEDS', an auxiliary step of the definition of normEDS"
families: []
requires: [V06, V02.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The normalised elliptic divisibility sequence

### Overview

Section 5 of this chapter defines elliptic sequences by the elliptic relation. An elliptic divisibility sequence $W : \mathbb{Z} \to R$ with $W(1) = 1$ is determined by a few first values. The reason is the pair of recurrences that the relation contains: the *odd relation* gives $W(2m + 1)$ from the values near $m$, and the *even relation* gives $W(2m)W(2)$ from the values near $m$. So the values $W(0) = 0$, $W(1) = 1$, $W(2) = b$, $W(3) = c$ and $W(4) = db$ fix the whole sequence, at least when $b$ is not a zero divisor. The sequence with these first values is the *normalised* elliptic divisibility sequence, `normEDS b c d`.

The definition of this sequence by the two recurrences has one problem. The even relation gives $W(2m) \cdot b$, not $W(2m)$. In a field a division by $b$ solves this. In a general commutative ring, such as the polynomial ring $\mathbb{Z}[b, c, d]$, a division is not available. Mathlib avoids the division with an auxiliary sequence `preNormEDS`, whose even terms are the even terms of `normEDS` with one factor $b$ removed. This section gives the auxiliary sequence, the definition of `normEDS` from it, and the proof that the result satisfies the odd and even relations. The proof that `normEDS` is an elliptic divisibility sequence is a long induction, and Section 5 states it as `IsEllipticDvdSequence.normEDS`. The division polynomials of elliptic curves in Volume 28 are values of `preNormEDS` and `normEDS` over a polynomial ring.

### Definitions

Let $R$ be a commutative ring and let $b, c, d \in R$. For an integer $m$, write $\beta(m) = b$ if $m$ is even and $\beta(m) = 1$ if $m$ is odd, and write $\beta'(m)$ for the other one of $b$ and $1$.

**Definition (Auxiliary sequence on the natural numbers).** The sequence $P' = P'_{b,c,d} : \mathbb{N} \to R$ has the first values $P'(0) = 0$, $P'(1) = 1$, $P'(2) = 1$, $P'(3) = c$ and $P'(4) = d$. For $m \in \mathbb{N}$, the later values are
$$P'(2(m + 2) + 1) = P'(m + 4)P'(m + 2)^3\,\beta(m) - P'(m + 1)P'(m + 3)^3\,\beta'(m),$$
$$P'(2(m + 3)) = P'(m + 2)^2P'(m + 3)P'(m + 5) - P'(m + 1)P'(m + 3)P'(m + 4)^2.$$

The definition is a valid recursion. Each index on the right is smaller than the index on the left: $m + 4 < 2m + 5$ and $m + 5 < 2m + 6$ for all $m \geq 0$. The sequence exists only as a tool. Its value at $2$ is $1$, not $b$, so the even recurrence needs no division. The parameter $b$ enters only in the odd step, through $\beta$ and $\beta'$.

::: mathlib
`preNormEDS'` · `Mathlib.NumberTheory.EllipticDivisibilitySequence`

`preNormEDS' b c d : ℕ → R` is defined by pattern matching on `n + 5`, with a case split on the parity of `n`. The two recurrences are the lemmas `preNormEDS'_odd` and `preNormEDS'_even`, with the index shifts above.

<?decl preNormEDS'?>
:::

**Definition (Auxiliary sequence on the integers).** The sequence $P = P_{b,c,d} : \mathbb{Z} \to R$ is the odd extension of $P'$: $P(n) = \operatorname{sgn}(n)\,P'(\lvert n\rvert)$.

The extension makes the two recurrences hold for all integers $m$, without the shifts of the natural number version:
$$P(2m + 1) = P(m + 2)P(m)^3\,\beta(m) - P(m - 1)P(m + 1)^3\,\beta'(m),$$
$$P(2m) = P(m - 1)^2P(m)P(m + 2) - P(m - 2)P(m)P(m + 1)^2.$$
These are `preNormEDS_odd` and `preNormEDS_even`. For $m \geq 0$ they are the recurrences of $P'$, and for small $m$ they are checks on the first values. For $m < 0$ they follow from the case $-m$, since $P$ is odd and the two sides change sign together.

::: mathlib
`preNormEDS` · `Mathlib.NumberTheory.EllipticDivisibilitySequence`

`preNormEDS b c d n` is `n.sign * preNormEDS' b c d n.natAbs`. The lemma `preNormEDS_ofNat` gives back `preNormEDS'` on the natural numbers, and `preNormEDS_neg` says that the sequence is odd.

<?decl preNormEDS?>
:::

**Definition (Normalised elliptic divisibility sequence).** The normalised elliptic divisibility sequence with parameters $b, c, d$ is
$$W(n) = W_{b,c,d}(n) = P_{b^4,c,d}(n)\cdot\beta(n), \qquad n \in \mathbb{Z},$$
so $W(n) = P_{b^4,c,d}(n)$ for odd $n$ and $W(n) = b\,P_{b^4,c,d}(n)$ for even $n$.

The motivation is the one of the overview. An elliptic divisibility sequence with $W(1) = 1$ satisfies the odd and even relations, and these relations fix the sequence from its first values. The sequence $W_{b,c,d}$ realises every choice of the values at $2$, $3$ and $4$ in the form $b$, $c$ and $db$, over any commutative ring. The first properties follow.

1. $W(0) = 0$, $W(1) = 1$, $W(2) = b$, $W(3) = c$ and $W(4) = db$.
2. $W(-n) = -W(n)$ for all $n$.
3. The odd relation: $W(2m + 1) = W(m + 2)W(m)^3 - W(m - 1)W(m + 1)^3$ for all $m \in \mathbb{Z}$.
4. The even relation: $W(2m)\,b = W(m - 1)^2W(m)W(m + 2) - W(m - 2)W(m)W(m + 1)^2$ for all $m \in \mathbb{Z}$.
5. For a ring homomorphism $f : R \to S$, $f(W_{b,c,d}(n)) = W_{f(b),f(c),f(d)}(n)$.

Property 1 is a direct computation: $W(2) = b\,P(2) = b$ and $W(4) = b\,P(4) = bd$, while $W(3) = P(3) = c$. Property 2 holds because $P$ is odd and $\beta(-n) = \beta(n)$. Property 5 holds because $f$ commutes with each step of the recursion. Theorem 1 below proves properties 3 and 4.

::: mathlib
`normEDS` · `Mathlib.NumberTheory.EllipticDivisibilitySequence`

`normEDS b c d n` is `preNormEDS (b ^ 4) c d n * if Even n then b else 1`. The first values are `normEDS_zero` to `normEDS_four`, property 2 is `normEDS_neg`, and property 5 is `map_normEDS`. Mathlib uses the name for any commutative ring, with no hypothesis on $b$.

<?decl normEDS?>
:::

### Theorems and proofs

**Theorem (The recurrences of the normalised sequence).** Let $W = W_{b,c,d}$. For all $m \in \mathbb{Z}$,
$$W(2m + 1) = W(m + 2)W(m)^3 - W(m - 1)W(m + 1)^3,$$
$$W(2m)\,b = W(m - 1)^2W(m)W(m + 2) - W(m - 2)W(m)W(m + 1)^2.$$

*Proof.* Write $P = P_{b^4,c,d}$, so that $W(n) = P(n)$ for odd $n$ and $W(n) = bP(n)$ for even $n$.

The odd relation. Here $W(2m + 1) = P(2m + 1)$, and the recurrence of $P$ with the parameter $b^4$ gives
$$P(2m + 1) = P(m + 2)P(m)^3\,\beta_4(m) - P(m - 1)P(m + 1)^3\,\beta'_4(m),$$
with $\beta_4(m) = b^4$ and $\beta'_4(m) = 1$ for even $m$, and the other way round for odd $m$. Let $m$ be even. Then $m + 2$ and $m$ are even, so $W(m + 2)W(m)^3 = b\,P(m + 2) \cdot b^3P(m)^3 = b^4P(m + 2)P(m)^3$. The indices $m - 1$ and $m + 1$ are odd, so $W(m - 1)W(m + 1)^3 = P(m - 1)P(m + 1)^3$. The difference is $P(2m + 1)$. Let $m$ be odd. Now $m - 1$ and $m + 1$ are even, so $W(m - 1)W(m + 1)^3 = b^4P(m - 1)P(m + 1)^3$, and $W(m + 2)W(m)^3 = P(m + 2)P(m)^3$. Again the difference is $P(2m + 1)$.

The even relation. The left side is $W(2m)\,b = b^2P(2m)$. On the right side, the indices $m - 2$, $m$ and $m + 2$ have the parity of $m$, and $m - 1$ and $m + 1$ have the other parity. If $m$ is even, the first product $W(m - 1)^2W(m)W(m + 2)$ has two even factors, $W(m)$ and $W(m + 2)$, and the second product $W(m - 2)W(m)W(m + 1)^2$ has two even factors, $W(m - 2)$ and $W(m)$. If $m$ is odd, the even factors are $W(m - 1)^2$ in the first product and $W(m + 1)^2$ in the second. In both cases each product is $b^2$ times the same product of values of $P$. So the right side is
$$b^2\left(P(m - 1)^2P(m)P(m + 2) - P(m - 2)P(m)P(m + 1)^2\right) = b^2P(2m),$$
by the even recurrence of $P$. $\square$

::: mathlib
`normEDS_odd` · `Mathlib.NumberTheory.EllipticDivisibilitySequence`

The odd relation is `normEDS_odd` and the even relation is `normEDS_even`, with the factor `b` on the left, as in the theorem. Mathlib proves the even relation through the 2-complement: `normEDS_mul_complEDS₂` gives $W(2m) = W(m)\,W^c_2(m)$, and `complEDS₂_mul_b` computes $W^c_2(m)\,b$.

<?decl normEDS_odd?>
:::

**Proposition (Uniqueness).** Let $b$ be a non-zero-divisor of $R$. Let $V : \mathbb{Z} \to R$ be an odd sequence with $V(0) = 0$, $V(1) = 1$, $V(2) = b$, $V(3) = c$ and $V(4) = db$, which satisfies the odd and even relations of the theorem. Then $V = W_{b,c,d}$.

*Proof.* Both sequences are odd, so it suffices to show $V(n) = W(n)$ for $n \geq 0$. Use strong induction on $n$. For $n \leq 4$ the values agree by the hypothesis and property 1. Let $n \geq 5$ and suppose that $V(k) = W(k)$ for $0 \leq k < n$. If $n = 2m + 1$, then $m \geq 2$, and the odd relation expresses $V(n)$ and $W(n)$ by the same formula in the values at $m - 1$, $m$, $m + 1$ and $m + 2$. These indices lie in $[0, n)$, so $V(n) = W(n)$. If $n = 2m$, then $m \geq 3$, and the even relation gives $V(n)\,b = W(n)\,b$, since the indices $m - 2$ to $m + 2$ lie in $[0, n)$. As $b$ is not a zero divisor, $V(n) = W(n)$. $\square$

The hypothesis on $b$ is needed. For $b = 0$ the even relation reads $0 = \ldots$ and says nothing about the even terms, and the proof fails at $n = 6$.

### Examples

**Example (The identity sequence).** Let $R = \mathbb{Z}$ and $b = 2$, $c = 3$, $d = 2$. The auxiliary sequence $P = P_{16,3,2}$ has $P(0), \ldots, P(4) = 0, 1, 1, 3, 2$. The odd recurrence with $m = 2$ gives $P(5) = P(4)P(2)^3 \cdot 16 - P(1)P(3)^3 = 32 - 27 = 5$. The even recurrence with $m = 3$ gives $P(6) = P(2)^2P(3)P(5) - P(1)P(3)P(4)^2 = 15 - 12 = 3$. So $W(5) = P(5) = 5$ and $W(6) = 2P(6) = 6$. With $W(2) = 2$ and $W(4) = 2 \cdot 2 = 4$, the first values are $0, 1, 2, 3, 4, 5, 6$. The identity sequence is odd and satisfies both relations, and $2$ is not a zero divisor in $\mathbb{Z}$. So the uniqueness proposition gives $W_{2,3,2}(n) = n$ for all $n$. This is `normEDS_two_three_two`.

**Example (The universal sequence).** Let $R = \mathbb{Z}[b, c, d]$, the polynomial ring in three variables. Here $b$ is not a zero divisor, but no division by $b$ is possible. Put $P = P_{b^4,c,d}$. Then
$$P(5) = P(4)P(2)^3\,b^4 - P(1)P(3)^3 = db^4 - c^3,$$
$$P(6) = P(2)^2P(3)P(5) - P(1)P(3)P(4)^2 = c(db^4 - c^3) - cd^2.$$
So $W(5) = db^4 - c^3$ and $W(6) = bc\,(db^4 - c^3 - d^2)$. The even relation with $m = 3$ checks this: $W(2)^2W(3)W(5) - W(1)W(3)W(4)^2 = b^2c(db^4 - c^3) - c\,d^2b^2 = b \cdot W(6)$. The value $W(6)$ is divisible by $W(2) = b$ and by $W(3) = c$, as a divisibility sequence demands. By property 5, every normalised sequence over every ring is the image of this one under the homomorphism that sends $b$, $c$, $d$ to the chosen values.

**Example (A point on an elliptic curve).** Let $R = \mathbb{Z}$ and $b = 1$, $c = -1$, $d = 1$. Since $b = 1$, the sequences $W$ and $P$ agree, and the two relations are the plain recurrences. The first values are $0, 1, 1, -1, 1$. Then $W(5) = W(4)W(2)^3 - W(1)W(3)^3 = 1 + 1 = 2$, $W(6) = W(2)^2W(3)W(5) - W(1)W(3)W(4)^2 = -2 + 1 = -1$ and $W(7) = W(5)W(3)^3 - W(2)W(4)^3 = -2 - 1 = -3$. This is the sequence of the point $(0, 0)$ on the curve $y^2 + y = x^3 - x$ of Section 5.

### The library around it

- `preNormEDS'_odd` and `preNormEDS'_even`: the two recurrences of the auxiliary sequence on `ℕ`, with the index shifts of its definition.
- `preNormEDS_odd` and `preNormEDS_even`: the recurrences of the auxiliary sequence on `ℤ`, for all `m : ℤ`.
- `normEDS_ofNat`: the value of `normEDS b c d` at a natural number `n` in terms of `preNormEDS' (b ^ 4) c d n`.
- `map_normEDS` and `map_preNormEDS`: both sequences commute with ring homomorphisms.
- `normEDS_rel_odd` and `normEDS_rel_even`: the two relations in the form of the elliptic relator $ER$ of Section 5.
- `normEDS_dvd_normEDS_two_mul`: $W(k) \mid W(2k)$, with the quotient `complEDS₂ b c d k`.
- `normEDSRec`: the induction principle of the definition, from five values to the next even and odd value.
- `IsEllipticDvdSequence.normEDS`: the main theorem of the module, that `normEDS b c d` is an elliptic divisibility sequence. Section 5 describes its proof.

Common errors of a learner:

- `preNormEDS b c d` is not the sequence `normEDS b c d` without the even factors. The parameter of the auxiliary sequence is $b^4$: `normEDS b c d` uses `preNormEDS (b ^ 4) c d`.
- `normEDS_even` has the factor `b` on the left. To get $W(2m)$ itself over a ring, use `normEDS_mul_complEDS₂`.

### Exercises

1. (A) Compute $W(7)$ for the universal sequence of the examples, and check that it reduces to $7$ for $b = 2$, $c = 3$, $d = 2$.
2. (A) Compute $P_{b,c,d}(n)$ for $n = 5$ and $n = 6$, with the parameter $b$ and not $b^4$, and compare with the values of $W_{b,c,d}$.
3. (A) Show that $W_{1,1,1}$ over $\mathbb{Z}$ starts with $0, 1, 1, 1, 1, 0$, and compute $W(6)$ and $W(7)$.
4. (B) Show that $W_{b,c,d}(-n) = -W_{b,c,d}(n)$ from the definition, with the oddness of $P$.
5. (B) Let $R = \mathbb{Z}/4$ and $b = 2$. Find the first values of $W_{2,1,1}$, and decide whether the uniqueness proposition applies.
6. (C) Let $K$ be a field and $W : \mathbb{Z} \to K$ an odd sequence that satisfies both relations, with $W(1) = 1$ and $W(2) \neq 0$. Show that $W = W_{b,c,d}$ for $b = W(2)$, $c = W(3)$ and $d = W(4)/W(2)$.

### Notes and history

The names in the literature are the elliptic sequences of Ward and the elliptic nets of Stange. The normalisation by the first values and the two recurrences are standard: the division polynomials $\psi_n$ of an elliptic curve satisfy the same recurrences, with $\psi_2$, $\psi_3$ and $\psi_4/\psi_2$ in place of $b$, $c$ and $d$. The device of an auxiliary sequence that avoids the division is a choice of the library, for the use over polynomial rings.

### Reference

<?reference?>
