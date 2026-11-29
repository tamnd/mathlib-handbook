---
title: The rationals
kind: theory
modules:
  - Mathlib.Data.Rat.Init
  - Mathlib.Data.Rat.Defs
  - Mathlib.Data.Rat.Lemmas
  - Mathlib.Data.NNRat.Defs
  - Mathlib.Data.NNRat.BigOperators
  - Mathlib.Data.NNRat.Encodable
  - Mathlib.Data.NNRat.Lemmas
  - Mathlib.Data.Dyadic
  - Mathlib.Data.Dyadic.Basic
  - Mathlib.Data.Rat.Encodable
  - Mathlib.Data.Rat.Denumerable
  - Mathlib.Data.Rat.Squarefree
  - Mathlib.Data.Rat.Cardinal
  - Mathlib.Data.Rat.Star
explains:
  E3: [NNRat, Rat.den_dvd, Rat.instDenumerable]
  E2: [Rat.mkRat_eq_divInt, Rat.num_dvd, Rat.den_eq_one_iff, Rat.num_div_eq_of_coprime, Rat.den_div_eq_of_coprime, NNRat.coe_add, Rat.toNNRat]
  E1: auto
families: []
requires: [V02.C03]
reads_with: ["MIL"]
lean:
  - MathlibHandbook/V02/C04/Examples.lean
  - MathlibHandbook/V02/C04/Exercises.lean
  - MathlibHandbook/V02/C04/Solutions.lean
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The rationals

### Overview

The rational numbers add the solutions of all equations $b x = a$ with $a, b \in \mathbb{Z}$, $b \neq 0$. A textbook builds $\mathbb{Q}$ as classes of pairs $(a, b)$ with $b \neq 0$, where $(a, b) \sim (c, d)$ if $a d = b c$. Each class has one member in lowest terms with a positive denominator, and the core of Lean uses this member as the definition.

This section gives the construction by classes, the theorem that each class has exactly one member in lowest terms, the structure of Lean with the functions `mkRat` and `Rat.divInt`, and the type `ℚ≥0`. The next section studies the order of $\mathbb{Q}$.

### Definitions

**Definition (Fractions).** On the set $\mathbb{Z} \times (\mathbb{Z} \setminus \{0\})$ define $(a, b) \sim (c, d)$ if $a d = b c$. The class of $(a, b)$ is written $a / b$, and $\mathbb{Q}$ is the set of the classes.

The relation is reflexive and symmetric. It is transitive: from $a d = b c$ and $c f = d e$ follows $a d f = b c f = b d e$, so $d (a f - b e) = 0$. Since $d \neq 0$ and $\mathbb{Z}$ is an integral domain, $a f = b e$.

**Definition (The operations).** For two classes put

$$\frac{a}{b} + \frac{c}{d} = \frac{a d + b c}{b d}, \qquad \frac{a}{b} \cdot \frac{c}{d} = \frac{a c}{b d}, \qquad -\frac{a}{b} = \frac{-a}{b}, \qquad \left(\frac{a}{b}\right)^{-1} = \frac{b}{a} \text{ for } a \neq 0.$$

The denominators $b d$ are not zero, again because $\mathbb{Z}$ is an integral domain. The integer $n$ is the class $n / 1$.

**Definition (Lowest terms).** A pair $(a, b)$ is in lowest terms if $b > 0$ and $\gcd(a, b) = 1$.

**Definition (The rationals in Lean).** The core of Lean defines `ℚ` as a structure with four fields: `num : ℤ`, `den : ℕ`, `den_nz : den ≠ 0` and `reduced : num.natAbs.Coprime den`. The value of `q` is $q.\mathrm{num} / q.\mathrm{den}$.

*Remark.* The sign of `q` is the sign of the numerator. Two terms of `ℚ` are equal when their numerators and their denominators are equal, because the two proof fields are propositions.

**Definition (Making a fraction).** For $n \in \mathbb{Z}$ and $d \in \mathbb{N}$, `mkRat n d` is the fraction $n / d$ in lowest terms. For $n, d \in \mathbb{Z}$, `Rat.divInt n d`, with the notation `n /. d`, is the same fraction. At $d = 0$ both have the junk value $0$, as the field division `(n : ℚ) / d` does.

::: mathlib
`Rat.mkRat_eq_divInt` · `Mathlib.Data.Rat.Defs`

The two functions make the same fraction: `mkRat n d = Rat.divInt n ↑d`. The lemma moves a goal from `mkRat` to the form of the library.

<?decl Rat.mkRat_eq_divInt?>
:::

**Definition (The nonnegative rationals).** `NNRat` is the subtype `{q : ℚ // 0 ≤ q}`, with the notation `ℚ≥0`. The cast `(q : ℚ)` takes a term of `ℚ≥0` to its value. The function `Rat.toNNRat q` is $\max(q, 0)$, so its value at a negative number is the junk value $0$.

::: mathlib
`NNRat` · `Mathlib.Data.Rat.Init`

A term is a pair of a rational number and a proof that it is not negative. The type is a semifield, and its subtraction is truncated, as in `ℕ`. The lemmas of the cast to `ℚ` have the prefix `NNRat.coe_`, for example `NNRat.coe_add`, and `norm_cast` uses them.

<?decl NNRat?>
:::

::: mathlib
`Rat.toNNRat` · `Mathlib.Data.NNRat.Defs`

The value is `⟨max q 0, _⟩`. So `Rat.toNNRat (-1) = 0`. A lemma that removes `toNNRat` has the hypothesis `0 ≤ q`.

<?decl Rat.toNNRat?>
:::

### Theorems and proofs

**Theorem (The operations are well defined).** The sum, the product, the negation and the inverse of classes do not depend on the choice of the pairs.

*Proof.* Let $a b' = a' b$. Both formulas are symmetric, so it is enough to change the first argument. For the sum, $(a d + b c) b' d = a b' d^2 + b b' c d = a' b d^2 + b b' c d = (a' d + b' c) b d$. For the product, $a c \cdot b' d = a' c \cdot b d$ is $c d$ times the hypothesis. The negation is direct. For the inverse, $a \neq 0$ gives $a' \neq 0$, and $b a' = b' a$ is the hypothesis. $\square$

The field axioms then follow from the ring axioms of $\mathbb{Z}$ by computation on representatives, and $n \mapsto n / 1$ is an injective ring map $\mathbb{Z} \to \mathbb{Q}$.

**Theorem (Lowest terms).** Each class has exactly one member in lowest terms.

*Proof.* Existence. Let $(c, d)$ be a member. If $d < 0$, replace it by $(-c, -d)$. Let $g = \gcd(c, d) > 0$, $a = c / g$ and $b = d / g$. Then $b > 0$ and $a d = b c$. A common divisor $e > 0$ of $a$ and $b$ gives the common divisor $e g$ of $c$ and $d$, so $e = 1$.

Uniqueness. Let $(a, b)$ and $(a', b')$ be two members in lowest terms. Then $a b' = a' b$. So $b \mid a b'$. Since $\gcd(b, a) = 1$, Euclid's lemma in its form for coprime numbers gives $b \mid b'$. In the same way $b' \mid b$. Both are positive, so $b = b'$. Then $a b = a' b$ and $b \neq 0$ give $a = a'$. $\square$

**Theorem (Numerator and denominator of a fraction).** Let $a, b \in \mathbb{Z}$ with $b \neq 0$, and let $q = a / b$ with numerator $n$ and denominator $d$. Then $d \mid b$ and $n \mid a$. If $b > 0$ and $\gcd(a, b) = 1$, then $n = a$ and $d = b$.

*Proof.* By the proof of the theorem on lowest terms, $(n, d) = (\pm a / g, |b| / g)$ with $g = \gcd(a, b)$, where the sign is the sign of $b$. So $b = \pm g d$ and $a = \pm g n$, and both divisibilities hold. If $b > 0$ and $\gcd(a, b) = 1$, then $(a, b)$ is in lowest terms, and the uniqueness part gives $(n, d) = (a, b)$. $\square$

For $b = 0$ the fraction is the junk value $0 / 1$. Then $d \mid b$ still holds, but $n \mid a$ fails for $a \neq 0$.

::: mathlib
`Rat.den_dvd` · `Mathlib.Data.Rat.Lemmas`

The statement is `↑(Rat.divInt a b).den ∣ b`, with no hypothesis on `b`. The lemma `Rat.num_dvd` has the hypothesis `b ≠ 0`.

<?decl Rat.den_dvd?>
:::

::: mathlib
`Rat.num_div_eq_of_coprime` · `Mathlib.Data.Rat.Lemmas`

For `0 < b` and `a.natAbs.Coprime b.natAbs`, `Rat.num_div_eq_of_coprime` gives `(a / b : ℚ).num = a`, and `Rat.den_div_eq_of_coprime` gives `((a / b : ℚ).den : ℤ) = b`. They read the numerator of a fraction with variables.

<?decl Rat.num_div_eq_of_coprime?>
:::

**Proposition (Integers among the rationals).** A rational number $q$ is in the image of $\mathbb{Z}$ if and only if its denominator is $1$.

*Proof.* If the denominator is $1$, then $q = n / 1$ is the image of its numerator $n$. Conversely, if $q = m / 1$ for some $m \in \mathbb{Z}$, then $(m, 1)$ is in lowest terms, so it is the member of $q$ in lowest terms, and the denominator is $1$. $\square$

::: mathlib
`Rat.den_eq_one_iff` · `Mathlib.Data.Rat.Defs`

The statement is `r.den = 1 ↔ ↑r.num = r`, with the cast `Int.cast : ℤ → ℚ`.

<?decl Rat.den_eq_one_iff?>
:::

**Theorem (ℚ is denumerable).** There is a bijection from $\mathbb{Q}$ onto $\mathbb{N}$.

*Proof.* First step: an injection. For $q \in \mathbb{Q}$ with numerator $n$ and denominator $d$, put $c(q) = 2^{\lvert n \rvert} 3^{d} 5^{e}$, with $e = 1$ if $n < 0$ and $e = 0$ otherwise. If $c(q) = c(q')$, then the uniqueness of the prime factorization (Chapter 2, Section 2) gives the same exponents of $2$, $3$ and $5$. So $q$ and $q'$ have the same denominator, the same absolute value of the numerator and the same sign, and the theorem on lowest terms gives $q = q'$. So $c$ is a bijection from $\mathbb{Q}$ onto its image $S \subseteq \mathbb{N}$.

Second step: $S$ is infinite. The integers $m \geq 0$ give the distinct values $c(m) = 2^m \cdot 3$, and they are all in $S$. So $S$ has no greatest element.

Third step: an infinite set $S \subseteq \mathbb{N}$ is in bijection with $\mathbb{N}$. Define $u(0)$ as the least element of $S$, and $u(k + 1)$ as the least element of $S$ greater than $u(k)$. This element exists by the well ordering principle, because $S$ has no greatest element. Then $u(k) < u(k + 1)$, so $u$ is strictly increasing and injective. For surjectivity, let $s \in S$. Since $u$ is strictly increasing, $u(s) \geq s$. Let $j$ be the least number with $u(j) \geq s$. If $j = 0$, then $u(0) \leq s$ because $u(0)$ is the least element of $S$, so $u(0) = s$. If $j > 0$, then $u(j - 1) < s$, so $s$ is an element of $S$ greater than $u(j - 1)$. Thus $u(j) \leq s$ by the choice of $u(j)$, and $u(j) = s$. So $u : \mathbb{N} \to S$ is a bijection.

The composite of $c$ and the inverse of $u$ is a bijection from $\mathbb{Q}$ onto $\mathbb{N}$. $\square$

::: mathlib
`Rat.instDenumerable` · `Mathlib.Data.Rat.Denumerable`

The class `Denumerable α` gives a bijection `Denumerable.eqv α : α ≃ ℕ`. This instance is `Denumerable.ofEncodableOfInfinite ℚ`. It uses the injection `Rat.instEncodable`, which codes the numerator and the denominator, and the fact that `ℚ` is `Infinite`. The third step of the proof is `Nat.Subtype.denumerable`, the enumeration of an infinite subset of `ℕ` in increasing order.

<?decl Rat.instDenumerable?>
:::

### Examples

**Example (Lowest terms).** For $6 / 4$, $\gcd(6, 4) = 2$, so the numerator is $3$ and the denominator is $2$. For $6 / -4$, change the signs first: the numerator is $-3$ and the denominator is $2$.

<?lean MathlibHandbook/V02/C04/Examples.lean#num_den?>

**Example (A sum).** The formula gives $\frac{1}{6} + \frac{1}{10} = \frac{16}{60}$. The gcd of $16$ and $60$ is $4$, so the sum in lowest terms is $\frac{4}{15}$. The formula does not give lowest terms, so Lean reduces after each operation.

**Example (Two ways to make a fraction).**

<?lean MathlibHandbook/V02/C04/Examples.lean#mkRat?>

**Example (Numerator over denominator).** The lemma `Rat.num_div_den` is in `Mathlib.Algebra.Ring.Rat`, because the division is the division of the field.

<?lean MathlibHandbook/V02/C04/Examples.lean#num_div_den?>

**Example (An integer).**

<?lean MathlibHandbook/V02/C04/Examples.lean#den_eq_one?>

**Counterexample (The relation needs b ≠ 0).** With the pairs $(a, 0)$, $(1, 0) \sim (0, 0)$ and $(0, 0) \sim (0, 1)$, but $(1, 0) \not\sim (0, 1)$. So the relation is not transitive. The step from $d (a f - b e) = 0$ fails for $d = 0$.

**Example (The cast of ℚ≥0).**

<?lean MathlibHandbook/V02/C04/Examples.lean#nnrat?>

**Example (The first rationals of the enumeration).** The code of $0$ is $c(0) = 3$, the code of $-1$ is $2 \cdot 3 \cdot 5 = 30$, and the code of $\frac{1}{2}$ is $2 \cdot 3^2 = 18$. The numbers $9 = 3^2$ and $36 = 2^2 3^2$ are not codes, because $\frac{0}{2}$ and $\frac{2}{2}$ are not in lowest terms. The elements of $S$ up to $30$ are $3, 6, 12, 18, 24, 30$. So the bijection of the proof sends $0, 1, 2, \frac{1}{2}, 3, -1$ to $0, 1, 2, 3, 4, 5$.

**Counterexample (No bijection keeps the order).** No bijection $f : \mathbb{Q} \to \mathbb{N}$ is increasing. The set $\mathbb{N}$ has a least element $0$. If $f$ were increasing, then $f^{-1}(0)$ would be a least element of $\mathbb{Q}$. But for each $q \in \mathbb{Q}$, the number $q - 1$ is less than $q$. So each bijection, also the one of the proof, mixes up the order.

### The library around it

The structure `Rat` and the functions `mkRat` and `Rat.divInt` are in the core of Lean. Mathlib adds `Mathlib.Data.Rat.Init` with `NNRat`, `Mathlib.Data.Rat.Defs` with the basic lemmas (`Rat.den_ne_zero`, `Rat.num_ne_zero`, `Rat.add_divInt`), and `Mathlib.Data.Rat.Lemmas` with the divisibility lemmas. The field structure is `Rat.instField`, and `Rat.isFractionRing : IsFractionRing ℤ ℚ` connects `ℚ` to the general field of fractions. The tactic `norm_num` proves equations of rational literals.

Three modules extend `Mathlib.Data.NNRat.Defs` on the type `ℚ≥0`. `Mathlib.Data.NNRat.Lemmas` has the recursor `NNRat.rec`, which proves a statement for each $q \geq 0$ from the case $m / n$ with $m, n \in \mathbb{N}$. It has the formulas `NNRat.mul_num` and `NNRat.mul_den` for the numerator and the denominator of a product, which divide by $\gcd(n_1 n_2, d_1 d_2)$, and the lemmas `Rat.toNNRat_div` and `Rat.toNNRat_inv` for the map $\mathbb{Q} \to \mathbb{Q}_{\geq 0}$, $q \mapsto \max(q, 0)$. `Mathlib.Data.NNRat.BigOperators` moves the cast through finite sums and products: `NNRat.cast_sum` and `NNRat.cast_prod` hold in each division semiring of characteristic zero, and `NNRat.toNNRat_sum_of_nonneg` needs terms $\geq 0$. `Mathlib.Data.NNRat.Encodable` gives the instance `NNRat.instEncodable`, so `ℚ≥0` is countable.

The type `Dyadic` of the core of Lean holds the dyadic rationals $m \cdot 2^{k}$ with $m, k \in \mathbb{Z}$, with the map `Dyadic.toRat` to `ℚ`. `Mathlib.Data.Dyadic.Basic` makes it an ordered commutative ring with the instances `Dyadic.instLinearOrder`, `Dyadic.instCommRing_1` and `Dyadic.instIsStrictOrderedRing`, and it gives the cast lemmas `Dyadic.natCast_add`, `Dyadic.intCast_neg` and `Dyadic.toRat_ofNat`. The module `Mathlib.Data.Dyadic` is only a deprecated import.

The module `Mathlib.Data.Rat.Encodable` gives the instance `Rat.instEncodable`: a rational number is coded by its numerator and its denominator, so `ℚ` is countable. The module `Mathlib.Data.Rat.Denumerable` makes this a bijection with `ℕ`, as `Rat.instDenumerable`. In `Mathlib.Data.Rat.Squarefree`, the lemma `Rat.sq_mul_squarefree_unique` says that the squarefree part of a rational number is unique: if $d_1, d_2 \in \mathbb{Z}$ are squarefree, $r_1 \ne 0$ and $r_1^2 d_1 = r_2^2 d_2$, then $d_1 = d_2$.

### Exercises

1. (A) Give the values of `(0 : ℚ).den`, `(-3 / 6 : ℚ).num`, `mkRat 5 0` and `Rat.toNNRat (-2)` in Mathlib. *Hint.* Use lowest terms and the junk values.
2. (A) Compute $\frac{5}{12} - \frac{7}{18}$ in lowest terms, first with the formula of the definition and then with $\gcd(12, 18)$. *Hint.* The result has denominator $36$.
3. (B) Show that the product of two fractions in lowest terms $\frac{a}{b}$ and $\frac{c}{d}$ is in lowest terms if $\gcd(a, d) = \gcd(c, b) = 1$. *Hint.* A prime that divides $a c$ and $b d$ divides one factor of each.
4. (B) Show that the map from `ℚ≥0` to `ℚ` is injective and keeps the order. *Hint.* A subtype has equality of the values.
5. (L) Prove that $1/2 + 1/3 = 5/6$ in `ℚ`. The solution is `half_add_third`.
6. (L) Prove that a rational number with denominator $1$ is the cast of an integer. The solution is `den_of_den_eq_one`.
7. (L) Prove that the product of two terms of `ℚ≥0` is not negative in `ℚ`. The solution is `nnrat_mul_nonneg`.
8. (B) Find the next three elements of $S$ after $30$, and the rationals that they code. *Hint.* Test the numbers $2^a 3^b 5^e$ with $b \geq 1$ in increasing order.
9. (B) Prove with the method of the theorem that $\mathbb{Z} \times \mathbb{Z}$ is denumerable. *Hint.* Use four primes, two of them for the signs.

### Notes and history

Egyptian and Babylonian texts compute with fractions. The field of fractions of an integral domain is the general form of the construction. The structure in lowest terms is the choice of the core of Lean, because it makes computation fast and equality decidable.

### Reference

<?reference?>
