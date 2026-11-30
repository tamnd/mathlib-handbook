---
title: Fermat's last theorem for the exponent three
kind: theory
modules:
  - Mathlib.NumberTheory.FLT.Three
  - Mathlib.NumberTheory.NumberField.Cyclotomic.Three
explains:
  E3: [fermatLastTheoremThree]
  E1: auto
families: []
requires: [V02.C02, V06.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Fermat's last theorem for the exponent three

### Overview

Section 1 of this chapter proved Fermat's last theorem for the exponent $4$ by descent on the integers. The exponent $3$ needs a larger ring. The sum of two cubes factors over the integers only as $a^3 + b^3 = (a + b)(a^2 - ab + b^2)$, and the second factor does not split further. Over the ring $\mathbb{Z}[\omega]$, where $\omega$ is a primitive cube root of unity, it splits into linear factors:
$$a^3 + b^3 = (a + b)(a + \omega b)(a + \omega^2 b).$$
This ring has unique factorization, so the method of Section 1 works: coprime factors of a cube are cubes up to units.

The proof has two cases. If $3$ divides none of $a, b, c$, then a computation modulo $9$ is sufficient. If $3$ divides one of them, the proof is a descent on the power of the prime $\lambda = \omega - 1$ that divides $c$. The descent does not stay inside the equation $a^3 + b^3 = c^3$: it produces equations $a^3 + b^3 = u c^3$ with a unit $u$. So the proof treats this more general equation from the start.

### Definitions

**Definition (Eisenstein integers).** Let $\omega$ be a complex number with $\omega^2 + \omega + 1 = 0$, so $\omega^3 = 1$ and $\omega \ne 1$. The *Eisenstein integers* are the ring $\mathbb{Z}[\omega] = \{x + y\omega \mid x, y \in \mathbb{Z}\}$. The *norm* of $\alpha = x + y\omega$ is
$$N(\alpha) = \alpha \bar\alpha = x^2 - xy + y^2,$$
where $\bar\omega = \omega^2$ is the complex conjugate. The norm is multiplicative and $N(\alpha) = 0$ only for $\alpha = 0$. Put $\lambda = \omega - 1$.

**Example.** $N(\omega) = 1$, $N(2) = 4$ and $N(\lambda) = 1 + 1 + 1 = 3$. Also $\lambda^2 = \omega^2 - 2\omega + 1 = -3\omega$, so $3 = -\omega^2 \lambda^2$ is a unit times $\lambda^2$.

**Example.** The factorization above follows from $(a + \omega b)(a + \omega^2 b) = a^2 + (\omega + \omega^2) ab + \omega^3 b^2 = a^2 - ab + b^2$. For $a = 2$ and $b = 1$ it reads $9 = 3 \cdot (2 + \omega)(2 + \omega^2)$, and $2 + \omega$ has norm $4 - 2 + 1 = 3$.

In Mathlib the ring is the ring of integers `NumberField.RingOfIntegers K` of a cyclotomic extension `K` of $\mathbb{Q}$ of order $3$, such as `CyclotomicField 3 ℚ`. The element $\omega$ is `hζ.toInteger` for a primitive root `hζ : IsPrimitiveRoot ζ 3`, and the proofs write $\lambda$ as `hζ.toInteger - 1`.

### Theorems and proofs

**Lemma (Arithmetic of the Eisenstein integers).** The following hold.

1. $\mathbb{Z}[\omega]$ is a Euclidean domain for the norm, so it is a principal ideal domain and has unique factorization.
2. The units are the six elements $\pm 1, \pm \omega, \pm \omega^2$.
3. $\lambda$ is prime, and each element is congruent to $0$, $1$ or $-1$ modulo $\lambda$.
4. For $n \in \mathbb{Z}$, $\lambda \mid n$ if and only if $3 \mid n$. In particular $\lambda \nmid 2$.

*Proof.* (1) Let $\alpha, \beta \in \mathbb{Z}[\omega]$ with $\beta \ne 0$. In the field $\mathbb{Q}(\omega)$ write $\alpha / \beta = r + s\omega$, and let $m, n$ be the integers nearest to $r, s$. Then $\varepsilon = \alpha/\beta - (m + n\omega) = e_1 + e_2\omega$ with $|e_1|, |e_2| \le \frac12$, so $N(\varepsilon) = e_1^2 - e_1 e_2 + e_2^2 \le \frac34 < 1$. Hence $\rho = \alpha - (m + n\omega)\beta$ satisfies $N(\rho) = N(\varepsilon) N(\beta) < N(\beta)$.

(2) A unit $u$ has $N(u) N(u^{-1}) = 1$, so $N(u) = 1$. From $4(x^2 - xy + y^2) = (2x - y)^2 + 3y^2 = 4$ follows $y \in \{0, \pm 1\}$, and the six solutions are the six elements of the list.

(3) If $\lambda = \alpha\beta$, then $N(\alpha) N(\beta) = 3$, so one factor has norm $1$ and is a unit. So $\lambda$ is irreducible, hence prime by (1). Since $\omega \equiv 1 \pmod \lambda$, $x + y\omega \equiv x + y \pmod \lambda$, and $3 = -\omega^2\lambda^2 \equiv 0$, so every element is congruent to $0$, $1$ or $-1$.

(4) If $3 \mid n$, then $\lambda \mid n$, since $\lambda \mid 3$. If $\lambda \mid n$, then $3 = N(\lambda)$ divides $N(n) = n^2$, so $3 \mid n$. $\square$

**Lemma (Cubes modulo $\lambda^4$).** If $\lambda \nmid x$, then $x^3 \equiv 1$ or $x^3 \equiv -1 \pmod{\lambda^4}$.

*Proof.* By part (3) of the lemma, $x \equiv \pm 1 \pmod \lambda$. Replace $x$ by $-x$ if necessary, so that $x = 1 + \lambda t$. Then $x - \omega = \lambda t - \lambda = \lambda(t - 1)$, and $x - \omega^2 = \lambda t + (1 - \omega^2) = \lambda(t + \omega^2)$, since $1 - \omega^2 = -\lambda(1 + \omega) = \lambda\omega^2$. So
$$x^3 - 1 = (x - 1)(x - \omega)(x - \omega^2) = \lambda^3\, t(t - 1)(t + \omega^2).$$
Since $\omega^2 \equiv 1 \pmod \lambda$, the product $t(t - 1)(t + \omega^2)$ is congruent to $t(t - 1)(t + 1)$, which is $0$ modulo $\lambda$, because $t$ is congruent to $0$, $1$ or $-1$. $\square$

**Lemma (Units congruent to integers).** Let $u$ be a unit with $u \equiv n \pmod{\lambda^2}$ for some $n \in \mathbb{Z}$. Then $u = 1$ or $u = -1$.

*Proof.* Since $\lambda^2$ is $3$ times a unit, $3 \mid u - n$ in $\mathbb{Z}[\omega]$. An element $x + y\omega$ is divisible by $3$ if and only if $3 \mid x$ and $3 \mid y$. For $u = \pm\omega$, the element $u - n = -n \pm \omega$ has coefficient $\pm 1$ at $\omega$. For $u = \pm\omega^2 = \mp 1 \mp \omega$, the coefficient at $\omega$ is $\mp 1$. So $u \ne \pm\omega, \pm\omega^2$, and part (2) of the lemma leaves $u = \pm 1$. $\square$

This lemma is the special case of Kummer's lemma that the descent needs.

**Proposition (First case).** If $a, b, c \in \mathbb{Z}$ and $3 \nmid abc$, then $a^3 + b^3 \ne c^3$.

*Proof.* If $3 \nmid n$, then $n \equiv \pm 1, \pm 2, \pm 4 \pmod 9$, and $n^3 \equiv \pm 1 \pmod 9$: indeed $1^3 = 1$, $2^3 = 8 \equiv -1$ and $4^3 = 64 \equiv 1$. So $a^3 + b^3 \in \{-2, 0, 2\}$ modulo $9$, but $c^3 \in \{-1, 1\}$ modulo $9$. $\square$

**Proposition (Reduction).** Suppose that there are no integers $a, b, c$ with $c \ne 0$, $3 \nmid a$, $3 \nmid b$, $3 \mid c$, $\gcd(a, b) = 1$ and $a^3 + b^3 = c^3$. Then Fermat's last theorem holds for the exponent $3$.

*Proof.* Let $a^3 + b^3 = c^3$ with nonzero integers. Divide by the cube of $\gcd(a, b, c)$, so that $\gcd(a, b, c) = 1$. Then $a, b, c$ are pairwise coprime: a prime that divides two of them divides the cube of the third. By the first case, $3$ divides one of them, and exactly one. Write the equation as $a^3 + b^3 + (-c)^3 = 0$. This form is symmetric, and $(-x)^3 = -x^3$, so the term that $3$ divides can be moved to the right side: for example, if $3 \mid a$, then $b^3 + (-c)^3 = (-a)^3$. The result is an equation of the excluded form. $\square$

**Definition (Solution).** A *solution* is a tuple $(a, b, c, u)$ with $a, b, c \in \mathbb{Z}[\omega]$ and a unit $u$ such that
$$a^3 + b^3 = u c^3, \quad c \ne 0, \quad \lambda \nmid a, \quad \lambda \nmid b, \quad \lambda \mid c,$$
and $a, b$ are coprime. Its *multiplicity* is the exponent $m \ge 1$ of the highest power of $\lambda$ that divides $c$.

By part (4) of the arithmetic lemma, the integers $a, b, c$ of the reduction give a solution with $u = 1$. Integers with $\gcd(a, b) = 1$ are coprime in $\mathbb{Z}[\omega]$, since $ra + sb = 1$ for some $r, s \in \mathbb{Z}$. So the theorem follows from the next one.

**Theorem (No solutions).** There is no solution.

*Proof.* Let $(a, b, c, u)$ be a solution of multiplicity $m$. The proof constructs a solution of multiplicity $m - 1$. Then a solution of the least multiplicity gives a contradiction.

*Step 1: $m \ge 2$.* By the lemma on cubes, $a^3 \equiv \pm 1$ and $b^3 \equiv \pm 1 \pmod{\lambda^4}$, and $\lambda^3$ divides $uc^3$. If $a^3 \equiv b^3 \equiv 1$, then $2 \equiv a^3 + b^3 \equiv 0 \pmod{\lambda^3}$, against $\lambda \nmid 2$. The case $a^3 \equiv b^3 \equiv -1$ is the same. So $a^3 + b^3 \equiv 0 \pmod{\lambda^4}$, hence $\lambda^4 \mid c^3$, so $3m \ge 4$ and $m \ge 2$.

*Step 2: $\lambda^2 \mid a + b$ after a change of $b$.* Consider the three factors $a + b$, $a + \omega b$, $a + \omega^2 b$ of $uc^3$. Their differences are $\lambda b$, $\lambda(1 + \omega) b$ and $\omega\lambda b$, so they are congruent modulo $\lambda$. Since $\lambda$ divides their product, it divides each of them. The sum of the three multiplicities is $3m \ge 6$, so $\lambda^2$ divides one factor. Replace $b$ by $\omega b$ or $\omega^2 b$: this permutes the three factors, and it keeps the equation, since $(\omega b)^3 = b^3$, and the other conditions. So $\lambda^2 \mid a + b$.

*Step 3: the factors.* Now $a + \omega b = (a + b) + \lambda b$ and $a + \omega^2 b = (a + b) + \lambda(1 + \omega) b$, where $1 + \omega = -\omega^2$ is a unit. Since $\lambda^2 \mid a + b$ and $\lambda \nmid b$, these two factors are divisible by $\lambda$ but not by $\lambda^2$. So the multiplicity of $\lambda$ in $a + b$ is $3m - 2$, and
$$a + b = \lambda^{3m - 2} x, \quad a + \omega b = \lambda y, \quad a + \omega^2 b = \lambda z, \quad c = \lambda^m w,$$
with $\lambda \nmid x, y, z, w$. The equation becomes $\lambda^{3m} xyz = u \lambda^{3m} w^3$, so $xyz = u w^3$.

*Step 4: $x, y, z$ are pairwise coprime.* Let $p$ be a prime that divides two of them. Then $p$ is not associated to $\lambda$, and $p$ divides two of the factors $a + \omega^i b$ and $a + \omega^j b$ with $i \ne j$. It divides their difference $(\omega^i - \omega^j) b$ and the combination $\omega^j (a + \omega^i b) - \omega^i (a + \omega^j b) = (\omega^j - \omega^i) a$. The element $\omega^i - \omega^j$ is a unit times $\lambda$, so $p \mid a$ and $p \mid b$, against the coprimality of $a$ and $b$.

*Step 5: cubes.* By unique factorization, coprime elements whose product is a unit times a cube are each a unit times a cube. So $x = u_1 X^3$, $y = u_2 Y^3$ and $z = u_3 Z^3$ with units $u_1, u_2, u_3$. Here $X \ne 0$, and $\lambda \nmid X, Y, Z$.

*Step 6: a new equation.* Since $1 + \omega + \omega^2 = 0$ and $\omega^4 = \omega$,
$$(a + b) + \omega(a + \omega b) + \omega^2(a + \omega^2 b) = (1 + \omega + \omega^2)\, a + (1 + \omega^2 + \omega^4)\, b = 0.$$
So $\lambda^{3m - 2} u_1 X^3 + \omega\lambda u_2 Y^3 + \omega^2 \lambda u_3 Z^3 = 0$. Divide by $\omega\lambda u_2$:
$$Y^3 + u_4 Z^3 = u_5 \big(\lambda^{m - 1} X\big)^3, \qquad u_4 = \omega u_3 u_2^{-1}, \quad u_5 = -\omega^2 u_1 u_2^{-1}.$$

*Step 7: $u_4 = \pm 1$.* Since $m \ge 2$, the right side is divisible by $\lambda^3$. By the lemma on cubes, $Y^3 \equiv \varepsilon_1$ and $Z^3 \equiv \varepsilon_2 \pmod{\lambda^4}$ with $\varepsilon_1, \varepsilon_2 \in \{1, -1\}$. So $\varepsilon_1 + u_4 \varepsilon_2 \equiv 0 \pmod{\lambda^2}$, that is $u_4 \equiv -\varepsilon_1\varepsilon_2 \pmod{\lambda^2}$. The lemma on units gives $u_4 = \pm 1$, so $u_4 Z^3 = (u_4 Z)^3$.

*Step 8: the smaller solution.* The tuple $(Y, u_4 Z, \lambda^{m - 1} X, u_5)$ is a solution. The equation is step 6. The element $\lambda^{m - 1} X$ is not zero, and $\lambda$ divides it since $m \ge 2$. Also $\lambda \nmid Y$ and $\lambda \nmid u_4 Z$, and $Y, Z$ are coprime because $y, z$ are coprime. Its multiplicity is $m - 1$, since $\lambda \nmid X$. $\square$

**Theorem (Fermat's last theorem for the exponent three).** If $a, b, c$ are nonzero natural numbers, then $a^3 + b^3 \ne c^3$.

*Proof.* By the reduction, it suffices to exclude integer solutions with $3 \mid c$ and the other conditions. They give a solution in $\mathbb{Z}[\omega]$, and the theorem on no solutions excludes it. $\square$

::: mathlib
`fermatLastTheoremThree` · `Mathlib.NumberTheory.FLT.Three`

The statement is `FermatLastTheoremFor 3`. The proof in the library has the same structure as the proof above. It works in the ring of integers of `CyclotomicField 3 ℚ`, which is a principal ideal domain by `IsCyclotomicExtension.Rat.three_pid`. The first case is a computation in `ZMod 9` by `decide`. The reduction uses `fermatLastTheoremFor_iff_int` and `fermatLastTheoremWith_of_fermatLastTheoremWith_coprime`. The structures for the solutions and the steps of the descent are private to the file. The descent takes a solution of the least multiplicity and constructs a smaller one, as in steps 1 to 8.

<?decl fermatLastTheoremThree?>
:::

### Examples

**Example (Near misses).** The identity $9^3 + 10^3 = 12^3 + 1$ shows that $9^3 + 10^3$ misses a cube by $1$. Here $3 \mid 9 \cdot 10 \cdot 12$, so the first case does not apply, and the descent is necessary. Also $6^3 = 3^3 + 4^3 + 5^3$: a cube can be a sum of three cubes.

**Example (The first case modulo $9$).** For $a = 1$ and $b = 2$, $a^3 + b^3 = 9 \equiv 0 \pmod 9$, and for $a = b = 1$, $a^3 + b^3 = 2$. Neither value is $\pm 1$ modulo $9$, so neither sum is the cube of an integer prime to $3$. Indeed $9$ and $2$ are not cubes.

**Example (Cubes modulo $\lambda^4$).** Take $x = 2$, so $x \equiv -1 \pmod \lambda$. Then $x^3 + 1 = 9 = 3^2 = \omega^4 \lambda^4$, so $x^3 \equiv -1 \pmod{\lambda^4}$, as the lemma says. For $x = 1 + \lambda = \omega$, $x^3 - 1 = 0$.

**Example (The units).** The six units $\pm 1, \pm\omega, \pm\omega^2$ are the sixth roots of unity. The unit $\omega = 1 + \lambda$ is not congruent to an integer modulo $\lambda^2$: if $1 + \lambda \equiv n$, then $\lambda \equiv n - 1 \pmod{\lambda^2}$, so $\lambda \mid n - 1$ and $3 \mid n - 1$, hence $\lambda^2 \mid n - 1$ and $\lambda^2 \mid \lambda$, a contradiction.

### The library around it

- `FermatLastTheoremFor` and `FermatLastTheoremWith`: the statements of Fermat's last theorem for one exponent, over $\mathbb{N}$ and over a semiring. Section 1 of this chapter treats them.
- `fermatLastTheoremFor_iff_int`: the statement over $\mathbb{N}$ is equivalent to the statement over $\mathbb{Z}$.
- `fermatLastTheoremWith_of_fermatLastTheoremWith_coprime`: it suffices to exclude solutions with $\gcd(a, b, c) = 1$.
- `IsCyclotomicExtension.Rat.three_pid`: the ring of integers of a cyclotomic field of order $3$ is a principal ideal domain.
- `IsCyclotomicExtension.Rat.Three.Units.mem`: the units are the six elements of the list.
- `IsCyclotomicExtension.Rat.Three.eta_sq`: the relation $\omega^2 = -\omega - 1$.
- `IsCyclotomicExtension.Rat.Three.lambda_dvd_or_dvd_sub_one_or_dvd_add_one`: every element is congruent to $0$, $1$ or $-1$ modulo $\lambda$.
- `IsCyclotomicExtension.Rat.Three.lambda_pow_four_dvd_cube_sub_one_or_add_one_of_lambda_not_dvd`: the lemma on cubes modulo $\lambda^4$.
- `IsPrimitiveRoot.zeta_sub_one_prime'`: $\zeta - 1$ is prime in the ring of integers of a cyclotomic field of prime order.
- `exists_associated_pow_of_associated_pow_mul`: if the coprime elements $a$ and $b$ have a product associated to a $k$th power, then $a$ is associated to a $k$th power. This is step 5.
- `fermatLastTheoremFour` and `FermatLastTheorem.of_odd_primes`: with the theorem of this section, Fermat's last theorem holds for every exponent that is divisible by $3$ or by $4$.

### Exercises

1. (A) Check the factorization $a^3 + b^3 = (a + b)(a + \omega b)(a + \omega^2 b)$ for $a = 3$ and $b = -1$, and compute the norms of the three factors.
2. (A) Show that $n^3 \equiv 0, 1$ or $-1 \pmod 9$ for every integer $n$, and find the integers $k$ modulo $9$ that are not a sum of two cubes modulo $9$.
3. (A) Show that the norm $N(x + y\omega) = x^2 - xy + y^2$ is multiplicative, with the formula $N(\alpha) = \alpha\bar\alpha$.
4. (B) Show that $2$ is prime in $\mathbb{Z}[\omega]$. Hint: an element of norm $2$ does not exist, since $(2x - y)^2 + 3y^2 = 8$ has no integer solution.
5. (B) In step 2 of the proof, check that the replacement of $b$ by $\omega b$ maps the three factors $a + b$, $a + \omega b$, $a + \omega^2 b$ to $a + \omega b$, $a + \omega^2 b$, $a + b$.
6. (B) Let $a, b, c$ be integers with $3 \nmid ab$, $3 \mid c$ and $a^3 + b^3 = c^3$. Show that $3 \mid a + b$, that $3$ divides $a^2 - ab + b^2$ exactly once, and that $9 \mid a + b$. Hint: $a^2 - ab + b^2 = (a + b)^2 - 3ab$.
7. (C) Show that the lemma on units fails modulo $\lambda$: find a unit $u \ne \pm 1$ that is congruent to an integer modulo $\lambda$.
8. (C) Show that the descent of the proof also excludes the equation $a^3 + b^3 = u c^3$ for every unit $u$, when $\lambda \nmid a$, $\lambda \nmid b$ and $\lambda \mid c$. Explain why the library does not need a separate first case for this equation.

### Notes and history

The proof of this section is the classical proof with the Eisenstein integers. The Mathlib file follows the lecture notes of Hindry on arithmetic, which the module docstring cites. The structure of the descent, with the multiplicity of $\lambda$ and the general unit $u$, is the same in the library and in the text above. The library proves the first case only over the integers. The second case is proved for the general equation with a unit, because the descent changes the unit at each step.

The method works for every regular prime $p$, with the ring $\mathbb{Z}[\zeta_p]$ in place of $\mathbb{Z}[\omega]$. That ring does not have unique factorization in general, and the proof uses ideals and the class number instead. Chapter 8 of this volume studies cyclotomic fields and their rings of integers. The library has no proof for regular primes and no proof of Fermat's last theorem for all exponents. The exponents that it covers are $3$, $4$ and their multiples.

### Reference

<?reference?>
