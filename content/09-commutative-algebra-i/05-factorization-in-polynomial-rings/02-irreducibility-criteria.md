---
title: Irreducibility criteria
kind: theory
modules:
  - Mathlib.RingTheory.Polynomial.Eisenstein.Basic
  - Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
  - Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
  - Mathlib.RingTheory.Polynomial.RationalRoot
  - Mathlib.RingTheory.Polynomial.ScaleRoots
  - Mathlib.RingTheory.Polynomial.IntegralNormalization
  - Mathlib.RingTheory.Polynomial.Selmer
  - Mathlib.RingTheory.Polynomial.Morse
  - Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
explains:
  E3: [Polynomial.IsEisensteinAt, Polynomial.IsEisensteinAt.irreducible, Polynomial.Monic.irreducible_of_irreducible_map, num_dvd_of_is_root, Polynomial.irreducible_of_eisenstein_criterion, den_dvd_of_is_root, isInteger_of_is_root_of_monic, Polynomial.cyclotomic]
  E2: [Polynomial.isEisensteinAt_iff, Polynomial.generalizedEisenstein, Polynomial.Monic.isEisensteinAt_of_mem_of_notMem, Polynomial.IsWeaklyEisensteinAt, cyclotomic_comp_X_add_one_isEisensteinAt, Polynomial.cyclotomic_prime, Polynomial.cyclotomic.irreducible_rat, Polynomial.irreducible_of_degree_le_three_of_not_isRoot, Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three, Polynomial.taylor, Polynomial.taylor_apply, Polynomial.taylor_mul]
  E1: [Polynomial.Monic.irreducible_of_irreducible_map_of_isPrime_nilradical, Polynomial.IsPrimitive.irreducible_of_irreducible_map_of_injective, Polynomial.map, Polynomial.IsPrimitive]
families: []
requires: [V06.C05, V06.C06, V09.C01]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Irreducibility criteria

### Overview

Section 1 turns irreducibility over $\mathbb{Q}$ into irreducibility over $\mathbb{Z}$. This section gives three tests for it. The rational root test finds the factors of degree $1$. Reduction modulo a prime moves the question to the finite field $\mathbb{F}_p$. The criterion of Eisenstein treats polynomials of a special shape, which a change of variable $X \mapsto X + a$ often gives. The tests are sufficient and not necessary: $X^4 + 1$ is irreducible over $\mathbb{Q}$ and reducible modulo every prime.

### Definitions

Throughout, $R$ is a domain with field of fractions $K$. For a ring homomorphism $\varphi \colon R \to S$ and $f = \sum a_i X^i$ write $\varphi(f) = \sum \varphi(a_i) X^i \in S[X]$, a ring homomorphism in $f$.

**Definition (Eisenstein polynomial).** Let $P$ be an ideal of $R$. A polynomial $f = a_n X^n + \dots + a_0 \in R[X]$ of degree $n$ is Eisenstein at $P$ if

1. $a_n \notin P$,
2. $a_i \in P$ for $0 \le i < n$,
3. $a_0 \notin P^2$.

For $R = \mathbb{Z}$ and $P = (p)$ the conditions read: $p \nmid a_n$, $p \mid a_i$ for $i < n$, and $p^2 \nmid a_0$.

::: mathlib
`Polynomial.IsEisensteinAt` · `Mathlib.RingTheory.Polynomial.Eisenstein.Basic`

`f.IsEisensteinAt P` is a structure with the three fields `leading : f.leadingCoeff ∉ P`, `mem : ∀ {n}, n < f.natDegree → f.coeff n ∈ P` and `notMem : f.coeff 0 ∉ P ^ 2`. See `isEisensteinAt_iff`, `IsWeaklyEisensteinAt` (only the second field) and, for monic `f`, `Monic.isEisensteinAt_of_mem_of_notMem`.

<?decl Polynomial.IsEisensteinAt?>
:::

The cyclotomic polynomials are the main test case for the criterion of Eisenstein. The polynomial $X^n - 1$ factors over $\mathbb{C}$ into linear factors $X - \zeta$, one for each $n$-th root of unity $\zeta$. The cyclotomic polynomial $\Phi_n$ collects the factors that belong to $n$ and to no smaller exponent.

**Definition (Cyclotomic polynomial).** Let $n \ge 1$. A complex number $\zeta$ is a primitive $n$-th root of unity if $\zeta^n = 1$ and $\zeta^k \ne 1$ for $0 < k < n$. The $n$-th cyclotomic polynomial is
$$\Phi_n = \prod_{\zeta \text{ primitive } n\text{-th root of unity}} (X - \zeta) \in \mathbb{C}[X].$$
The proposition on cyclotomic polynomials below shows that $\Phi_n$ is monic with integer coefficients. For a ring $R$, the polynomial $\Phi_n \in R[X]$ is the image of $\Phi_n \in \mathbb{Z}[X]$ under the ring homomorphism $\mathbb{Z} \to R$.

::: mathlib
`Polynomial.cyclotomic` · `Mathlib.RingTheory.Polynomial.Cyclotomic.Basic`

`Polynomial.cyclotomic n R` is defined for every ring `R`: it is the polynomial over $\mathbb{Z}$ whose image in $\mathbb{C}[X]$ is the product `Polynomial.cyclotomic' n ℂ`, mapped to `R`, and `Polynomial.map_cyclotomic_int` says that the two steps agree. By convention `Polynomial.cyclotomic_zero` gives $\Phi_0 = 1$. The product formula and the degree are `Polynomial.prod_cyclotomic_eq_X_pow_sub_one` and `Polynomial.natDegree_cyclotomic`.

<?decl Polynomial.cyclotomic?>
:::

### Theorems and proofs

**Theorem (Rational root test).** Let $R$ be a unique factorization domain and $f = a_n X^n + \dots + a_0 \in R[X]$ with $a_n \ne 0$. Let $r/s \in K$ be a root of $f$ with $r, s \in R$ coprime. Then $r \mid a_0$ and $s \mid a_n$. In particular a root in $K$ of a monic polynomial over $R$ lies in $R$.

*Proof.* Multiply $f(r/s) = 0$ by $s^n$:
$$a_n r^n + a_{n-1} r^{n-1} s + \dots + a_1 r s^{n-1} + a_0 s^n = 0.$$
Every term except $a_0 s^n$ is divisible by $r$, so $r \mid a_0 s^n$. The elements $r$ and $s^n$ have no common prime factor, so $r \mid a_0$. In the same way every term except $a_n r^n$ is divisible by $s$, so $s \mid a_n r^n$ and $s \mid a_n$. If $a_n = 1$, then $s$ is a unit and $r/s \in R$. $\square$

::: mathlib
`den_dvd_of_is_root` · `Mathlib.RingTheory.Polynomial.RationalRoot`

For a unique factorization domain `A` with a fraction field `K` (the class `IsFractionRing A K`) and `aeval r p = 0`, it gives `(IsFractionRing.den A r : A) ∣ p.leadingCoeff`. The pair `IsFractionRing.num A r` and `IsFractionRing.den A r` is a reduced fraction for `r`, so this is the statement $s \mid a_n$.

<?decl den_dvd_of_is_root?>
:::

::: mathlib
`isInteger_of_is_root_of_monic` · `Mathlib.RingTheory.Polynomial.RationalRoot`

For a monic `p` and a root `r : K` it gives `IsLocalization.IsInteger A r`, that is, `r` is the image of an element of `A`. This is the last sentence of the theorem.

<?decl isInteger_of_is_root_of_monic?>
:::

**Theorem (Reduction modulo a prime).** Let $R$ be a unique factorization domain, $\varphi \colon R \to F$ a ring homomorphism to a field, and $f \in R[X]$ primitive with $\varphi(a_n) \ne 0$ for the leading coefficient $a_n$. If $\varphi(f)$ is irreducible in $F[X]$, then $f$ is irreducible in $R[X]$ and in $K[X]$. For $R = \mathbb{Z}$: if $p \nmid a_n$ and $f \bmod p$ is irreducible in $\mathbb{F}_p[X]$, then $f$ is irreducible in $\mathbb{Q}[X]$.

*Proof.* As $\varphi(a_n) \ne 0$, $\deg \varphi(f) = n$, and $n \ge 1$ since $\varphi(f)$ is not a unit. Suppose $f = gh$ in $R[X]$ with $g, h$ not units. Neither factor is constant, because $f$ is primitive. The leading coefficients $b$ of $g$ and $c$ of $h$ satisfy $\varphi(b) \varphi(c) = \varphi(a_n) \ne 0$, so $\deg \varphi(g) = \deg g \ge 1$ and $\deg \varphi(h) = \deg h \ge 1$. Then $\varphi(f) = \varphi(g) \varphi(h)$ is a product of two non-units of $F[X]$, a contradiction. So $f$ is irreducible in $R[X]$, and in $K[X]$ by Section 1.

For $R = \mathbb{Z}$ and a polynomial $f$ that is not primitive, write $f = c \cdot f_0$ with $c = c(f)$. Since $c \mid a_n$ and $p \nmid a_n$, also $p \nmid c$. So $f_0 \bmod p$ is a unit multiple of $f \bmod p$ and is irreducible, and the leading coefficient of $f_0$ is not divisible by $p$. The first part shows that $f_0$ is irreducible in $\mathbb{Q}[X]$, and $f = c f_0$ with $c$ a unit of $\mathbb{Q}$. $\square$

::: mathlib
`Polynomial.Monic.irreducible_of_irreducible_map` · `Mathlib.Algebra.Polynomial.Eval.Irreducible`

The form in the library is `(φ : R →+* S) (f : R[X]) : f.Monic → Irreducible (f.map φ) → Irreducible f`, for domains `R` and `S`. The index of this edition has no declaration for the form with a primitive polynomial whose leading coefficient survives in `S`. `IsPrimitive.irreducible_of_irreducible_map_of_injective` treats an injective `φ`, for example `ℤ → ℚ`.

<?decl Polynomial.Monic.irreducible_of_irreducible_map?>
:::

**Theorem (Eisenstein's criterion).** Let $R$ be a domain, $P$ a prime ideal of $R$, and $f \in R[X]$ of degree $n \ge 1$, Eisenstein at $P$. If $f = gh$ in $R[X]$, then $\deg g = 0$ or $\deg h = 0$. So $f$ is irreducible in $R[X]$ if $f$ is primitive. If $R$ is a unique factorization domain, then $f$ is irreducible in $K[X]$.

*Proof.* Suppose $f = gh$ with $g = b_r X^r + \dots + b_0$ and $h = c_s X^s + \dots + c_0$ of degrees $r, s \ge 1$. Reduce modulo $P$ and write $\bar u$ for the image in $(R/P)[X]$. Conditions 1 and 2 give $\bar f = \bar a_n X^n$ with $\bar a_n \ne 0$. The ring $R/P$ is a domain. Let $L$ be its field of fractions. In $L[X]$ the element $X$ is prime, and $\bar g \bar h = \bar a_n X^n$ with $\bar a_n$ a unit of $L$. By unique factorization in $L[X]$, $\bar g = u X^k$ and $\bar h = v X^{n-k}$ with units $u, v \in L$. Also $\bar b_r \bar c_s = \bar a_n \ne 0$, so $\deg \bar g = r$ and $\deg \bar h = s$. Hence $k = r \ge 1$ and $n - k = s \ge 1$. Then the constant terms $\bar b_0$ and $\bar c_0$ vanish, that is, $b_0, c_0 \in P$. So $a_0 = b_0 c_0 \in P^2$, against condition 3.

If $f$ is primitive and $f = gh$, then one factor is a constant that divides all coefficients of $f$, so it is a unit. Also $f$ is not a unit, since $n \ge 1$. So $f$ is irreducible in $R[X]$.

Let $R$ be a unique factorization domain, and write $f = c f_0$ with $c = c(f)$ and $f_0$ primitive. Then $c \mid a_n$ and $a_n \notin P$, so $c \notin P$. Each coefficient $a_i = c a'_i$ with $i < n$ lies in $P$, and $P$ is prime, so $a'_i \in P$. Also $a'_n \notin P$, and $a'_0 \notin P^2$, since otherwise $a_0 = c a'_0 \in P^2$. So $f_0$ is primitive and Eisenstein at $P$, hence irreducible in $R[X]$, and in $K[X]$ by Section 1. Then $f = c f_0$ is irreducible in $K[X]$, since $c$ is a unit of $K$. $\square$

::: mathlib
`Polynomial.IsEisensteinAt.irreducible` · `Mathlib.RingTheory.Polynomial.Eisenstein.Basic`

`hf.irreducible hP hu hn : Irreducible f` for `hf : f.IsEisensteinAt P`, `hP : P.IsPrime`, `hu : f.IsPrimitive` and `hn : 0 < f.natDegree`. `irreducible_of_eisenstein_criterion` spells out the conditions, and `generalizedEisenstein` allows a power of an irreducible $q$ in place of $X^n$.

<?decl Polynomial.IsEisensteinAt.irreducible?>
:::

::: mathlib
`Polynomial.irreducible_of_eisenstein_criterion` · `Mathlib.RingTheory.Polynomial.Eisenstein.Criterion`

The same criterion with the conditions written out: for a domain `R` and a prime `P`, the hypotheses `f.leadingCoeff ∉ P`, `f.coeff n ∈ P` for `n < f.degree`, `0 < f.degree`, `f.coeff 0 ∉ P ^ 2` and `f.IsPrimitive` give `Irreducible f`. It is the second sentence of the theorem.

<?decl Polynomial.irreducible_of_eisenstein_criterion?>
:::

**Proposition (Cyclotomic polynomials).** Let $n \ge 1$.

1. $X^n - 1 = \prod_{d \mid n} \Phi_d$, the product over the positive divisors $d$ of $n$.
2. $\Phi_n$ is monic and has coefficients in $\mathbb{Z}$.
3. $\Phi_n$ has $\varphi(n)$ distinct roots, so $\deg \Phi_n = \varphi(n)$, where $\varphi(n)$ is the number of $k$ with $1 \le k \le n$ and $\gcd(k, n) = 1$.

*Proof.* Put $\omega = e^{2 \pi i / n}$. The fact that $\omega^k$ for $0 \le k < n$ are $n$ distinct complex numbers with $\omega^n = 1$ is outside the subject of this volume and well known.

1. The $n$ distinct numbers $\omega^k$ are roots of $X^n - 1$, so the monic polynomial $\prod_{k=0}^{n-1} (X - \omega^k)$ of degree $n$ divides $X^n - 1$, and the two polynomials are equal. Let $\zeta$ be a root of $X^n - 1$, and let $d \ge 1$ be the least exponent with $\zeta^d = 1$. Divide with remainder, $n = qd + r$ with $0 \le r < d$. Then $\zeta^r = \zeta^n (\zeta^d)^{-q} = 1$, so $r = 0$ and $d \mid n$. So $\zeta$ is a primitive $d$-th root of unity for exactly one divisor $d$ of $n$. Conversely, a primitive $d$-th root of unity with $d \mid n$ is a root of $X^n - 1$. Group the linear factors of $X^n - 1$ by the value of $d$: the factors with a given $d$ have the product $\Phi_d$.
2. Use induction on $n$. For $n = 1$, $\Phi_1 = X - 1$. Let $n > 1$ and put $g = \prod_{d \mid n, \, d < n} \Phi_d$. By induction, $g$ is monic with integer coefficients. The leading coefficient of $g$ is $1$, so long division of $X^n - 1$ by $g$ uses no division of coefficients and gives $X^n - 1 = qg + r$ with $q, r \in \mathbb{Z}[X]$ and $\deg r < \deg g$. By part 1, $X^n - 1 = \Phi_n g$ in $\mathbb{C}[X]$. So $(\Phi_n - q) g = r$. If $\Phi_n \ne q$, the left side has degree at least $\deg g > \deg r$, a contradiction. So $\Phi_n = q \in \mathbb{Z}[X]$, and $\Phi_n$ is monic as a product of monic factors.
3. For $0 \le k < n$ and $m \ge 1$, $(\omega^k)^m = 1$ if and only if $n \mid km$, that is, if and only if $n / \gcd(k, n)$ divides $m$. So the least such $m$ is $n / \gcd(k, n)$, and $\omega^k$ is primitive exactly when $\gcd(k, n) = 1$. Every $n$-th root of unity is some $\omega^k$, and these are distinct. Replace $k = 0$ by $k = n$, which gives the same root. So $\Phi_n$ has $\varphi(n)$ distinct linear factors. $\square$

**Lemma (Change of variable).** Let $a \in R$. The map $\tau_a \colon R[X] \to R[X]$, $f(X) \mapsto f(X + a)$, is a ring automorphism that preserves the degree. So $f$ is irreducible if and only if $f(X + a)$ is irreducible.

*Proof.* $\tau_a$ is the ring homomorphism with $X \mapsto X + a$, and $\tau_{-a}$ is its inverse, since both composites fix $X$. The leading term of $(X + a)^n$ is $X^n$, so $\tau_a$ preserves the degree. A ring automorphism preserves units and factorizations. $\square$

::: mathlib
`Polynomial.taylor` · `Mathlib.Algebra.Polynomial.Taylor`

`taylor r : R[X] →ₗ[R] R[X]` sends `f` to `f.comp (X + C r)` (`taylor_apply`). It is bundled as a linear map, and `taylor_mul` gives multiplicativity.

<?decl Polynomial.taylor?>
:::

### Examples

**Example ($X^n - p$).** Let $p$ be a prime number and $n \ge 1$. The polynomial $X^n - p$ is monic and Eisenstein at $(p)$, since $p \mid -p$ and $p^2 \nmid p$. So $X^n - p$ is irreducible over $\mathbb{Q}$, and $\mathbb{Q}[X]$ has irreducible polynomials of every degree.

**Example (The cyclotomic polynomial $\Phi_p$).** Let $p$ be prime and $\Phi_p = X^{p-1} + \dots + X + 1 = (X^p - 1)/(X - 1)$. Then
$$\Phi_p(X + 1) = \frac{(X + 1)^p - 1}{X} = \sum_{k = 1}^{p} \binom{p}{k} X^{k-1} = X^{p-1} + p X^{p-2} + \dots + \binom{p}{2} X + p.$$
The binomial coefficients $\binom{p}{k}$ for $0 < k < p$ are divisible by $p$, since $p$ divides $p!$ but not $k!(p-k)!$. The constant term is $p$. So $\Phi_p(X + 1)$ is monic and Eisenstein at $(p)$, and $\Phi_p$ is irreducible over $\mathbb{Q}$ by the lemma on the change of variable.

**Example (The first cyclotomic polynomials).** Part 1 of the proposition gives $\Phi_n = (X^n - 1) / \prod_{d \mid n, \, d < n} \Phi_d$. So $\Phi_1 = X - 1$ and $\Phi_2 = (X^2 - 1)/(X - 1) = X + 1$. For a prime $p$, $\Phi_p = (X^p - 1)/(X - 1) = X^{p-1} + \dots + X + 1$, so $\Phi_3 = X^2 + X + 1$ and $\Phi_5 = X^4 + X^3 + X^2 + X + 1$. Next, $\Phi_4 = (X^4 - 1)/((X - 1)(X + 1)) = X^2 + 1$. For $n = 6$ the proper divisors are $1, 2, 3$, and $\Phi_1 \Phi_3 = X^3 - 1$, so
$$\Phi_6 = \frac{X^6 - 1}{(X^3 - 1)(X + 1)} = \frac{X^3 + 1}{X + 1} = X^2 - X + 1.$$
The degrees $1, 1, 2, 2, 4, 2$ are $\varphi(1), \dots, \varphi(6)$, as part 3 says.

**Example ($\Phi_8 = X^4 + 1$).** The proper divisors of $8$ are $1, 2, 4$, and $\Phi_1 \Phi_2 \Phi_4 = X^4 - 1$ by part 1 for $n = 4$. So $\Phi_8 = (X^8 - 1)/(X^4 - 1) = X^4 + 1$, of degree $4 = \varphi(8)$. Its roots are $e^{2 \pi i k/8}$ for $k = 1, 3, 5, 7$. The next example proves that $\Phi_8$ is irreducible over $\mathbb{Q}$.

**Example ($X^4 + 1$ over $\mathbb{Q}$).** Put $f = X^4 + 1$. Then
$$f(X + 1) = X^4 + 4X^3 + 6X^2 + 4X + 2,$$
which is monic and Eisenstein at $(2)$: the coefficients $4, 6, 4, 2$ are even and $4 \nmid 2$. So $f$ is irreducible over $\mathbb{Q}$.

**Counterexample ($X^4 + 1$ is reducible modulo every prime).** Let $p$ be prime and $\bar f = X^4 + 1 \in \mathbb{F}_p[X]$. For $p = 2$, $\bar f = (X + 1)^4$. Let $p$ be odd. The squaring map on $\mathbb{F}_p^\times$ is a homomorphism with kernel $\{\pm 1\}$, so the squares form a subgroup $Q$ of index $2$. The quotient $\mathbb{F}_p^\times / Q$ has order $2$, so the product of two non-squares is a square. Hence one of $-1$, $2$, $-2$ is a square in $\mathbb{F}_p$: if $-1$ and $2$ are non-squares, then $-2$ is a square. In the three cases:

- $-1 = a^2$: $\bar f = X^4 - a^2 = (X^2 - a)(X^2 + a)$.
- $2 = b^2$: $\bar f = (X^2 + 1)^2 - 2X^2 = (X^2 - bX + 1)(X^2 + bX + 1)$.
- $-2 = c^2$: $\bar f = (X^2 - 1)^2 + 2X^2 = (X^2 - 1)^2 - c^2 X^2 = (X^2 - cX - 1)(X^2 + cX - 1)$.

So $\bar f$ is reducible for every $p$. For $p = 7$: $2 = 3^2$, and $(X^2 - 3X + 1)(X^2 + 3X + 1) = X^4 - 7X^2 + 1 = X^4 + 1$ in $\mathbb{F}_7[X]$.

**Example (The rational roots of $6X^2 - X - 1$).** A root $r/s$ in lowest terms has $r \mid -1$ and $s \mid 6$. So the candidates are $\pm 1, \pm 1/2, \pm 1/3, \pm 1/6$. The values are $f(1/2) = 6/4 - 1/2 - 1 = 0$ and $f(-1/3) = 6/9 + 1/3 - 1 = 0$. So the roots are $1/2$ and $-1/3$, with the denominators $2$ and $3$ dividing $6$, and $6X^2 - X - 1 = (2X - 1)(3X + 1)$.

**Example (Square roots of integers).** Let $n \in \mathbb{Z}$ be not a square of an integer. The polynomial $X^2 - n$ is monic. By the last sentence of the rational root test, a rational root lies in $\mathbb{Z}$. An integer $r$ with $r^2 = n$ does not exist. So $X^2 - n$ has no rational root, and $\sqrt{2}$ and $\sqrt{3}$ are not rational.

**Example (An Eisenstein polynomial that is not monic).** Let $f = 3X^4 + 10X^3 - 5X + 15$. The content is $\gcd(3, 10, 5, 15) = 1$, so $f$ is primitive. At $p = 5$: $5 \nmid 3$, $5$ divides $10$, $0$, $-5$ and $15$, and $25 \nmid 15$. So $f$ is irreducible in $\mathbb{Z}[X]$ by the criterion of Eisenstein.

**Counterexample (Primitivity in $\mathbb{Z}[X]$).** The polynomial $2X + 6$ is Eisenstein at $(3)$: $3 \nmid 2$, $3 \mid 6$ and $9 \nmid 6$. But $2X + 6 = 2 \cdot (X + 3)$, and neither $2$ nor $X + 3$ is a unit of $\mathbb{Z}[X]$. So $2X + 6$ is reducible in $\mathbb{Z}[X]$ and irreducible in $\mathbb{Q}[X]$. The hypothesis that $f$ is primitive is needed for irreducibility in $R[X]$.

**Counterexample (The hypotheses of the tests).** In the reduction test the leading coefficient matters: $2X^2 + X = X(2X + 1)$ is reducible over $\mathbb{Q}$, but its reduction modulo $2$ is the irreducible $X$, as the degree drops. In the criterion of Eisenstein condition 3 matters: $X^2 - 4 = (X - 2)(X + 2)$ satisfies conditions 1 and 2 at $(2)$.

### The library around it

Over a field, a polynomial of degree $2$ or $3$ is irreducible if and only if it has no root: `irreducible_of_degree_le_three_of_not_isRoot` and `Monic.irreducible_iff_roots_eq_zero_of_degree_le_three`. The computation for $\Phi_p$ is `cyclotomic_comp_X_add_one_isEisensteinAt`, with `cyclotomic_prime` for the sum. `cyclotomic.irreducible_rat` proves that every cyclotomic polynomial is irreducible over $\mathbb{Q}$, with the roots of unity of Volume 11.

The predicate `Polynomial.IsEisensteinAt` of `Mathlib.RingTheory.Polynomial.Eisenstein.Basic` has a weak form, `Polynomial.IsWeaklyEisensteinAt`, which asks only that the coefficients below the degree lie in $P$. The weak form is stable under products and maps (`Polynomial.IsWeaklyEisensteinAt.mul`, `Polynomial.IsWeaklyEisensteinAt.map`), and a root $x$ of a monic weakly Eisenstein polynomial has $x^n \in P$ for $n$ at least the degree, `Polynomial.IsWeaklyEisensteinAt.pow_natDegree_le_of_root_of_monic_mem`. The module `Mathlib.RingTheory.Polynomial.Eisenstein.Criterion` states the criterion without the structure, `Polynomial.irreducible_of_eisenstein_criterion`, and a generalized form, `Polynomial.generalizedEisenstein`, in which $f$ reduces to a power of an irreducible polynomial $q$ modulo $P$ and $f \bmod q$ is nonzero modulo $P^2$. The module `Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral` applies the criterion to integral elements: `cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt` proves that $\Phi_{p^{n+1}}(X + 1)$ is Eisenstein at $p$, and `mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt` gives a membership criterion for the ring generated by a root of an Eisenstein polynomial, a step in the computation of rings of integers. Two operations on polynomials serve the rational root test. The polynomial `Polynomial.scaleRoots p s` has the coefficients $a_i s^{n-i}$, `Polynomial.coeff_scaleRoots`, so its roots are the roots of $p$ times $s$, `Polynomial.scaleRoots_aeval_eq_zero`. The polynomial `Polynomial.integralNormalization p` is the monic polynomial with the coefficients $a_i a_n^{n-1-i}$, `Polynomial.integralNormalization_coeff`, and its roots are $a_n$ times the roots of $p$, so it makes a root of $p$ integral, `Polynomial.monic_integralNormalization`. The module `Mathlib.RingTheory.Polynomial.RationalRoot` also proves that a unique factorization domain is integrally closed, the instance `UniqueFactorizationMonoid.instIsIntegrallyClosed`, and that a rational number integral over $\mathbb{Z}$ is an integer, `IsIntegral.mem_range_ratCast_iff`. Two examples close the list. `Polynomial.X_pow_sub_X_sub_one_irreducible` proves that the Selmer polynomial $X^n - X - 1$ is irreducible over $\mathbb{Z}$ for $n \neq 1$, and `Polynomial.X_pow_sub_X_sub_one_irreducible_rat` gives the same over $\mathbb{Q}$. The module `Mathlib.RingTheory.Polynomial.Morse` proves `Polynomial.Splits.surjective_toPermHom_of_iSup_inertia_eq_top`: if the roots have at most one collision modulo each maximal ideal and the acting group is generated by inertia subgroups, then the group maps onto the full symmetric group of the roots.

::: mathlib
`num_dvd_of_is_root` · `Mathlib.RingTheory.Polynomial.RationalRoot`

For a unique factorization domain `A` with fraction field `K` and `aeval r p = 0`, it gives `IsFractionRing.num A r ∣ p.coeff 0`. `den_dvd_of_is_root` divides the leading coefficient, and `isInteger_of_is_root_of_monic` treats a monic `p`.

<?decl num_dvd_of_is_root?>
:::

### Exercises

1. (A) Find all rational roots of $2X^3 - 3X^2 - 3X + 2$ and factor it in $\mathbb{Z}[X]$.
2. (A) Show that $X^3 - 3X - 1$ is irreducible over $\mathbb{Q}$ in two ways: by the rational root test, and by reduction modulo $2$.
3. (A) Show that $X^5 + 21X^3 - 6X + 15$ is irreducible over $\mathbb{Q}$.
4. (B) Show that $X^5 + X^2 + 1$ is irreducible in $\mathbb{F}_2[X]$, and deduce that $X^5 - 4X^4 + 2X^3 + 7X^2 + 1$ is irreducible over $\mathbb{Q}$. Hint: a reducible quintic has a factor of degree $1$ or $2$.
5. (B) Let $p$ be prime. Show that $\Phi_{p^2} = \Phi_p(X^p)$ is irreducible over $\mathbb{Q}$. Hint: compute $\Phi_{p^2}(X + 1)$ modulo $p$, using $(X + 1)^{p^2} \equiv X^{p^2} + 1$.
6. (C) Show that $y^3 + x^2 y + x$ is irreducible in $\mathbb{Q}[x, y]$. Hint: Eisenstein in $(\mathbb{Q}[x])[y]$ at the prime $x$.
7. (A) Compute $\Phi_9$ and $\Phi_{12}$ from $X^n - 1 = \prod_{d \mid n} \Phi_d$, and check that their degrees are $\varphi(9)$ and $\varphi(12)$.
8. (B) Let $n > 1$ be odd. Show that $\Phi_{2n}(X) = \Phi_n(-X)$. Hint: the map $\zeta \mapsto -\zeta$ sends the primitive $n$-th roots of unity to the primitive $2n$-th roots of unity.
9. (A) Use $r \mid a_0$ and $s \mid a_n$ to list the candidates, and find all rational roots of $4X^3 - 8X^2 - X + 2$.
10. (B) Let $n \ge 1$ and $k \ge 2$ be integers. Show that the real number $n^{1/k}$ is rational only if $n = m^k$ for an integer $m$.
11. (A) Show that $3X^3 + 4X^2 + 2X + 2$ is irreducible in $\mathbb{Z}[X]$. Then show that $2X^3 + 6X + 6$ is Eisenstein at $(3)$, irreducible in $\mathbb{Q}[X]$ and reducible in $\mathbb{Z}[X]$.

### Notes and history

Eisenstein published the criterion in 1850. Schönemann had found an equivalent form a few years before, and some texts use both names. The name of the polynomials $\Phi_n$ comes from the division of the circle into $n$ equal parts, which their roots give.

### Reference

<?reference?>
