---
title: Euclidean domains, greatest common divisors and Bezout's identity
kind: theory
modules:
  - Mathlib.Algebra.EuclideanDomain.Defs
  - Mathlib.Algebra.EuclideanDomain.Basic
  - Mathlib.Algebra.EuclideanDomain.Int
  - Mathlib.Algebra.GCDMonoid.Basic
  - Mathlib.RingTheory.PrincipalIdealDomain
  - Mathlib.RingTheory.Coprime.Basic
explains:
  E3: [EuclideanDomain, EuclideanDomain.gcd, EuclideanDomain.gcd_dvd, EuclideanDomain.dvd_gcd, Int.euclideanDomain, EuclideanDomain.instIsPrincipalIdealRing, GCDMonoid.gcd, GCDMonoid.lcm, exists_gcd_eq_mul_add_mul, IsCoprime]
  E1: [EuclideanDomain.r, EuclideanDomain.mod_eq_zero, EuclideanDomain.GCD.induction, EuclideanDomain.gcdMonoid, gcd_isUnit_iff, IsBezout]
families: []
requires: [V06.C05, V06.C06, V09.C01]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Euclidean domains, greatest common divisors and Bezout's identity

### Overview

Volume 6, Chapter 6 defines a Euclidean domain by a size function $N$ with values in $\mathbb{N}$. Mathlib asks instead for a quotient, a remainder and a well-founded relation $\prec$ in which the remainder is smaller than the divisor. This section proves that this form gives a principal ideal domain, and it computes greatest common divisors by the Euclidean algorithm. It then defines gcd monoids and coprime elements, and it proves Bezout's identity: if every ideal $(a, b)$ is principal, a greatest common divisor of $a$ and $b$ is a combination $ax + by$.

### Definitions

**Definition (Euclidean domain).** A Euclidean domain is a nontrivial commutative ring $R$ with two functions $R \times R \to R$, written $(a, b) \mapsto a / b$ and $(a, b) \mapsto a \% b$, and a relation $\prec$ on $R$, such that:

1. $b \cdot (a / b) + a \% b = a$ for all $a, b$, and $a / 0 = 0$;
2. $\prec$ is well-founded: every nonempty subset of $R$ has a minimal element for $\prec$;
3. $a \% b \prec b$ for all $a$ and all $b \ne 0$;
4. $ab \prec a$ is false for all $a$ and all $b \ne 0$.

The motivation is division with remainder in $\mathbb{Z}$ and in $k[X]$: the remainder is smaller than the divisor, so repeated division stops. A size function $N$ as in Volume 6, Chapter 6 gives such a relation: put $a \prec b$ if $a = 0 \ne b$, or if $a, b \ne 0$ and $N(a) < N(b)$. Condition 4 then holds if $N(a) \le N(ab)$ for $a, b \ne 0$, and Volume 6 notes that every Euclidean function can be chosen with this property. Condition 4 is used in the proof that $R$ is a domain. The first properties are the following.

- $a \% b = 0$ if and only if $b \mid a$. This is part (2) of the lemma below.
- $R$ is a domain. This is part (3) of the lemma below.
- For $b \ne 0$, the element $a \% b = a - b (a / b)$ lies in every ideal that contains $a$ and $b$.

::: mathlib
`EuclideanDomain` · `Mathlib.Algebra.EuclideanDomain.Defs`

The class extends `CommRing R` and `Nontrivial R` with the fields `quotient`, `remainder`, `quotient_mul_add_remainder_eq`, a relation `r` with `r_wellFounded`, `remainder_lt` (condition 3) and `mul_left_not_lt` (condition 4). The instance that the ring is a domain is derived from the fields, as in the lemma below.

<?decl EuclideanDomain?>
:::

**Definition (The Euclidean algorithm).** Let $R$ be a Euclidean domain. The element $\gcd(a, b)$ is defined by recursion on $a$:
$$\gcd(0, b) = b, \qquad \gcd(a, b) = \gcd(b \% a, a) \text{ for } a \ne 0.$$
The recursion stops: in the second case the new first argument $b \% a$ satisfies $b \% a \prec a$ by condition 3, and $\prec$ is well-founded. The first properties are that $\gcd(a, b)$ divides $a$ and $b$, and that each common divisor of $a$ and $b$ divides $\gcd(a, b)$, the theorem on the Euclidean algorithm below. Also $\gcd(a, 0) = \gcd(0, a) = a$ for $a \ne 0$, since $0 \% a = 0$. The element depends on the functions $/$ and $\%$: it is a greatest common divisor, unique only up to a unit.

::: mathlib
`EuclideanDomain.gcd` · `Mathlib.Algebra.EuclideanDomain.Defs`

`EuclideanDomain.gcd a b` needs `[DecidableEq R]` to test $a = 0$, and it is defined by well-founded recursion on the first argument. The induction principle that follows the recursion is `EuclideanDomain.GCD.induction`, and the extended algorithm, which also returns the coefficients of Bezout's identity, is `EuclideanDomain.gcdA` and `EuclideanDomain.gcdB`.

<?decl EuclideanDomain.gcd?>
:::

**Definition (Gcd monoid).** Let $M$ be a commutative monoid with zero in which $ab = ac$ with $a \ne 0$ implies $b = c$. A gcd monoid structure on $M$ is a pair of functions $\gcd, \operatorname{lcm} \colon M \times M \to M$ such that, for all $a, b, c \in M$:

1. $\gcd(a, b) \mid a$ and $\gcd(a, b) \mid b$;
2. if $c \mid a$ and $c \mid b$, then $c \mid \gcd(a, b)$;
3. $\gcd(a, b) \operatorname{lcm}(a, b)$ is associated to $ab$;
4. $\operatorname{lcm}(0, a) = \operatorname{lcm}(a, 0) = 0$.

The motivation is one interface for the gcd in $\mathbb{N}$, $\mathbb{Z}$, $k[X]$ and every unique factorization domain. Conditions 1 and 2 say that $\gcd(a, b)$ is a greatest common divisor. So it is unique up to associates: two greatest common divisors divide each other. The first property of $\operatorname{lcm}$ is that it is a common multiple: $a \mid \operatorname{lcm}(a, b)$ and $b \mid \operatorname{lcm}(a, b)$. Proof: if $a = 0$ or $b = 0$, then $\operatorname{lcm}(a, b) = 0$ by condition 4. Otherwise put $d = \gcd(a, b) \ne 0$ and write $a = d a'$, $b = d b'$. Condition 3 gives $d \operatorname{lcm}(a, b) = u \, d^2 a' b'$ for a unit $u$, so $\operatorname{lcm}(a, b) = u \, d a' b' = u \, a b' = u \, a' b$ after the cancellation of $d$.

::: mathlib
`GCDMonoid.gcd` · `Mathlib.Algebra.GCDMonoid.Basic`

`GCDMonoid α` is a class over `CommMonoidWithZero α` that extends `IsCancelMulZero α`. Its fields are `gcd`, `lcm`, `gcd_dvd_left`, `gcd_dvd_right`, `dvd_gcd` (conditions 1 and 2), `gcd_mul_lcm` (condition 3) and `lcm_zero_left`, `lcm_zero_right`. The function `gcd` of the root namespace is this field.

<?decl GCDMonoid.gcd?>
:::

::: mathlib
`GCDMonoid.lcm` · `Mathlib.Algebra.GCDMonoid.Basic`

`GCDMonoid.lcm a b` is the second function of the class. The library proves `dvd_lcm_left` and `lcm_dvd`: $\operatorname{lcm}(a, b)$ is a least common multiple. A `NormalizedGCDMonoid` also fixes a normal form for the units, so that `gcd` and `lcm` are unique, as $\gcd(-4, 6) = 2$ in $\mathbb{Z}$.

<?decl GCDMonoid.lcm?>
:::

**Definition (Coprime elements).** Let $R$ be a commutative ring. Two elements $x, y \in R$ are coprime if there are $a, b \in R$ with $ax + by = 1$.

The motivation is that this is the form of coprimality that proofs use: from $ax + by = 1$ an element $z$ is written $z = axz + byz$. In ideal language, $x$ and $y$ are coprime if and only if $(x, y) = R$. The relation is symmetric. A unit is coprime to every element, and $0$ and $y$ are coprime if and only if $y$ is a unit. If $x$ and $y$ are coprime, every common divisor $c$ of $x$ and $y$ is a unit, since $c \mid ax + by = 1$. The converse is false in general, as the counterexample on $\mathbb{Z}[X]$ below shows.

::: mathlib
`IsCoprime` · `Mathlib.RingTheory.Coprime.Basic`

`IsCoprime x y` is defined as `∃ a b, a * x + b * y = 1` over a commutative semiring. In the semiring $\mathbb{N}$ the numbers $2$ and $3$ are not coprime in this sense, since $2a + 3b = 1$ has no solution in $\mathbb{N}$. Over $\mathbb{Z}$ the notion agrees with a gcd equal to $1$, `Int.isCoprime_iff_gcd_eq_one`.

<?decl IsCoprime?>
:::

### Theorems and proofs

**Lemma (First properties of a Euclidean domain).** Let $R$ be a Euclidean domain and $a, b \in R$ with $b \ne 0$.

1. $(ab)/b = a$.
2. $a \% b = 0$ if and only if $b \mid a$.
3. $R$ is a domain.

*Proof.* (1) Put $q = (ab)/b$. Condition 1 gives $ab = bq + (ab) \% b$, so $(ab) \% b = (a - q) b$. If $a - q \ne 0$, then condition 4, applied to the product $b (a - q)$, says that $(a - q) b \prec b$ is false. But condition 3 says $(ab) \% b \prec b$. So $a - q = 0$.

(2) If $a \% b = 0$, then $a = b (a / b)$. Conversely, let $a = bc$. Then part 1 gives $a / b = c$, and condition 1 gives $a \% b = a - bc = 0$.

(3) Let $a b = 0$ with $b \ne 0$. Part 1 with $a$ gives $a = (ab)/b = 0/b$, and part 1 with $0$ in place of $a$ gives $0/b = (0 \cdot b)/b = 0$. So $a = 0$. The ring is nontrivial by definition, so it is a domain. $\square$

**Theorem ($\mathbb{Z}$ is a Euclidean domain).** For $a, b \in \mathbb{Z}$ with $b \ne 0$ there is exactly one pair $q, r \in \mathbb{Z}$ with $a = bq + r$ and $0 \le r < |b|$. With $a / b = q$, $a \% b = r$, $a / 0 = 0$, $a \% 0 = a$, and the relation $a \prec b$ if $|a| < |b|$, the ring $\mathbb{Z}$ is a Euclidean domain.

*Proof.* Existence: the set $S = \{a - bk : k \in \mathbb{Z}\} \cap \mathbb{N}$ is not empty, since $a + |b| \cdot |a| \ge 0$ is in $S$. Let $r = a - bq$ be its least element. If $r \ge |b|$, then $r - |b| = a - b(q \pm 1)$ is a smaller element of $S$, a contradiction. So $0 \le r < |b|$. Uniqueness: if $bq + r = bq' + r'$ with $0 \le r, r' < |b|$, then $|b| \cdot |q - q'| = |r' - r| < |b|$, so $q = q'$ and $r = r'$.

Now check the conditions. Condition 1 holds by the choice of $q$ and $r$, and for $b = 0$ it reads $0 + a = a$. Condition 2 holds, since a nonempty set of integers contains an element of least absolute value, by the well-ordering of $\mathbb{N}$. Condition 3 is $|r| = r < |b|$. For condition 4, let $b \ne 0$. Then $|b| \ge 1$, so $|ab| = |a| \cdot |b| \ge |a|$, and $|ab| < |a|$ is false. $\square$

::: mathlib
`Int.euclideanDomain` · `Mathlib.Algebra.EuclideanDomain.Int`

The instance uses the Euclidean division of the integers, whose remainder is never negative and is less than $|b|$, `Int.emod_lt_abs`. The relation is `fun a b => a.natAbs < b.natAbs`, so it compares absolute values as in the theorem.

<?decl Int.euclideanDomain?>
:::

**Theorem (The Euclidean algorithm computes a gcd).** Let $R$ be a Euclidean domain and $a, b \in R$.

1. $\gcd(a, b) \mid a$ and $\gcd(a, b) \mid b$.
2. If $c \mid a$ and $c \mid b$, then $c \mid \gcd(a, b)$.

*Proof.* Use well-founded induction on $a$ for $\prec$: assume both statements for all pairs $(a', b')$ with $a' \prec a$. If $a = 0$, then $\gcd(0, b) = b$. It divides $0$ and $b$, and a common divisor $c$ of $0$ and $b$ divides $b$.

Let $a \ne 0$, so $\gcd(a, b) = \gcd(b \% a, a)$ with $b \% a \prec a$. By the induction hypothesis $g = \gcd(b \% a, a)$ divides $b \% a$ and $a$. Then $g$ divides $b = a (b / a) + b \% a$. This proves part 1. For part 2, let $c \mid a$ and $c \mid b$. Then $c$ divides $b \% a = b - a (b / a)$. By the induction hypothesis for the pair $(b \% a, a)$, $c$ divides $g = \gcd(a, b)$. $\square$

::: mathlib
`EuclideanDomain.gcd_dvd` · `Mathlib.Algebra.EuclideanDomain.Basic`

`gcd_dvd a b : gcd a b ∣ a ∧ gcd a b ∣ b` is part 1, proved with `EuclideanDomain.GCD.induction`. The two halves are `EuclideanDomain.gcd_dvd_left` and `EuclideanDomain.gcd_dvd_right`.

<?decl EuclideanDomain.gcd_dvd?>
:::

::: mathlib
`EuclideanDomain.dvd_gcd` · `Mathlib.Algebra.EuclideanDomain.Basic`

`dvd_gcd : c ∣ a → c ∣ b → c ∣ gcd a b` is part 2. With part 1 it makes every Euclidean domain a gcd monoid, `EuclideanDomain.gcdMonoid`, with $\operatorname{lcm}(a, b) = ab / \gcd(a, b)$.

<?decl EuclideanDomain.dvd_gcd?>
:::

**Theorem (A Euclidean domain is a principal ideal domain).** Let $R$ be a Euclidean domain. Every ideal $I$ of $R$ is principal.

*Proof.* If $I = 0$, then $I = (0)$. Otherwise the set of nonzero elements of $I$ is not empty. By condition 2 it has an element $m$ that is minimal for $\prec$: no nonzero $x \in I$ has $x \prec m$. Let $x \in I$. The element $x \% m = x - m (x / m)$ lies in $I$, and $x \% m \prec m$ by condition 3. By the minimality of $m$, $x \% m = 0$, so $x = m (x / m) \in (m)$. Hence $I = (m)$. $\square$

::: mathlib
`EuclideanDomain.instIsPrincipalIdealRing` · `Mathlib.RingTheory.PrincipalIdealDomain`

The instance gives `IsPrincipalIdealRing R` for every `[EuclideanDomain R]`, with the proof above: it takes a minimal element with `WellFounded.has_min`. So every Euclidean domain is a unique factorization domain, by `PrincipalIdealRing.to_uniqueFactorizationMonoid`.

<?decl EuclideanDomain.instIsPrincipalIdealRing?>
:::

**Theorem (Bezout's identity).** Let $R$ be a domain in which every ideal $(a, b)$ with two generators is principal. Let $a, b \in R$, and let $d$ be a greatest common divisor of $a$ and $b$. Then there are $x, y \in R$ with $d = ax + by$. This holds in every principal ideal domain, and so in every Euclidean domain.

*Proof.* Let $(a, b) = (c)$. Then $c \in (a, b)$, so $c = ax_0 + by_0$ for some $x_0, y_0 \in R$. Also $a, b \in (c)$, so $c$ is a common divisor of $a$ and $b$, and $c \mid d$ because $d$ is a greatest common divisor. Conversely $d \mid a$ and $d \mid b$, so $d$ divides $ax_0 + by_0 = c$. Write $d = cu$. If $c = 0$, then $a = b = 0$ and $d = 0 = a \cdot 0 + b \cdot 0$. If $c \ne 0$, then $c = dv$ for some $v$, so $c = cuv$ and $uv = 1$ in the domain $R$. Then $d = cu = a(x_0 u) + b(y_0 u)$. $\square$

::: mathlib
`exists_gcd_eq_mul_add_mul` · `Mathlib.RingTheory.PrincipalIdealDomain`

For a domain with `[IsBezout R]` (every finitely generated ideal is principal) and `[GCDMonoid R]` it gives `∃ x y, gcd a b = a * x + b * y`. A principal ideal ring is Bezout by the instance `IsBezout.of_isPrincipalIdealRing`. For a Euclidean domain the coefficients are computed by the extended algorithm, `EuclideanDomain.gcd_eq_gcd_ab`.

<?decl exists_gcd_eq_mul_add_mul?>
:::

**Proposition (Coprime elements).** Let $R$ be a commutative ring and $x, y, z \in R$ with $x$ and $y$ coprime.

1. If $x \mid yz$, then $x \mid z$.
2. If $x \mid z$ and $y \mid z$, then $xy \mid z$.
3. If $x$ and $z$ are also coprime, then $x$ and $yz$ are coprime.
4. Let $R$ be a domain as in Bezout's identity, and let $d$ be a greatest common divisor of $x$ and $y$. Then $x$ and $y$ are coprime if and only if $d$ is a unit.

*Proof.* Let $ax + by = 1$. (1) $z = axz + byz$, and $x$ divides both terms. (2) Write $z = xs = yt$. Then $z = axz + byz = ax(yt) + by(xs) = xy(at + bs)$. (3) Let $a'x + b'z = 1$. Multiply: $1 = (ax + by)(a'x + b'z) = x(aa'x + ab'z + a'by) + (bb') yz$. (4) If $x$ and $y$ are coprime, then $d \mid ax + by = 1$, so $d$ is a unit. If $d$ is a unit, Bezout's identity gives $d = x x_1 + y y_1$, and $1 = x (x_1 d^{-1}) + y (y_1 d^{-1})$. $\square$

### Examples

**Example (The algorithm in $\mathbb{Z}$).** The recursion of the definition, with the remainders of $\mathbb{Z}$, gives
$$\gcd(240, 46) = \gcd(46, 240) = \gcd(10, 46) = \gcd(6, 10) = \gcd(4, 6) = \gcd(2, 4) = \gcd(0, 2) = 2.$$
The first step uses $46 \% 240 = 46$, and then $240 = 5 \cdot 46 + 10$, $46 = 4 \cdot 10 + 6$, $10 = 1 \cdot 6 + 4$, $6 = 1 \cdot 4 + 2$, $4 = 2 \cdot 2 + 0$. Back substitution gives Bezout's identity: $2 = 6 - 4 = 2 \cdot 6 - 10 = 2 \cdot 46 - 9 \cdot 10 = 47 \cdot 46 - 9 \cdot 240$. Check: $2162 - 2160 = 2$.

**Example (Negative integers).** The remainder in $\mathbb{Z}$ is never negative: $7 = (-3)(-2) + 1$ gives $7 / (-3) = -2$ and $7 \% (-3) = 1$, and $-7 = 3 \cdot (-3) + 2$ gives $(-7) \% 3 = 2$. So $\gcd(-4, 6) = \gcd(6 \% (-4), -4) = \gcd(2, -4) = \gcd(0, 2) = 2$, and $\gcd(6, -4) = \gcd(2, 6) = \gcd(0, 2) = 2$. The sign of the result depends on the arguments.

**Example (The algorithm in $\mathbb{Q}[X]$).** The ring $\mathbb{Q}[X]$ is a Euclidean domain with the remainder of the division of polynomials (Volume 6, Chapter 5). For $a = X^2 - 1$ and $b = X^3 - 1$: $X^3 - 1 = X (X^2 - 1) + (X - 1)$, so $b \% a = X - 1$, and $X^2 - 1 = (X + 1)(X - 1)$, so $a \% (X - 1) = 0$. Hence $\gcd(a, b) = \gcd(X - 1, X^2 - 1) = \gcd(0, X - 1) = X - 1$, and Bezout's identity is $X - 1 = (X^3 - 1) - X (X^2 - 1)$.

**Example (Gcd and lcm in $\mathbb{Z}$).** In the normalized gcd monoid $\mathbb{Z}$, $\gcd(4, 6) = 2$ and $\operatorname{lcm}(4, 6) = 12$, and $2 \cdot 12 = 24 = 4 \cdot 6$. For $\gcd(-4, 6) = 2$ and $\operatorname{lcm}(-4, 6) = 12$ the product $24$ is associated to $-24 = (-4) \cdot 6$, as condition 3 says.

**Example (Coprime elements).** In $\mathbb{Z}$, $4$ and $9$ are coprime: $(-2) \cdot 4 + 1 \cdot 9 = 1$. In $\mathbb{Q}[X]$, $X$ and $X + 1$ are coprime: $(-1) \cdot X + 1 \cdot (X + 1) = 1$. In $\mathbb{Z}$, $2$ and $3$ are coprime, $(-1) \cdot 2 + 1 \cdot 3 = 1$, so part 2 of the proposition gives $6 \mid z$ from $2 \mid z$ and $3 \mid z$.

**Counterexample (Bezout fails in $\mathbb{Z}[X]$).** The ring $\mathbb{Z}[X]$ is a unique factorization domain (Section 1), so $2$ and $X$ have the greatest common divisor $1$. But $1 \ne 2f + Xg$ for all $f, g \in \mathbb{Z}[X]$, since the constant term of $2f + Xg$ is even. So $2$ and $X$ are not coprime, and the hypothesis that $(a, b)$ is principal is needed in Bezout's identity. By the theorem on principal ideals, $\mathbb{Z}[X]$ is not a Euclidean domain for any choice of $/$, $\%$ and $\prec$.

### The library around it

`EuclideanDomain.gcd_eq_gcd_ab` gives Bezout's identity with the coefficients of the extended algorithm, and `EuclideanDomain.gcd_mul_lcm` says $\gcd(a, b) \cdot \operatorname{lcm}(a, b) = ab$. Part 2 of the lemma is `EuclideanDomain.mod_eq_zero`. The instance `Polynomial.instEuclideanDomain` makes $k[X]$ Euclidean for a field $k$. Parts 1 to 4 of the proposition on coprime elements are `IsCoprime.dvd_of_dvd_mul_left`, `IsCoprime.mul_dvd`, `IsCoprime.mul_right` and `gcd_isUnit_iff`. Sections 4 and 6 of this chapter are guides to the rest of this API.

### Exercises

1. (A) Compute $\gcd(1071, 462)$ by the recursion of the definition, and find $x, y \in \mathbb{Z}$ with $1071 x + 462 y = \gcd(1071, 462)$.
2. (A) Compute a greatest common divisor of $X^4 - 1$ and $X^6 - 1$ in $\mathbb{Q}[X]$ by the Euclidean algorithm, and write it as a combination of the two polynomials.
3. (A) Compute $\gcd(-4, 0)$, $\gcd(0, -4)$ and $\gcd(4, -6)$ in $\mathbb{Z}$ with the recursion of the definition. Show that in every Euclidean domain $\gcd(a, b)$ and $\gcd(b, a)$ are associates.
4. (B) Let $k$ be a field. Show that $k$ is a Euclidean domain with $a / b = a b^{-1}$ for $b \ne 0$, $a \% b = 0$ for $b \ne 0$, and the relation $a \prec b$ if $a = 0 \ne b$.
5. (B) Show that the quotient and remainder of a Euclidean domain need not be unique: give two pairs $(q, r)$ in $\mathbb{Z}[i]$ with $1 + 2i = 2 q + r$ and $N(r) < N(2) = 4$.
6. (B) Let $R$ be a Euclidean domain. Show that $\gcd(a, b) = 0$ if and only if $a = b = 0$.
7. (B) Let $a, b, m \in \mathbb{Z}$ be nonzero with $a \mid m$ and $b \mid m$. Use the factorization into primes to show that $\operatorname{lcm}(a, b) \mid m$ and $|ab| = \gcd(a, b) \operatorname{lcm}(a, b)$, for the normalized gcd and lcm of $\mathbb{Z}$.
8. (B) Let $R$ be a principal ideal domain and $a_1, \dots, a_n \in R$. Show that $a_1, \dots, a_n$ have a greatest common divisor $d$ and that $d = a_1 x_1 + \dots + a_n x_n$ for some $x_i \in R$.
9. (B) Let $R$ be a commutative ring and $x, y \in R$ coprime. Show that $x^m$ and $y^n$ are coprime for all $m, n \ge 1$.

### Notes and history

The Euclidean algorithm takes its name from Euclid, whose Elements compute the greatest common divisor of two numbers by repeated subtraction. Bezout's identity carries the name of Étienne Bézout.

### Reference

<?reference?>
