---
title: The Weierstrass preparation theorem
kind: theory
modules:
  - Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
  - Mathlib.RingTheory.Polynomial.Eisenstein.Distinguished
explains:
  E3: [PowerSeries.exists_isWeierstrassFactorization, PowerSeries.exists_isWeierstrassDivision]
  E1: auto
families: []
requires: [V06.C05, V09.C02, V09.C05, V09.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The Weierstrass preparation theorem

### Overview

Over a field $k$, every nonzero power series is $X^n$ times a unit of $k[[X]]$, where $n$ is its order (Section 1). Over a complete local ring $A$, such as $k[[t]]$ or $\mathbb{Z}_p$, the analogue is the Weierstrass preparation theorem: a power series $g \in A[[X]]$ whose reduction to the residue field is not zero is a unit times a polynomial of a special form, a distinguished polynomial. So, up to a unit, a power series is a polynomial, and the theory of polynomials of Chapter 5 applies to it. This section proves the theorem in full. The proof has two steps: a division with remainder by $g$, and a reduction to the residue field. Section 10 of this chapter is the guide to the library.

### Definitions

Let $A$ be a local ring with maximal ideal $\mathfrak m$ and residue field $k = A/\mathfrak m$ (Chapter 2, Section 2). For $a \in A$ write $\bar a$ for its image in $k$. The map $a \mapsto \bar a$ on coefficients is a ring homomorphism $A[[X]] \to k[[X]]$, $g \mapsto \bar g$. Write $\mathfrak m^0 = A$.

**Definition (Complete local ring).** The local ring $A$ is $\mathfrak m$-adically complete if it has two properties.

1. Hausdorff: if $a \in \mathfrak m^N$ for every $N \ge 0$, then $a = 0$.
2. Precomplete: if $(a_N)_{N \ge 0}$ is a sequence in $A$ with $a_{N'} - a_N \in \mathfrak m^N$ for all $N \le N'$, then there is $a \in A$ with $a - a_N \in \mathfrak m^N$ for all $N$.

The second property says that a Cauchy sequence for the $\mathfrak m$-adic distance has a limit, and the first says that the limit is unique. Every field is complete, with $\mathfrak m = 0$. The ring $k[[t]]$ is complete for $\mathfrak m = (t)$: if the series $a_N$ agree below degree $N$ with $a_{N'}$ for $N' \ge N$, the limit is the series whose coefficient of $t^i$ is the common coefficient of $t^i$ in $a_N$ for $N > i$. The ring $\mathbb{Z}_p$ of $p$-adic integers is complete for $\mathfrak m = (p)$. The local ring $\mathbb{Z}_{(2)}$, the localization of $\mathbb{Z}$ at the prime $(2)$, is Hausdorff but not complete.

**Definition (Distinguished polynomial).** A polynomial $f \in A[X]$ of degree $n$ is distinguished if it is monic and its coefficients of degree less than $n$ lie in $\mathfrak m$:
$$f = X^n + c_{n-1} X^{n-1} + \cdots + c_0, \qquad c_0, \dots, c_{n-1} \in \mathfrak m.$$

A distinguished polynomial is a polynomial that is $X^n$ modulo $\mathfrak m$: $\bar f = X^n$. For example, $X^2 + pX + p$ is distinguished over $\mathbb{Z}_p$, and $X - t$ is distinguished over $k[[t]]$. The constant $1$ is the distinguished polynomial of degree $0$. The coefficient conditions are those of a polynomial that is weakly Eisenstein at $\mathfrak m$ (Chapter 5), together with monic.

Let $g = \sum g_i X^i \in A[[X]]$ with $\bar g \ne 0$, and let $n$ be the order of $\bar g$. Then $g_i \in \mathfrak m$ for $i < n$, and $g_n \notin \mathfrak m$, so $g_n$ is a unit of $A$. In a local ring the elements outside $\mathfrak m$ are exactly the units (Chapter 2, Section 2).

### Theorems and proofs

Fix $n \ge 0$. For $f = \sum f_i X^i \in A[[X]]$ define the truncation and the shift
$$\alpha(f) = \sum_{i < n} f_i X^i \in A[X], \qquad \beta(f) = \sum_{i \ge 0} f_{i + n} X^i \in A[[X]].$$
Both are $A$-linear, and $f = \alpha(f) + X^n \beta(f)$. A series $f$ is a polynomial of degree less than $n$ exactly when $\beta(f) = 0$. For $N \ge 0$ let $M_N$ be the set of series whose coefficients all lie in $\mathfrak m^N$. It is an $A$-submodule of $A[[X]]$, $M_{N+1} \subseteq M_N$, and $\beta(M_N) \subseteq M_N$.

**Lemma (Weierstrass division).** Let $A$ be a complete local ring, $g \in A[[X]]$ with $\bar g \ne 0$, and $n$ the order of $\bar g$. For every $f \in A[[X]]$ there are $q \in A[[X]]$ and $r \in A[X]$ with $\deg r < n$ and $f = g q + r$.

::: mathlib
`PowerSeries.exists_isWeierstrassDivision` · `Mathlib.RingTheory.PowerSeries.WeierstrassPreparation`

The statement `∃ q r, f.IsWeierstrassDivision g q r` under `[IsLocalRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A]` and the hypothesis `PowerSeries.map (IsLocalRing.residue A) g ≠ 0`. The predicate `PowerSeries.IsWeierstrassDivision f g q r` is `PowerSeries.IsWeierstrassDivisionAt` at the maximal ideal, with the fields `degree_lt` and `eq_mul_add`. Mathlib proves the existence at any ideal $I$ of an $I$-adically complete ring, `PowerSeries.IsWeierstrassDivisorAt.isWeierstrassDivisionAt_div_mod`, with the same limit of approximations as Step 3 below.

<?decl PowerSeries.exists_isWeierstrassDivision?>
:::

The idea: the equation for $q$ is a fixed point equation $(1 + T) y = \beta(f)$ for an operator $T$ that makes the coefficients smaller in the $\mathfrak m$-adic sense, and the geometric series $\sum (-T)^j$ solves it.

*Proof.* Write $g = P + X^n U$ with $P = \alpha(g)$ and $U = \beta(g)$. The coefficients of $P$ lie in $\mathfrak m$. The constant coefficient of $U$ is $g_n$, a unit, so $U$ is a unit of $A[[X]]$ by the theorem on units of Section 1. Let $V = U^{-1}$.

Step 1: reduction to an equation. For $q \in A[[X]]$ put $y = U q$. Then $g q = P V y + X^n y$, so $\beta(g q) = \beta(P V y) + y$. Define the $A$-linear map $T(y) = \beta(P V y)$. The difference $f - g q$ is a polynomial of degree less than $n$ exactly when $\beta(f - g q) = 0$, that is, when
$$y + T(y) = \beta(f).$$
So it is enough to find $y$ with this property. Then $q = V y$ and $r = f - g q$ work.

Step 2: $T(M_N) \subseteq M_{N+1}$. Let $y \in M_N$. The coefficient of $X^j$ in $P V y$ is a finite sum of products $P_a V_b y_c$ with $a + b + c = j$. Here $P_a \in \mathfrak m$ and $y_c \in \mathfrak m^N$, so each product is in $\mathfrak m^{N+1}$. So $P V y \in M_{N+1}$, and $T(y) = \beta(P V y) \in M_{N+1}$.

Step 3: the geometric series. Let $y_0 = \beta(f)$ and $y_{j+1} = -T(y_j)$. By Step 2 and induction, $y_j \in M_j$. Let $s_N = y_0 + \cdots + y_{N-1}$. For $N \le N'$, $s_{N'} - s_N = y_N + \cdots + y_{N'-1} \in M_N$. So for each $i$ the coefficients of $X^i$ in the $s_N$ form a Cauchy sequence, and by the precompleteness of $A$ they have a limit $c_i$. Let $y = \sum c_i X^i$. Then $y - s_N \in M_N$ for every $N$.

Step 4: $y$ solves the equation. For each $j$, $(1 + T)(y_j) = y_j - y_{j+1}$, so the sum telescopes:
$$(1 + T)(s_N) = y_0 - y_N = \beta(f) - y_N.$$
So
$$(1 + T)(y) - \beta(f) = (1 + T)(y - s_N) - y_N.$$
Here $y - s_N \in M_N$, $T(y - s_N) \in M_{N+1} \subseteq M_N$ and $y_N \in M_N$, so the right side is in $M_N$. This holds for every $N$. So each coefficient of $(1 + T)(y) - \beta(f)$ lies in every $\mathfrak m^N$, and it is $0$ because $A$ is Hausdorff. $\square$

The quotient and the remainder are also unique, but the preparation theorem needs only their existence.

**Theorem (Weierstrass preparation).** Let $A$ be a complete local ring with maximal ideal $\mathfrak m$, and let $g \in A[[X]]$ with $\bar g \ne 0$. Let $n$ be the order of $\bar g$. Then there are a distinguished polynomial $f \in A[X]$ of degree $n$ and a unit $h$ of $A[[X]]$ with
$$g = f h.$$

::: mathlib
`PowerSeries.exists_isWeierstrassFactorization` · `Mathlib.RingTheory.PowerSeries.WeierstrassPreparation`

The statement `∃ f h, g.IsWeierstrassFactorization f h` under `[IsLocalRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A]` and the hypothesis `PowerSeries.map (IsLocalRing.residue A) g ≠ 0`. The predicate `PowerSeries.IsWeierstrassFactorization g f h` is `PowerSeries.IsWeierstrassFactorizationAt g f h` at the maximal ideal, with the fields `isDistinguishedAt`, `isUnit` and `eq_mul`, and `Polynomial.IsDistinguishedAt` extends `Polynomial.IsWeaklyEisensteinAt` by `monic`. The degree $n$ is not part of the statement: it is `PowerSeries.IsWeierstrassFactorization.natDegree_eq_toNat_order_map`, and the factorization is unique, `PowerSeries.IsWeierstrassFactorization.unique`.

<?decl PowerSeries.exists_isWeierstrassFactorization?>
:::

*Proof.* By the division lemma applied to $f = X^n$, there are $q \in A[[X]]$ and $r \in A[X]$ with $\deg r < n$ and
$$X^n = g q + r.$$

Reduce modulo $\mathfrak m$. The coefficients $\bar g_i$ vanish for $i < n$, so $\bar g = X^n \bar U$ with $U$ as in the lemma, and $\bar U$ has the constant coefficient $\bar g_n \ne 0$. The reduced equation is
$$X^n (1 - \bar U \bar q) = \bar r.$$
The left side has no terms of degree less than $n$, and the right side has no terms of degree $n$ or more. So both sides are $0$. Then $\bar r = 0$, so all coefficients of $r$ lie in $\mathfrak m$. Also $X^n (1 - \bar U \bar q) = 0$, and multiplication by $X^n$ only shifts the coefficients, so $\bar U \bar q = 1$.

The constant coefficient of $\bar U \bar q$ is $\bar g_n \bar q_0 = 1$, so $\bar q_0 \ne 0$. So $q_0 \notin \mathfrak m$, and $q_0$ is a unit of the local ring $A$. By the theorem on units of Section 1, $q$ is a unit of $A[[X]]$.

Let $f = X^n - r$ and $h = q^{-1}$. Since $\deg r < n$, $f$ is monic of degree $n$, and its lower coefficients are the $-r_i \in \mathfrak m$. So $f$ is distinguished. Finally $g q = X^n - r = f$, so $g = f q^{-1} = f h$. $\square$

The two hypotheses are needed. The condition $\bar g \ne 0$ gives the number $n$ and the unit $g_n$. The completeness gives the limit in Step 3 of the lemma. The counterexamples below show that the theorem fails without either of them.

### Examples

**Example (A field).** Let $A = k$ be a field, so $\mathfrak m = 0$ and $\bar g = g$. A distinguished polynomial of degree $n$ over $k$ has all lower coefficients in $0$, so it is $X^n$. The theorem says $g = X^n h$ with $h$ a unit, and $n$ the order of $g$. This is the factorization of Section 1.

**Example (A quadratic over $k[[t]]$).** Let $k$ be a field, $A = k[[t]]$ with $\mathfrak m = (t)$, and $g = X^2 - X + t \in A[X] \subseteq A[[X]]$. Then $\bar g = X^2 - X$ has the order $n = 1$, since its coefficient of $X$ is $-1$. So $g = (X - a) h$ with $a \in (t)$ and $h$ a unit. The factor can be computed. Define $a \in k[[t]]$ by $a = t + a^2$: the coefficient of $t^i$ in $a^2$ uses only the coefficients of $a$ of degree less than $i$, so the equation determines $a$ degree by degree, and
$$a = t + t^2 + 2t^3 + 5t^4 + \cdots,$$
with the Catalan numbers as coefficients. Then $a^2 - a + t = 0$, so $a$ is a root of $g$, and the factor theorem gives
$$X^2 - X + t = (X - a)(X - 1 + a).$$
The polynomial $f = X - a$ is distinguished, and $h = X - 1 + a$ has the constant coefficient $-1 + a$, a unit of $k[[t]]$. So $h$ is a unit of $A[[X]]$. The other root $1 - a$ is not in $\mathfrak m$, and it is hidden in the unit $h$.

**Example (A series that is not a polynomial).** Let $A = \mathbb{Z}_p$ and $g = p + X + X^2 + X^3 + \cdots = p + X (1 - X)^{-1}$. Then $\bar g = X + X^2 + \cdots$ has the order $1$. So $g = (X - c) h$ with $c \in p \mathbb{Z}_p$ and $h$ a unit. Here $c$ is the zero of $g$ in $p \mathbb{Z}_p$: the equation $p + c/(1 - c) = 0$ gives $c = -p/(1 - p)$. Indeed $g = \bigl( p (1 - X) + X \bigr)(1 - X)^{-1} = \bigl( (1 - p) X + p \bigr)(1 - X)^{-1}$, so $f = X + p/(1 - p)$ and $h = (1 - p)(1 - X)^{-1}$.

**Example (A division over $\mathbb{Z}_p$).** Let $A = \mathbb{Z}_p$, $g = p + X$ and $f = X^2$. The reduction $\bar g = X$ has the order $n = 1$, so the remainder is a constant. The lemma gives $q$ and $r$, and here they can be found by hand: $(p + X)(X - p) = X^2 - p^2$, so
$$X^2 = (p + X)(X - p) + p^2,$$
with $q = X - p$ and $r = p^2$. Over the residue field $\mathbb{F}_p$ the same division is $X^2 = X \cdot X + 0$. Over $\mathbb{Z}_p$ the remainder is $p^2$, an element of $\mathfrak m^2$, and its reduction is the remainder $0$ over $\mathbb{F}_p$. In the same way $f = 1$ gives $q = 0$ and $r = 1$, since $\deg 1 = 0 < 1$.

**Counterexample (The reduction must be nonzero).** Let $A = k[[t]]$ and $g = t$, a constant series. Then $\bar g = 0$. Suppose $t = f h$ with $f$ distinguished of degree $m$ and $h$ a unit. Reduce modulo $(t)$: $0 = X^m \bar h$. But $\bar h$ is a unit of $k[[X]]$, so $X^m \bar h \ne 0$. So $t$ has no factorization.

**Counterexample (The ring must be complete).** Let $A = \mathbb{Z}_{(2)}$, with $\mathfrak m = (2)$, and $g = X^2 - X + 2$. Then $\bar g = X^2 - X$ has the order $1$. Suppose $g = (X - a) h$ with $a \in \mathfrak m$ and $h = \sum h_i X^i$ a unit. Compare the coefficients of $X^j$ for $j \ge 3$: $0 = h_{j-1} - a h_j$. So $h_2 = a^{j-2} h_j \in \mathfrak m^{j-2}$ for every $j$, and $h_2 = 0$ because every nonzero element of $\mathbb{Z}_{(2)}$ is $2^v u$ with $u$ a unit. In the same way $h_j = 0$ for all $j \ge 2$, so $h = h_0 + h_1 X$ and $g$ has the rational root $a$. But the discriminant $1 - 8 = -7$ of $g$ is not a square in $\mathbb{Q}$, so $g$ has no rational root. Over the completion $\mathbb{Z}_2$ the theorem applies, and indeed $-7$ is a square in $\mathbb{Z}_2$.

### The library around it

Section 10 of this chapter is the guide to the module: the division `PowerSeries.exists_isWeierstrassDivision` with its uniqueness `PowerSeries.IsWeierstrassDivision.unique`, the named quotient and remainder `PowerSeries.weierstrassDiv` and `PowerSeries.weierstrassMod`, the named factors `PowerSeries.weierstrassDistinguished` and `PowerSeries.weierstrassUnit`, and the versions at an arbitrary ideal $I$ of a ring complete for $I$, such as `PowerSeries.IsWeierstrassDivisionAt`. The completeness is the class `IsAdicComplete`, which combines `IsHausdorff` and `IsPrecomplete`. Volume 10 treats completions and adic topologies in general.

### Exercises

1. (A) Find the distinguished factor of $g = X + X^2$ over $\mathbb{Z}_p$, and the degree of the distinguished factor of $g = p + X^3 + X^4$.
2. (A) Let $g = 1 + tX$ over $k[[t]]$. Find $n$, $f$ and $h$.
3. (B) Compute the coefficient of $t^5$ in the series $a$ of the quadratic example, and check that it is the Catalan number $14$.
4. (B) Prove the uniqueness of the Weierstrass division: if $g q + r = 0$ with $\deg r < n$, then $q = 0$ and $r = 0$. Hint: show by induction that the coefficients of $q$ lie in every $\mathfrak m^N$.
5. (B) Let $A$ be a complete local ring and $f \in A[X]$ distinguished of degree $n$. Show that $A[[X]]/(f)$ is a free $A$-module with basis $1, X, \dots, X^{n-1}$.
6. (C) Let $k$ be a field and $A = k[[t]]$. Use the preparation theorem and Chapter 5 to show that $k[[t, X]]$ is a unique factorization domain. Hint: reduce to a series $g$ with $\bar g \ne 0$ by a change of variables $t \mapsto t + X^m$.
7. (A) Let $g = p + X$ over $\mathbb{Z}_p$. Find the Weierstrass division of $f = X^3$ by $g$, and check that the remainder is $-p^3$.

### Notes and history

The theorem carries the name of Karl Weierstrass, who stated it for convergent power series in several complex variables. The algebraic form over a complete local ring is in the standard texts on commutative algebra and on Iwasawa theory, with the proof by division that this section follows.

### Reference

<?reference?>
