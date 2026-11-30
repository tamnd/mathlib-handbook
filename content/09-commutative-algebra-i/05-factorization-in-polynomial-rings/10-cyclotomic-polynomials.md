---
title: Cyclotomic polynomials
kind: api
modules:
  - Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
  - Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
  - Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
  - Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
  - Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
explains:
  E2: [Polynomial.prod_cyclotomic_eq_X_pow_sub_one, Polynomial.map_cyclotomic_int, Polynomial.natDegree_cyclotomic, Polynomial.isRoot_cyclotomic_iff, Polynomial.cyclotomic_eq_minpoly, Polynomial.cyclotomic_expand_eq_cyclotomic_mul, Polynomial.cyclotomic_mul_prime_pow_eq, Polynomial.degree_cyclotomic, Polynomial.cyclotomic_eq_prod_X_pow_sub_one_pow_moebius, IsPrimitiveRoot.isRoot_cyclotomic, Polynomial.cyclotomic.irreducible]
  E1: auto
lower:
  Polynomial.prod_cyclotomic_eq_X_pow_sub_one: "the product formula of the proposition on cyclotomic polynomials of Section 2, moved from the complex numbers to any commutative ring"
  Polynomial.degree_cyclotomic: "the degree formula of Section 2 in the form of degree, a companion of Polynomial.natDegree_cyclotomic"
  Polynomial.cyclotomic_eq_prod_X_pow_sub_one_pow_moebius: "the Möbius inversion of Polynomial.prod_cyclotomic_eq_X_pow_sub_one in the field of rational functions"
  IsPrimitiveRoot.isRoot_cyclotomic: "one direction of Polynomial.isRoot_cyclotomic_iff, which holds without the hypothesis that n is nonzero in the ring"
  Polynomial.isRoot_cyclotomic_iff: "a computation rule for the roots of the cyclotomic polynomials, from the product formula Polynomial.prod_cyclotomic_eq_X_pow_sub_one and the separability of X^n - 1"
  Polynomial.cyclotomic_eq_minpoly: "a consequence of IsPrimitiveRoot.totient_le_degree_minpoly, which Volume 11, Chapter 8, Section 1 proves in full"
  Polynomial.cyclotomic.irreducible: "the form over the integers of the irreducibility of the cyclotomic polynomials, a corollary of Polynomial.cyclotomic_eq_minpoly; Volume 11, Chapter 8, Section 1 proves the theorem in full"
families: []
requires: [V06.C04, V06.C05, V06.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Cyclotomic polynomials

### Overview

The $n$-th cyclotomic polynomial $\Phi_n$ is the monic polynomial whose roots in $\mathbb{C}$ are the primitive $n$-th roots of unity, each with multiplicity one:
$$\Phi_n = \prod_{\zeta \text{ primitive of order } n} (X - \zeta).$$
Its coefficients are integers, its degree is $\varphi(n)$, and the product of the $\Phi_d$ over the divisors $d$ of $n$ is $X^n - 1$. For example, $\Phi_1 = X - 1$, $\Phi_2 = X + 1$, $\Phi_3 = X^2 + X + 1$ and $\Phi_6 = X^2 - X + 1$. The polynomial $\Phi_n$ is irreducible over $\mathbb{Q}$, so it is the minimal polynomial of $e^{2 \pi i / n}$, and the field $\mathbb{Q}(e^{2 \pi i / n})$ has degree $\varphi(n)$ over $\mathbb{Q}$.

The library defines $\Phi_n$ over $\mathbb{Z}$ and maps it to every ring, so that $\Phi_n$ exists over $\mathbb{Z}/p$ and over any other ring. This section is a guide to the five modules on cyclotomic polynomials: the definition and the product formula, the values at real points, the behavior under $X \mapsto X^p$ and in characteristic $p$, the factorization over finite fields, and the roots and irreducibility over $\mathbb{Q}$. Section 2 used $\Phi_p$ as an example for the criterion of Eisenstein. Section 2 of this chapter defines $\Phi_n$ and proves the product formula, the integer coefficients and the degree in full. A proof about $\Phi_n$ over a ring $R$ often starts over $\mathbb{Z}$ or $\mathbb{Q}$, where the polynomial is irreducible and its roots are known, and then moves the result to $R$ with `Polynomial.map_cyclotomic`.

### The library around it

**Two definitions.** The module `Mathlib.RingTheory.Polynomial.Cyclotomic.Basic` first defines `Polynomial.cyclotomic' n R` for a domain $R$. It is the product of $X - \mu$ over the primitive $n$-th roots of unity $\mu$ in $R$. This polynomial is correct only when $R$ has enough roots of unity. If $\zeta$ is a primitive $n$-th root of unity in $R$, then `Polynomial.prod_cyclotomic'_eq_X_pow_sub_one` gives the product formula. The main definition is `Polynomial.cyclotomic n R`, for any ring $R$. It is the polynomial over $\mathbb{Z}$ whose image in $\mathbb{C}[X]$ is `Polynomial.cyclotomic' n ℂ`, mapped to $R$. The specification over $\mathbb{Z}$ is `Polynomial.int_cyclotomic_spec`, and its uniqueness is `Polynomial.int_cyclotomic_unique`. The definition commutes with ring homomorphisms:
$$\operatorname{map} f\, (\Phi_n \text{ over } R) = \Phi_n \text{ over } S,$$
which is `Polynomial.map_cyclotomic` for $f : R \to S$, and `Polynomial.map_cyclotomic_int` for the map from $\mathbb{Z}$.

**Basic properties.** The polynomial is monic, `Polynomial.cyclotomic.monic`, primitive, `Polynomial.cyclotomic.isPrimitive`, and nonzero over a nontrivial ring, `Polynomial.cyclotomic_ne_zero`. Its degree is the totient, `Polynomial.natDegree_cyclotomic` and `Polynomial.degree_cyclotomic`. The small cases are `Polynomial.cyclotomic_zero`, `Polynomial.cyclotomic_one`, `Polynomial.cyclotomic_two`, `Polynomial.cyclotomic_three` and `Polynomial.cyclotomic_six`. For a prime power the formula is a geometric sum,
$$\Phi_{p^{k+1}} = \sum_{i=0}^{p-1} X^{i p^k},$$
which is `Polynomial.cyclotomic_prime_pow_eq_geom_sum`. The product formula holds over every commutative ring:
$$\prod_{d \mid n} \Phi_d = X^n - 1 \quad (n > 0),$$
which is `Polynomial.prod_cyclotomic_eq_X_pow_sub_one`. From it, `Polynomial.cyclotomic_eq_X_pow_sub_one_div` computes $\Phi_n$ by division by the $\Phi_d$ for the proper divisors $d$, and `Polynomial.cyclotomic.dvd_X_pow_sub_one` says that $\Phi_n$ divides $X^n - 1$. Möbius inversion of the product formula gives `Polynomial.cyclotomic_eq_prod_X_pow_sub_one_pow_moebius`, an equation in the field of rational functions. Over a field where $n$ is invertible, $\Phi_n$ is separable, `Polynomial.separable_cyclotomic`, and squarefree, `Polynomial.squarefree_cyclotomic`.

**Proposition (Product formula and degree).** Let $R$ be a commutative ring and $n \ge 1$. Then $\prod_{d \mid n} \Phi_d = X^n - 1$ in $R[X]$. If $R$ is nontrivial, then $\deg \Phi_n = \varphi(n)$ for every $n \ge 0$.

*Proof idea.* Over $\mathbb{C}$ both statements are parts 1 and 3 of the proposition on cyclotomic polynomials in Section 2. Part 2 of that proposition puts the polynomials in $\mathbb{Z}[X]$, and the map $\mathbb{Z}[X] \to \mathbb{C}[X]$ is injective, so the product formula holds in $\mathbb{Z}[X]$. Apply the ring homomorphism $\mathbb{Z}[X] \to R[X]$ to get it in $R[X]$. The polynomial $\Phi_n$ is monic, and the image of a monic polynomial in $R[X]$ is monic of the same degree when $1 \ne 0$ in $R$. For $n = 0$ the library puts $\Phi_0 = 1$, and $\varphi(0) = 0$. $\square$

**Proposition (Möbius inversion).** Let $R$ be a domain, $K$ the field of rational functions over $R$, and $\mu$ the Möbius function. Then in $K$
$$\Phi_n = \prod_{d e = n} (X^e - 1)^{\mu(d)}.$$

*Proof.* For $n = 0$ both sides are $1$. Let $n \ge 1$. The factors are nonzero in the field $K$, so negative exponents make sense. By the product formula, $X^e - 1 = \prod_{c \mid e} \Phi_c$. Substitute this in the right side and collect the exponent of each $\Phi_c$ with $c \mid n$. It is $\sum_{d \mid n/c} \mu(d)$, which is $1$ for $c = n$ and $0$ for $c < n$. So the right side is $\Phi_n$. $\square$

In the library these are `Polynomial.prod_cyclotomic_eq_X_pow_sub_one`, `Polynomial.degree_cyclotomic` and `Polynomial.cyclotomic_eq_prod_X_pow_sub_one_pow_moebius`. The last one sums over `Nat.divisorsAntidiagonal`, the pairs $(d, e)$ with $d e = n$, and uses `ArithmeticFunction.moebius` for $\mu$.

**Roots.** The module `Mathlib.RingTheory.Polynomial.Cyclotomic.Roots` describes the roots. In a domain in which $n$ is nonzero,
$$\Phi_n(\mu) = 0 \iff \mu \text{ is a primitive } n\text{-th root of unity},$$
which is `Polynomial.isRoot_cyclotomic_iff`. The multiset of roots is the set of primitive roots, `Polynomial.cyclotomic.roots_eq_primitiveRoots_val`, and it has no repeated elements, `Polynomial.roots_cyclotomic_nodup`. Over a field of characteristic $0$, the polynomial $\Phi_n$ over $\mathbb{Z}$ is the minimal polynomial over $\mathbb{Z}$ of a primitive $n$-th root of unity $\mu$, `Polynomial.cyclotomic_eq_minpoly`, and the same holds over $\mathbb{Q}$, `Polynomial.cyclotomic_eq_minpoly_rat`. As a result $\Phi_n$ is irreducible over $\mathbb{Z}$, `Polynomial.cyclotomic.irreducible`, and over $\mathbb{Q}$. The proof of these statements uses the theorem that $\mu^p$ has the same minimal polynomial as $\mu$ for a prime $p \nmid n$, which needs reduction modulo $p$. Distinct cyclotomic polynomials over $\mathbb{Q}$ are coprime, `Polynomial.cyclotomic.isCoprime_rat`, and in characteristic $0$ the map $n \mapsto \Phi_n$ is injective, `Polynomial.cyclotomic_injective`.

**Proposition.** Let $R$ be a domain, $n \ge 1$, and let $\mu \in R$ be a primitive $n$-th root of unity. Then $\Phi_n(\mu) = 0$. If also $n \neq 0$ in $R$, then every root of $\Phi_n$ in $R$ is a primitive $n$-th root of unity.

*Proof.* The element $\mu$ is a root of $X^n - 1 = \prod_{d \mid n} \Phi_d$, and $R$ is a domain, so $\Phi_d(\mu) = 0$ for some $d \mid n$. If $d < n$, then $\Phi_d$ divides $X^d - 1$, so $\mu^d = 1$. This contradicts the primitivity of $\mu$, so $d = n$. Conversely, let $\Phi_n(\mu) = 0$. Then $\mu^n = 1$, and the order $d$ of $\mu$ divides $n$. If $d < n$, then $\mu$ is a root of $\Phi_d$ by the first part, so $\mu$ is a root of two distinct factors of $X^n - 1$ and a multiple root of $X^n - 1$. But the derivative $n X^{n - 1}$ takes the value $n \mu^{n - 1} \neq 0$ at $\mu$, because $n \neq 0$ and $\mu$ is a unit. So $\mu$ is a simple root (Section 3), a contradiction. $\square$

- `IsPrimitiveRoot.isRoot_cyclotomic`: in a domain, for `0 < n` and `IsPrimitiveRoot μ n`, `μ` is a root of `cyclotomic n R`.
- `Polynomial.isRoot_cyclotomic_iff`: with `[NeZero (n : R)]`, `μ` is a root of `cyclotomic n R` if and only if `IsPrimitiveRoot μ n`.

**Proposition.** Let $K$ be a field of characteristic $0$, $n \ge 1$, and $\mu \in K$ a primitive $n$-th root of unity. Then $\Phi_n \in \mathbb{Z}[X]$ is the minimal polynomial of $\mu$ over $\mathbb{Z}$. In particular $\Phi_n$ is irreducible in $\mathbb{Z}[X]$.

*Proof idea.* The minimal polynomial $f$ of $\mu$ over $\mathbb{Z}$ is monic, and it divides $\Phi_n$ because $\Phi_n(\mu) = 0$ by the previous proposition and by the lemma of Gauss (Section 1). The main step is $\deg f \ge \varphi(n)$. Its proof shows that $\xi^p$ is a root of $f$ for each root $\xi$ of $f$ and each prime $p \nmid n$, by reduction modulo $p$. Volume 11, Chapter 8, Section 1 proves this step in full. Since $\Phi_n$ is monic of degree $\varphi(n)$, it follows that $f = \Phi_n$. A minimal polynomial over $\mathbb{Z}$ is irreducible, and the field $\mathbb{C}$ with $\mu = e^{2\pi i/n}$ gives the irreducibility of $\Phi_n$. $\square$

- `Polynomial.cyclotomic_eq_minpoly`: for `IsPrimitiveRoot μ n`, `0 < n` and `[CharZero K]`, `cyclotomic n ℤ = minpoly ℤ μ`.
- `Polynomial.cyclotomic.irreducible`: for `0 < n`, `Irreducible (cyclotomic n ℤ)`.

**Expansion and characteristic $p$.** The module `Mathlib.RingTheory.Polynomial.Cyclotomic.Expand` compares $\Phi_n(X^p)$ with $\Phi_{np}$. For a prime $p$,
$$\Phi_n(X^p) = \Phi_{np} \Phi_n \text{ if } p \nmid n, \qquad \Phi_n(X^p) = \Phi_{np} \text{ if } p \mid n,$$
which are `Polynomial.cyclotomic_expand_eq_cyclotomic_mul` and `Polynomial.cyclotomic_expand_eq_cyclotomic`. In characteristic $p$ the Frobenius gives $\Phi_n(X^p) = \Phi_n^p$, and so
$$\Phi_{p^k m} = \Phi_m^{\,p^k - p^{k-1}} \quad (p \nmid m,\ k > 0),$$
which is `Polynomial.cyclotomic_mul_prime_pow_eq`, with the case $k = 1$ as `Polynomial.cyclotomic_mul_prime_eq_pow_of_not_dvd`. So the roots of $\Phi_{p^k m}$ in a domain of characteristic $p$ are the primitive $m$-th roots of unity, `Polynomial.isRoot_cyclotomic_prime_pow_mul_iff_of_charP`.

**Factorization over finite fields.** The module `Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization` lets $K$ be a finite field with $q = p^f$ elements and $p \nmid n$. Then every irreducible factor of $\Phi_n$ over $K$ has degree equal to the order of $q$ in $(\mathbb{Z}/n)^\times$, `Polynomial.natDegree_of_dvd_cyclotomic_of_irreducible`. The number of distinct factors is $\varphi(n)$ divided by this order, `Polynomial.normalizedFactors_cyclotomic_card`. Conversely, a factor of this degree is irreducible, `Polynomial.irreducible_of_dvd_cyclotomic_of_natDegree`.

**Values.** The module `Mathlib.RingTheory.Polynomial.Cyclotomic.Eval` evaluates $\Phi_n$ at real points. At $1$ the value is $p$ when $n$ is a power of the prime $p$, `Polynomial.eval_one_cyclotomic_prime_pow`, and it is $1$ when $n$ is not a prime power, `Polynomial.eval_one_cyclotomic_not_prime_pow`. For $n > 2$ the value is positive at every real point, `Polynomial.cyclotomic_pos`. For $q > 1$ and $n \ge 2$ there are bounds
$$(q - 1)^{\varphi(n)} < \Phi_n(q) < (q + 1)^{\varphi(n)},$$
which are `Polynomial.sub_one_pow_totient_lt_cyclotomic_eval` and `Polynomial.cyclotomic_eval_lt_add_one_pow_totient`. These bounds are the key step in the proof of Wedderburn's little theorem that a finite division ring is commutative. A related fact from Basic is `Polynomial.orderOf_root_cyclotomic_dvd`: if $a$ is a root of $\Phi_n$ modulo $p$, then the order of $a$ modulo $p$ divides $n$. It is a step toward the theorem that there are infinitely many primes $p \equiv 1 \pmod n$.

#### Common errors

1. `Polynomial.cyclotomic' n R` and `Polynomial.cyclotomic n R` are different. The first is the product over the primitive roots that exist in $R$, and it is wrong when $R$ has too few roots of unity. The second is always correct, and most theorems are about it.
2. Many statements need $n \neq 0$ in $R$, written `[NeZero (n : R)]`. In characteristic $p$ with $p \mid n$, the roots of $\Phi_n$ are not primitive $n$-th roots of unity, because none exist.
3. `Polynomial.cyclotomic.irreducible` is stated over $\mathbb{Z}$ and needs $0 < n$. Over $\mathbb{Z}/p$ the polynomial $\Phi_n$ is usually reducible, as the module on finite fields shows.

### Exercises

1. (A) Compute $\Phi_{12}$ from the product formula $\prod_{d \mid 12} \Phi_d = X^{12} - 1$, and check the degree with `Polynomial.natDegree_cyclotomic`.
2. (A) Use `Polynomial.cyclotomic_prime_pow_eq_geom_sum` to write $\Phi_8$ and $\Phi_9$, and evaluate both at $1$.
3. (B) Use `Polynomial.cyclotomic_expand_eq_cyclotomic_mul` to prove that $\Phi_{2n}(X) = \Phi_n(-X)$ for odd $n > 1$.
4. (B) Prove that $\Phi_5$ is irreducible over $\mathbb{F}_2$ and that it is a product of linear factors over $\mathbb{F}_{11}$, using `Polynomial.natDegree_of_dvd_cyclotomic_of_irreducible`.
5. (C) Let $p$ be a prime and $a$ an integer with $\Phi_n(a) \equiv 0 \pmod p$ and $p \nmid n$. Start from `Polynomial.orderOf_root_cyclotomic_dvd`, prove that the order of $a$ modulo $p$ is exactly $n$, and deduce that $p \equiv 1 \pmod n$.
6. (C) Let $D$ be a finite division ring with center $F$ of size $q$, and let $n = \dim_F D$. Use the class equation and `Polynomial.sub_one_pow_totient_lt_cyclotomic_eval` to prove that $n = 1$.

### Reference

<?reference?>
