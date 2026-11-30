---
title: Factorization of fractional ideals, adic valuations and S-integers
kind: theory
modules:
  - Mathlib.RingTheory.DedekindDomain.Factorization
  - Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
  - Mathlib.RingTheory.DedekindDomain.SInteger
explains:
  E2: [Ideal.finite_factors, FractionalIdeal.count, FractionalIdeal.finite_factors, FractionalIdeal.finprod_heightOneSpectrum_factorization, FractionalIdeal.finprod_heightOneSpectrum_factorization', FractionalIdeal.finprod_heightOneSpectrum_factorization_principal, IsDedekindDomain.exists_sup_span_eq, IsDedekindDomain.HeightOneSpectrum.intValuation_le_one, IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_dvd, IsDedekindDomain.HeightOneSpectrum.intValuation_exists_uniformizer, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, IsDedekindDomain.HeightOneSpectrum.valuation_of_mk', IsDedekindDomain.HeightOneSpectrum.valuation_exists_uniformizer, Localization.submonoid, Set.unit, IsDedekindDomain.integer_empty, IsDedekindDomain.isLocalizationSInteger, IsDedekindDomain.isDedekindDomainSInteger]
  E1: auto
lower:
  Ideal.finite_factors: "the finiteness of the prime factors of a nonzero ideal, a short consequence of the factorization of ideals"
  FractionalIdeal.count: "the exponent of a prime in a fractional ideal, the integer form of the exponents of Ideal.uniqueFactorizationMonoid"
  FractionalIdeal.finite_factors: "the finiteness of the exponents of a fractional ideal, a direct consequence of the factorization of ideals"
  FractionalIdeal.finprod_heightOneSpectrum_factorization: "the extension of the factorization of ideals to fractional ideals by a common denominator; the main theorem Ideal.uniqueFactorizationMonoid has E3 in Section 3"
  FractionalIdeal.finprod_heightOneSpectrum_factorization': "the form of FractionalIdeal.finprod_heightOneSpectrum_factorization with the exponents FractionalIdeal.count"
  FractionalIdeal.finprod_heightOneSpectrum_factorization_principal: "the case of a principal fractional ideal of FractionalIdeal.finprod_heightOneSpectrum_factorization"
  IsDedekindDomain.exists_sup_span_eq: "a lemma on generators of ideals from the Chinese remainder theorem, a tool for two generators"
  IsDedekindDomain.HeightOneSpectrum.intValuation_le_one: "a basic bound for the adic valuation on the ring, from the definition"
  IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_dvd: "the case n = 1 of intValuation_le_pow_iff_dvd"
  IsDedekindDomain.HeightOneSpectrum.intValuation_exists_uniformizer: "the existence of an element of valuation one, a short consequence of unique factorization"
  IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap: "the compatibility of the adic valuation of the fraction field with the valuation on the ring, by definition"
  IsDedekindDomain.HeightOneSpectrum.valuation_of_mk': "the value of a fraction r/s, from multiplicativity"
  IsDedekindDomain.HeightOneSpectrum.valuation_exists_uniformizer: "the existence of a uniformizer for the adic valuation of the fraction field, from the ring case"
  Localization.submonoid: "the multiplicative set of the S-integers, a tool for IsDedekindDomain.isLocalizationSInteger"
  Set.unit: "the group of S-units, a definition with a short check; its theory, the S-unit theorem, is not in Mathlib"
  IsDedekindDomain.integer_empty: "the case S empty of the S-integers, a check of the definition"
  IsDedekindDomain.isLocalizationSInteger: "the S-integers as a localization under a torsion class group, a tool for the Dedekind property of the S-integers"
  IsDedekindDomain.isDedekindDomainSInteger: "the Dedekind property of the S-integers, a corollary of IsLocalization.isDedekindDomain"
families: []
requires: [V10.C03]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Factorization of fractional ideals, adic valuations and S-integers

### Overview

Section 3 proved that each nonzero ideal of a Dedekind domain is a product of prime ideals in a unique way. Section 2 proved that the nonzero fractional ideals form a group. This section joins the two results: each nonzero fractional ideal is a product of prime ideals with exponents in $\mathbb{Z}$, so the group of fractional ideals is free abelian on the nonzero primes. The exponent of a prime in a principal fractional ideal $(x)$ is the $\mathfrak p$-adic valuation of $x$, and this section gives its basic rules.

The last part treats the ring of $S$-integers. For a set $S$ of nonzero primes, the $S$-integers are the elements of the fraction field that are integral at every prime outside $S$. For $A = \mathbb{Z}$ and $S = \{(2)\}$ this is $\mathbb{Z}[1/2]$. Under a mild hypothesis on the ideals, this ring is a localization of $A$ and again a Dedekind domain.

Throughout the section, $A$ is a Dedekind domain with fraction field $K$, and $\mathfrak p$ runs over the nonzero primes of $A$, the height one spectrum of Section 3.

### Definitions

**Definition (Exponent of a fractional ideal).** Let $I \ne 0$ be a fractional ideal. Write $I = a^{-1} J$ with $a \in A$ nonzero and $J$ an ideal, which is possible by the definition of a fractional ideal. The exponent of $\mathfrak p$ in $I$ is $v_{\mathfrak p}(I) = v_{\mathfrak p}(J) - v_{\mathfrak p}((a))$, an integer. For $I = 0$ put $v_{\mathfrak p}(I) = 0$.

The value does not depend on the choice of $a$ and $J$. If $a^{-1} J = b^{-1} J'$, then $(b) J = (a) J'$ as ideals, so $v_{\mathfrak p}((b)) + v_{\mathfrak p}(J) = v_{\mathfrak p}((a)) + v_{\mathfrak p}(J')$ by unique factorization.

::: mathlib
`FractionalIdeal.count` · `Mathlib.RingTheory.DedekindDomain.Factorization`

`FractionalIdeal.count K v I : ℤ` for `v : HeightOneSpectrum R`. It is defined with a chosen pair `a`, `J` from `FractionalIdeal.exists_eq_spanSingleton_mul`, and `FractionalIdeal.count_well_defined` says that any other pair gives the same value. The rules `FractionalIdeal.count_mul`, `FractionalIdeal.count_pow` and `FractionalIdeal.count_self` give additivity and the value $1$ at $\mathfrak p$ itself.

<?decl FractionalIdeal.count?>
:::

**Definition ($S$-integers and $S$-units).** Let $S$ be a set of nonzero primes of $A$. An element $x \in K$ is an $S$-integer if $v_{\mathfrak p}(x) \ge 0$ for each $\mathfrak p \notin S$. An element $x \in K^\times$ is an $S$-unit if $v_{\mathfrak p}(x) = 0$ for each $\mathfrak p \notin S$. The multiplicative set of $S$ is the set of the nonzero $s \in A$ that lie in no prime $\mathfrak p \notin S$.

The $S$-integers form a subring of $K$ that contains $A$, because each $v_{\mathfrak p}$ is a valuation. The $S$-units form a subgroup of $K^\times$, and they are exactly the units of the ring of $S$-integers: $x$ and $x^{-1}$ have $v_{\mathfrak p}(x) \ge 0$ and $-v_{\mathfrak p}(x) \ge 0$ if and only if $v_{\mathfrak p}(x) = 0$.

::: mathlib
`Set.unit` · `Mathlib.RingTheory.DedekindDomain.SInteger`

For `S : Set (HeightOneSpectrum R)`, `S.unit K` is a subgroup of `Kˣ`, and `S.integer K` is the subalgebra of the $S$-integers. In the multiplicative form, the conditions are `v.valuation K x = 1` and `v.valuation K x ≤ 1` for `v ∉ S`. The multiplicative set is `Localization.submonoid S`.

<?decl Set.unit?>
:::

### Theorems and proofs

**Lemma (Finitely many prime factors).** A nonzero ideal $I$ of a Dedekind domain $A$ has only finitely many prime factors $\mathfrak p \mid I$.

*Proof.* By Section 3, $I = \mathfrak p_1^{e_1} \cdots \mathfrak p_r^{e_r}$. If a prime $\mathfrak p$ divides $I$, then $\mathfrak p \supseteq I$, so $\mathfrak p$ contains some $\mathfrak p_i$, and $\mathfrak p = \mathfrak p_i$ because nonzero primes are maximal. $\square$

In Mathlib this is `Ideal.finite_factors`: for `I ≠ 0`, the set `{v | v.asIdeal ∣ I}` of the height one spectrum is finite.

**Theorem (Factorization of fractional ideals).** Let $I \ne 0$ be a fractional ideal of $A$. Then $v_{\mathfrak p}(I) = 0$ for all but finitely many $\mathfrak p$, and
$$I = \prod_{\mathfrak p} \mathfrak p^{v_{\mathfrak p}(I)}$$
in the group of nonzero fractional ideals. The exponents are unique: if $I = \prod_{\mathfrak p} \mathfrak p^{n_{\mathfrak p}}$ with almost all $n_{\mathfrak p} = 0$, then $n_{\mathfrak p} = v_{\mathfrak p}(I)$.

*Proof.* Write $I = a^{-1} J$ as in the definition. The ideals $J$ and $(a)$ are nonzero, so each has finitely many prime factors, and $v_{\mathfrak p}(I) = 0$ for the primes that divide neither. By Section 3, $J = \prod \mathfrak p^{v_{\mathfrak p}(J)}$ and $(a) = \prod \mathfrak p^{v_{\mathfrak p}((a))}$. In the group of Section 2, $a^{-1} A$ is the inverse of $(a)$, so $I = J (a)^{-1}$ is the product with the differences of exponents. For uniqueness, move the negative exponents to the other side: $\prod_{n_{\mathfrak p} > 0} \mathfrak p^{n_{\mathfrak p}} \prod_{m_{\mathfrak p} < 0} \mathfrak p^{-m_{\mathfrak p}} = \prod_{m_{\mathfrak p} > 0} \mathfrak p^{m_{\mathfrak p}} \prod_{n_{\mathfrak p} < 0} \mathfrak p^{-n_{\mathfrak p}}$ for two families $n$ and $m$. Both sides are ideals of $A$, and unique factorization of ideals gives $n_{\mathfrak p} = m_{\mathfrak p}$. $\square$

So the group of nonzero fractional ideals is the free abelian group on the nonzero primes of $A$.

::: mathlib
`FractionalIdeal.finprod_heightOneSpectrum_factorization'` · `Mathlib.RingTheory.DedekindDomain.Factorization`

For `I ≠ 0`, `∏ᶠ v, (v.asIdeal : FractionalIdeal R⁰ K) ^ count K v I = I`. The form `FractionalIdeal.finprod_heightOneSpectrum_factorization` takes an explicit pair `a`, `J` with `I = spanSingleton (algebraMap R K a)⁻¹ * J`, and `FractionalIdeal.finprod_heightOneSpectrum_factorization_principal` treats `I = spanSingleton k`. The finiteness is `FractionalIdeal.finite_factors`, a statement with `Filter.cofinite`.

<?decl FractionalIdeal.finprod_heightOneSpectrum_factorization'?>
:::

**Proposition (Generators of a larger ideal).** Let $I \subseteq J$ be ideals of a Dedekind domain $A$ with $I \ne 0$. Then $J = I + (a)$ for some $a \in A$.

*Proof.* Each prime factor of $J$ divides $I$, since $J \supseteq I$. For each prime $\mathfrak p \mid I$, choose $\pi_{\mathfrak p} \in \mathfrak p \setminus \mathfrak p^2$. By the Chinese remainder theorem, there is $a \in A$ with $a \equiv \pi_{\mathfrak p}^{v_{\mathfrak p}(J)} \pmod{\mathfrak p^{v_{\mathfrak p}(J) + 1}}$ for each $\mathfrak p \mid I$. Then $v_{\mathfrak p}(a) = v_{\mathfrak p}(J)$ for $\mathfrak p \mid I$, so $a \in J$. By the corollary on exponents, $v_{\mathfrak p}(I + (a)) = \min(v_{\mathfrak p}(I), v_{\mathfrak p}(a)) = v_{\mathfrak p}(J)$ for $\mathfrak p \mid I$, and both sides are $0$ for the other primes. So $I + (a) = J$. $\square$

::: mathlib
`IsDedekindDomain.exists_sup_span_eq` · `Mathlib.RingTheory.DedekindDomain.Factorization`

From `I ≤ J` and `I ≠ 0`, an element `a` with `I ⊔ Ideal.span {a} = J`. With $I = (x)$ it gives the two generators of `IsDedekindDomain.exists_eq_span_pair`.

<?decl IsDedekindDomain.exists_sup_span_eq?>
:::

**Lemma (The adic valuation on $A$).** Write $|r|_{\mathfrak p} = \exp(-v_{\mathfrak p}(r))$ for $r \in A$ nonzero and $|0|_{\mathfrak p} = 0$, the multiplicative form of Chapter 3. Then $|r|_{\mathfrak p} \le 1$ for each $r \in A$, and $|r|_{\mathfrak p} < 1$ if and only if $\mathfrak p \mid (r)$. Some $\pi \in A$ has $|\pi|_{\mathfrak p} = \exp(-1)$.

*Proof.* For $r \ne 0$, the exponent $v_{\mathfrak p}(r)$ is at least $0$. It is at least $1$ if and only if $\mathfrak p \mid (r)$. The ideals $\mathfrak p$ and $\mathfrak p^2$ are different by unique factorization, so some $\pi \in \mathfrak p \setminus \mathfrak p^2$ exists. Then $\mathfrak p \mid (\pi)$ and $\mathfrak p^2 \nmid (\pi)$, so $v_{\mathfrak p}(\pi) = 1$. $\square$

::: mathlib
`IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_dvd` · `Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation`

`v.intValuation r < 1 ↔ v.asIdeal ∣ Ideal.span {r}`. The bound is `IsDedekindDomain.HeightOneSpectrum.intValuation_le_one`, and `IsDedekindDomain.HeightOneSpectrum.intValuation_exists_uniformizer` gives `π` with `v.intValuation π = WithZero.exp (-1)`.

<?decl IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_dvd?>
:::

**Proposition (The adic valuation on $K$).** The valuation $|\cdot|_{\mathfrak p}$ extends to $K$ by $|r/s|_{\mathfrak p} = |r|_{\mathfrak p} / |s|_{\mathfrak p}$ for $r, s \in A$, $s \ne 0$. On $A$ it agrees with the valuation of the lemma, and some $\pi \in K$ has value $\exp(-1)$.

*Proof.* The value of $r/s$ does not depend on the fraction: $r/s = r'/s'$ gives $r s' = r' s$, so $|r|_{\mathfrak p} |s'|_{\mathfrak p} = |r'|_{\mathfrak p} |s|_{\mathfrak p}$ by multiplicativity. With $s = 1$ the formula gives the value on $A$. The element $\pi$ of the lemma lies in $A$, so it has value $\exp(-1)$ in $K$ too. $\square$

::: mathlib
`IsDedekindDomain.HeightOneSpectrum.valuation_of_mk'` · `Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation`

The value of `IsLocalization.mk' K r s` under `v.valuation K` is `v.intValuation r / v.intValuation s`. The value on `algebraMap R K r` is `v.intValuation r`, by `IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap`, and `IsDedekindDomain.HeightOneSpectrum.valuation_exists_uniformizer` gives an element of `K` with value `WithZero.exp (-1)`.

<?decl IsDedekindDomain.HeightOneSpectrum.valuation_of_mk'?>
:::

**Proposition (No primes in $S$).** For $S = \emptyset$, the ring of $S$-integers is $A$.

*Proof.* An element $x \in K$ is an $\emptyset$-integer if and only if $v_{\mathfrak p}(x) \ge 0$ for every $\mathfrak p$. By the theorem on the $\mathfrak p$-adic valuation of Section 3, this holds if and only if $x \in A$. $\square$

::: mathlib
`IsDedekindDomain.integer_empty` · `Mathlib.RingTheory.DedekindDomain.SInteger`

`(∅ : Set (HeightOneSpectrum R)).integer K = ⊥`, the smallest subalgebra, which is the image of `R`. The other extreme is `IsDedekindDomain.integer_univ`: for all primes in $S$, the $S$-integers are all of $K$.

<?decl IsDedekindDomain.integer_empty?>
:::

**Theorem ($S$-integers as a localization).** Assume that each nonzero ideal $D$ of $A$ has a principal power $D^n$ with $n \ge 1$. Let $S$ be a set of nonzero primes and $T$ its multiplicative set. Then the ring $A_S$ of $S$-integers is the localization $T^{-1} A$ inside $K$. In particular $A_S$ is a Dedekind domain.

*Proof.* Each $s \in T$ has $v_{\mathfrak p}(s) = 0$ for $\mathfrak p \notin S$, so $1/s \in A_S$, and $T^{-1}A \subseteq A_S$. Conversely, let $z \in A_S$ and let $D = \{r \in A : rz \in A\}$, the ideal of denominators of $z$. It is not zero, since $z = b/d$ with $d \in D$. For $\mathfrak p \notin S$, $z$ lies in the DVR $A_{\mathfrak p}$, so $z = b'/d'$ with $d' \notin \mathfrak p$, and $d' \in D$. So $D \not\subseteq \mathfrak p$. Take $D^n = (\alpha)$ with $n \ge 1$. Then $\alpha \in D$, so $\alpha z \in A$. If $\alpha \in \mathfrak p$ for some $\mathfrak p \notin S$, then $D^n \subseteq \mathfrak p$ and $D \subseteq \mathfrak p$, since $\mathfrak p$ is prime, a contradiction. So $\alpha \in T$ and $z = (\alpha z)/\alpha \in T^{-1}A$. A localization of a Dedekind domain is a Dedekind domain, by Section 1. $\square$

The hypothesis says that the class group of Chapter 5 is a torsion group. It holds for the ring of integers of a number field, whose class group is finite.

::: mathlib
`IsDedekindDomain.isLocalizationSInteger` · `Mathlib.RingTheory.DedekindDomain.SInteger`

An instance `IsLocalization (Localization.submonoid S) (S.integer K)` under `[Fact (IsMulTorsion (ClassGroup R))]`, and Mathlib provides this fact from `[Finite (ClassGroup R)]`. The Dedekind property is the instance `IsDedekindDomain.isDedekindDomainSInteger`.

<?decl IsDedekindDomain.isLocalizationSInteger?>
:::

### Examples

**Example (Fractional ideals of $\mathbb{Q}$).** For $A = \mathbb{Z}$, the nonzero fractional ideals are $q\mathbb{Z}$ with $q \in \mathbb{Q}_{>0}$. The theorem gives $q\mathbb{Z} = \prod_p (p)^{v_p(q)}$, which is the factorization $q = \prod_p p^{v_p(q)}$ of the rational number. For $q = 12/5$, the exponents are $v_2 = 2$, $v_3 = 1$, $v_5 = -1$, and all others are $0$.

**Example (A fractional ideal of $\mathbb{Z}[\sqrt{-5}]$).** Let $A = \mathbb{Z}[\sqrt{-5}]$ with $\mathfrak p = (2, 1 + \sqrt{-5})$ and $\mathfrak q = (3, 1 + \sqrt{-5})$, as in Section 3. There $(2) = \mathfrak p^2$ and $(1 + \sqrt{-5}) = \mathfrak p \mathfrak q$. So the principal fractional ideal of $x = 2/(1 + \sqrt{-5})$ is $\mathfrak p^2 (\mathfrak p \mathfrak q)^{-1} = \mathfrak p \mathfrak q^{-1}$, with $v_{\mathfrak p}(x) = 1$, $v_{\mathfrak q}(x) = -1$, and all other exponents $0$.

**Example ($S$-integers of $\mathbb{Q}$).** Let $A = \mathbb{Z}$ and $S = \{(2)\}$. An element $x \in \mathbb{Q}$ is an $S$-integer if and only if its denominator is a power of $2$, so $A_S = \mathbb{Z}[1/2]$. The multiplicative set $T$ is the set of $\pm 2^k$, and $T^{-1}\mathbb{Z} = \mathbb{Z}[1/2]$, as the theorem says. The $S$-units are the elements $\pm 2^k$ with $k \in \mathbb{Z}$.

**Example (A larger ring becomes principal).** Let $A = \mathbb{Z}[\sqrt{-5}]$ and $S = \{\mathfrak p\}$ with $\mathfrak p = (2, 1 + \sqrt{-5})$. Each nonzero ideal has a principal power, since the class group of $A$ has order $2$ (Chapter 5). The element $2$ lies in no prime other than $\mathfrak p$, because $(2) = \mathfrak p^2$. So $A[1/2] \subseteq A_S$. In $A_S$, the ideal $\mathfrak p A_S$ is the unit ideal. So $\mathfrak q A_S = \mathfrak p \mathfrak q A_S = (1 + \sqrt{-5}) A_S$ becomes principal, while $\mathfrak q$ is not principal in $A$.

### The library around it

The module `Mathlib.RingTheory.DedekindDomain.Factorization` extends the factorization of ideals of Section 3 to fractional ideals. Its exponent `FractionalIdeal.count` has the rules `FractionalIdeal.count_mul`, `FractionalIdeal.count_pow`, `FractionalIdeal.count_self` and `FractionalIdeal.count_one`, and `FractionalIdeal.count_well_defined` lets a proof use any presentation $I = a^{-1}J$. The module `Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation` defines the valuations `IsDedekindDomain.HeightOneSpectrum.intValuation` on $A$ and `IsDedekindDomain.HeightOneSpectrum.valuation` on $K$. Their completions and the finite adeles are in Section 4.

The module `Mathlib.RingTheory.DedekindDomain.SInteger` defines the $S$-integers and the $S$-units. The isomorphism `Set.unitEquivUnitsInteger` identifies the $S$-units with the units of the ring `S.integer K`. The finite generation of the $S$-units, the $S$-unit theorem of Dirichlet, is not in this module.

- `Ideal.finite_factors`: the finiteness of the set of primes `v` with `v.asIdeal ∣ I`, for `I ≠ 0`.

Common errors of a learner:

- The exponent `FractionalIdeal.count K v 0` is $0$ by convention. The factorization needs `I ≠ 0`.
- `Set.integer` and `Set.unit` take the set of primes `S` as the excluded set: the conditions are for the primes `v ∉ S`.
- The instance `IsDedekindDomain.isLocalizationSInteger` needs the fact that the class group is torsion. Without it, the $S$-integers are still a ring, but the proof of this section does not apply.

### Exercises

1. (A) Compute the exponents of the fractional ideal $(3/4)$ of $\mathbb{Z}[i]$ at each prime of $\mathbb{Z}[i]$.
2. (A) Show that $v_{\mathfrak p}(I + J) = \min(v_{\mathfrak p}(I), v_{\mathfrak p}(J))$ for nonzero fractional ideals $I$, $J$.
3. (A) Show that $I \subseteq J$ for nonzero fractional ideals if and only if $v_{\mathfrak p}(I) \ge v_{\mathfrak p}(J)$ for each $\mathfrak p$.
4. (B) Show that a nonzero fractional ideal $I$ is an ideal of $A$ if and only if all its exponents are at least $0$.
5. (B) Let $S$ be a finite set of nonzero primes of $\mathbb{Z}$, with product of generators $m$. Show that the ring of $S$-integers is $\mathbb{Z}[1/m]$ and that its units are $\pm$ the products of powers of the primes in $S$.
6. (B) Show that the $S$-units are exactly the units of the ring of $S$-integers.
7. (C) Let $A$ be a Dedekind domain and $S$ a set of nonzero primes. Without the hypothesis on principal powers, show that the ring of $S$-integers is still the intersection of the DVRs $A_{\mathfrak p}$ for $\mathfrak p \notin S$.

### Notes and history

The group of fractional ideals is often called the ideal group of $A$. Its quotient by the principal fractional ideals is the class group of Chapter 5. The $S$-integers and $S$-units appear in the theory of Diophantine equations, where the $S$-unit equation $x + y = 1$ has finitely many solutions in the $S$-units of a number field.

### Reference

<?reference?>
