---
title: The structure of Artinian rings
kind: theory
modules:
  - Mathlib.RingTheory.HopkinsLevitzki
  - Mathlib.RingTheory.Jacobson.Semiprimary
explains:
  E3: [isArtinianRing_iff_isNoetherianRing_krullDimLE_zero, instIsNoetherianRingOfIsArtinianRing, IsArtinianRing.quotNilradicalPowEquivPi, isArtinianRing_iff_isNilpotent_maximalIdeal, IsSemiprimaryRing.isNoetherian_iff_isArtinian]
  E2: [isArtinianRing_iff_krullDimLE_zero, IsNoetherianRing.isArtinianRing_of_krullDimLE_zero, IsArtinianRing.tfae, isNoetherian_of_finite_isArtinian, IsSemiprimaryRing, IsArtinianRing.equivPi, IsArtinianRing.quotNilradicalEquivPi, IsArtinianRing.isSemisimpleRing_of_isReduced]
  E1: auto
lower:
  IsArtinianRing.tfae: "a corollary that joins the E3 theorem IsSemiprimaryRing.isNoetherian_iff_isArtinian with the finiteness results of Section 2 and Chapter 3"
  IsArtinianRing.equivPi: "the case of a reduced ring of the E3 structure theorem IsArtinianRing.quotNilradicalPowEquivPi, with exponent one"
families: []
requires: [V07.C02, V09.C01, V09.C02, V09.C03]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The structure of Artinian rings

### Overview

This section draws the consequences of the three facts of Section 2. First, $R$ is the product $R/m_1^k \times \cdots \times R/m_n^k$ of local Artinian rings, by the Chinese remainder theorem of Chapter 1. Second, the theorem of Akizuki and Hopkins: a ring is Artinian if and only if it is Noetherian and every prime ideal is maximal. So every Artinian ring is Noetherian, although an Artinian module need not be. Third, the theorem of Hopkins and Levitzki: over a semiprimary ring, for example an Artinian ring, a module is Noetherian if and only if it is Artinian.

### Definitions

In this section $R$ is a commutative ring. A ring has dimension $0$ if every prime ideal is maximal. Volume 10 defines the Krull dimension in general.

**Definition (Local Artinian ring).** A local Artinian ring is an Artinian ring with exactly one maximal ideal.

::: mathlib
`IsSemiprimaryRing` · `Mathlib.RingTheory.Jacobson.Semiprimary`

A ring is semiprimary if its Jacobson radical is nilpotent and the quotient by it is a semisimple ring. A commutative Artinian ring is semiprimary by Section 2. The theorem of Hopkins and Levitzki, `IsSemiprimaryRing.isNoetherian_iff_isArtinian`, compares the two conditions for modules over such a ring.

<?decl IsSemiprimaryRing?>
:::

### Theorems and proofs

**Lemma (Vector spaces).** For a vector space $V$ over a field $k$, the following are equivalent: $V$ satisfies the ACC on subspaces; $V$ has finite dimension; $V$ satisfies the DCC on subspaces.

*Proof.* If $\dim V = d$ is finite, then in a strictly ascending or strictly descending chain of subspaces the dimensions are strictly monotone integers between $0$ and $d$, so a chain has at most $d + 1$ distinct terms. If $V$ has infinite dimension, it contains a linearly independent sequence $v_1, v_2, \dots$ (Volume 7, Chapter 2). The chain $U_n = \operatorname{span}(v_1, \dots, v_n)$ is strictly ascending, and the chain $W_n = \operatorname{span}(v_n, v_{n+1}, \dots)$ is strictly descending, since $v_n \in W_n$ and $v_n \notin W_{n+1}$ by linear independence. $\square$

**Lemma (A product of maximal ideals that is zero).** Assume $m_1 m_2 \cdots m_n = 0$ for maximal ideals $m_1, \dots, m_n$, not necessarily distinct. Then $R$ is Noetherian if and only if $R$ is Artinian.

*Proof.* Let $P_0 = R$ and $P_i = m_1 \cdots m_i$ for $1 \le i \le n$, so $R = P_0 \supseteq P_1 \supseteq \cdots \supseteq P_n = 0$. The quotient $Q_i = P_{i-1}/P_i$ is killed by $m_i$, since $m_i P_{i-1} = P_i$. So $Q_i$ is a vector space over $k_i = R/m_i$, and its $R$-submodules are exactly its $k_i$-subspaces. By the previous lemma, $Q_i$ is Noetherian if and only if it is Artinian.

Assume $R$ is Noetherian. Then every $P_i$ and every $Q_i$ is Noetherian (Chapter 3, Section 1), so every $Q_i$ is Artinian. Prove by downward induction on $i$ that $P_i$ is Artinian. For $i = n$, $P_n = 0$. If $P_i$ is Artinian, then the exact sequence $0 \to P_i \to P_{i-1} \to Q_i \to 0$ and Section 2 give that $P_{i-1}$ is Artinian. For $i = 0$ this says that $R$ is Artinian. The converse is the same argument with the two conditions exchanged. $\square$

**Theorem (Akizuki-Hopkins).** A ring $R$ is Artinian if and only if it is Noetherian and every prime ideal of $R$ is maximal.

*Proof.* Assume $R$ is Artinian. By Section 2 every prime is maximal, there are finitely many maximal ideals $m_1, \dots, m_n$, and $J = m_1 \cap \cdots \cap m_n$ satisfies $J^k = 0$ for some $k$. Since $m_1 \cdots m_n \subseteq J$, the product $(m_1 \cdots m_n)^k$ of $nk$ maximal ideals is $0$. The lemma shows that $R$ is Noetherian.

Conversely, assume $R$ is Noetherian and every prime is maximal. If $R = 0$ there is nothing to prove. Otherwise, by Chapter 3, Section 3, the ideal $0$ has finitely many minimal primes $p_1, \dots, p_n$, and every prime contains one of them. By Chapter 1, Section 2, the nilradical $N$ is the intersection of all primes, so $N = p_1 \cap \cdots \cap p_n$. The ideal $N$ is finitely generated, $N = (a_1, \dots, a_m)$, and $a_i^e = 0$ for some common $e$. The ideal $N^{m(e-1)+1}$ is generated by the monomials $a_1^{j_1} \cdots a_m^{j_m}$ with $j_1 + \cdots + j_m = m(e - 1) + 1$. In each of them some $j_i \ge e$, so it is $0$. So $N^s = 0$ with $s = m(e-1) + 1$. Then $(p_1 \cdots p_n)^s \subseteq N^s = 0$. The $p_i$ are maximal by assumption, so the lemma shows that $R$ is Artinian. $\square$

::: mathlib
`isArtinianRing_iff_isNoetherianRing_krullDimLE_zero` · `Mathlib.RingTheory.HopkinsLevitzki`

The theorem, with `Ring.KrullDimLE 0 R` for "every prime is maximal". Volume 10 treats `Ring.KrullDimLE`. For a Noetherian ring the forms are `isArtinianRing_iff_krullDimLE_zero` and `IsNoetherianRing.isArtinianRing_of_krullDimLE_zero`.

<?decl isArtinianRing_iff_isNoetherianRing_krullDimLE_zero?>
:::

::: mathlib
`instIsNoetherianRingOfIsArtinianRing` · `Mathlib.RingTheory.HopkinsLevitzki`

The instance that every Artinian ring is Noetherian, for any ring. For modules, `IsArtinianRing.tfae` says that a module over an Artinian ring is finite, Noetherian, Artinian and of finite length in the same cases, and `isNoetherian_of_finite_isArtinian` is one of the implications.

<?decl instIsNoetherianRingOfIsArtinianRing?>
:::

**Theorem (Structure theorem).** Let $R$ be Artinian with distinct maximal ideals $m_1, \dots, m_n$, and let $k$ satisfy $J(R)^k = 0$. Then
$$R \cong R/m_1^k \times \cdots \times R/m_n^k,$$
and each $R/m_i^k$ is a local Artinian ring with maximal ideal $m_i/m_i^k$.

*Proof.* For $i \ne j$, $m_i + m_j = R$ since both are maximal and distinct. By Chapter 1, coprime ideals have coprime powers, so $m_i^k + m_j^k = R$. By the Chinese remainder theorem of Chapter 1, the map $R \to \prod_i R/m_i^k$ is surjective with kernel $\bigcap_i m_i^k = \prod_i m_i^k$. This product is $(m_1 \cdots m_n)^k \subseteq J(R)^k = 0$. So the map is an isomorphism. A maximal ideal of $R/m_i^k$ is $m/m_i^k$ for a maximal $m \supseteq m_i^k$. Since $m$ is prime, $m \supseteq m_i$, so $m = m_i$. So $R/m_i^k$ is local, and it is Artinian as a quotient of $R$. $\square$

The decomposition is unique up to isomorphism and order of the factors, a fact that this section does not prove.

::: mathlib
`IsArtinianRing.quotNilradicalPowEquivPi` · `Mathlib.RingTheory.Artinian.Module`

An `R`-algebra isomorphism `R ⧸ nilradical R ^ n ≃ₐ[R] Π I : MaximalSpectrum R, R ⧸ I.asIdeal ^ n`. With `n = k` and `IsArtinianRing.isNilpotent_nilradical`, the left side is `R ⧸ ⊥`, and this is the structure theorem. The case `n = 1` is `IsArtinianRing.quotNilradicalEquivPi`, and for a reduced ring `IsArtinianRing.equivPi` gives `R` as a product of fields.

<?decl IsArtinianRing.quotNilradicalPowEquivPi?>
:::

**Corollary (Local rings).** Let $(R, m)$ be a Noetherian local ring. Then $R$ is Artinian if and only if $m^k = 0$ for some $k$.

*Proof.* If $R$ is Artinian, then $J(R) = m$ is nilpotent by Section 2. If $m^k = 0$, then the product of $k$ copies of the maximal ideal $m$ is $0$, and the lemma shows that $R$ is Artinian. $\square$

::: mathlib
`isArtinianRing_iff_isNilpotent_maximalIdeal` · `Mathlib.RingTheory.HopkinsLevitzki`

The corollary, with `[IsNoetherianRing R] [IsLocalRing R]` and conclusion `IsArtinianRing R ↔ IsNilpotent (IsLocalRing.maximalIdeal R)`.

<?decl isArtinianRing_iff_isNilpotent_maximalIdeal?>
:::

**Corollary (Reduced Artinian rings).** Let $R$ be Artinian and reduced, with maximal ideals $m_1, \dots, m_n$. Then $R \cong R/m_1 \times \cdots \times R/m_n$, a finite product of fields.

*Proof.* By Section 2 the Jacobson radical equals the nilradical, and the nilradical is $0$ since $R$ is reduced. So $J(R)^1 = 0$, and the structure theorem with $k = 1$ gives the isomorphism. Each $R/m_i$ is a field. $\square$

In the library this is `IsArtinianRing.equivPi`, an isomorphism of `R`-algebras onto a product indexed by `MaximalSpectrum R`.

The comparison of the two chain conditions holds for modules too, under a hypothesis on the ring. In the next theorem only, $R$ need not be commutative, and a module is a left module. A ring $R$ is semiprimary if $J(R)^k = 0$ for some $k$ and $R/J(R)$ is a semisimple ring in the sense of Section 5. A commutative Artinian ring is semiprimary: $J(R)$ is nilpotent by Section 2, and $R/J(R)$ is Artinian with zero Jacobson radical, so it is semisimple by the proposition on Artinian modules with zero radical in Section 2.

**Theorem (Hopkins-Levitzki).** Let $R$ be a semiprimary ring and $M$ an $R$-module. Then $M$ is Noetherian if and only if $M$ is Artinian.

*Proof.* Write $J = J(R)$ and let $J^k = 0$.

Step 1. Let $N$ be a semisimple module. By the lemmas of Section 5, $N = \bigoplus_{i \in I} S_i$ for simple submodules $S_i$. Assume that $I$ is infinite, and choose distinct $i_1, i_2, \dots$ in $I$. Then the submodules $S_{i_1} \oplus \cdots \oplus S_{i_n}$ form a strictly ascending chain, and the sums of the $S_i$ with $i \notin \{i_1, \dots, i_n\}$ form a strictly descending chain. So a Noetherian or Artinian semisimple module has $I$ finite. Conversely, if $I = \{1, \dots, n\}$ is finite, then $N$ is Noetherian and Artinian by induction on $n$. A simple module has only two submodules, and the exact sequence $0 \to S_1 \oplus \cdots \oplus S_{n-1} \to N \to S_n \to 0$, with Section 2 and Chapter 3, Section 1, gives the step. So for a semisimple module, Noetherian and Artinian are the same condition.

Step 2. Let $0 \le i < k$ and $Q_i = J^i M / J^{i+1} M$. The ideal $J$ kills $Q_i$, so $Q_i$ is a module over $\bar R = R/J$, and its $R$-submodules are its $\bar R$-submodules. The ring $\bar R$ is semisimple, so $\bar R$ is a sum of simple modules. A free $\bar R$-module is then a sum of simple modules, and $Q_i$ is a quotient of a free module. The image of a simple module is $0$ or simple, so $Q_i$ is a sum of simple modules, and it is semisimple by the lemma on sums of simple modules in Section 5.

Step 3. Assume that $M$ is Noetherian. Then every $J^i M$ and every $Q_i$ is Noetherian. By Steps 1 and 2 every $Q_i$ is Artinian. Prove by downward induction on $i$ that $J^i M$ is Artinian. For $i = k$, $J^k M = 0$. If $J^{i+1} M$ is Artinian, then the exact sequence $0 \to J^{i+1} M \to J^i M \to Q_i \to 0$ and Section 2 give that $J^i M$ is Artinian. For $i = 0$ this says that $M$ is Artinian. The converse is the same argument with the two conditions exchanged. $\square$

For $M = R$ this shows that a semiprimary ring that satisfies the descending chain condition on left ideals satisfies the ascending one. For a commutative ring this is one direction of the theorem of Akizuki-Hopkins. The proof of that theorem above is the same filtration argument, with the maximal ideals in place of the powers of $J$.

::: mathlib
`IsSemiprimaryRing.isNoetherian_iff_isArtinian` · `Mathlib.RingTheory.HopkinsLevitzki`

The theorem, for `[Ring R] [IsSemiprimaryRing R]` and any `R`-module `M`. The instance `instIsNoetherianRingOfIsArtinianRing` above is the case `M = R`, for a ring that need not be commutative.

<?decl IsSemiprimaryRing.isNoetherian_iff_isArtinian?>
:::

**Corollary (Modules over an Artinian ring).** Let $R$ be Artinian and $M$ an $R$-module. Then the following are equivalent: $M$ is finitely generated; $M$ is Noetherian; $M$ is Artinian; $M$ has finite length, that is, a finite chain of submodules $M = M_0 \supsetneq \cdots \supsetneq M_r = 0$ with simple quotients $M_{i-1}/M_i$.

*Proof idea.* A finitely generated module is Artinian by Section 2. An Artinian module is Noetherian by the theorem. A Noetherian module is finitely generated by Chapter 3, Section 1. If $M$ is Noetherian and Artinian, choose a maximal proper submodule $M_1$ of $M$, then a maximal proper submodule $M_2$ of $M_1$, and so on. The quotients are simple, and the DCC stops the chain at $0$. A module of finite length is Noetherian and Artinian by induction on $r$ with the exact sequences, as in Step 1. $\square$

In the library this is `IsArtinianRing.tfae`, a list of four conditions with `IsFiniteLength R M` for the last one.

### Examples

**Example (The ring $\mathbb{Z}/72$).** Here $72 = 2^3 \cdot 3^2$, the maximal ideals are $(2)$ and $(3)$, and $J = (6)$. In $\mathbb{Z}/72$, $6^2 = 36 \ne 0$ and $6^3 = 216 = 3 \cdot 72 = 0$, so the least $k$ is $3$. The ideal $(2)^3 = (8)$ and the ideal $(3)^3 = (27) = (9)$, since $\gcd(27, 72) = 9$. The structure theorem gives
$$\mathbb{Z}/72 \cong \mathbb{Z}/8 \times \mathbb{Z}/9,$$
the factorization of the Chinese remainder theorem of $\mathbb{Z}$. The factor $\mathbb{Z}/8$ is local with maximal ideal $(2)$, and $\mathbb{Z}/9$ is local with maximal ideal $(3)$.

**Example (Modules over a semiprimary ring).** Let $k$ be a field and $R = k[x]/(x^2)$. Then $J(R) = (\bar x)$, $J(R)^2 = 0$, and $R/J(R) \cong k$ is a field, so $R$ is semiprimary. Let $M = R^{(\mathbb{N})}$ be free with a basis indexed by $\mathbb{N}$. The quotients $M/\bar x M$ and $\bar x M$ are $k$-vector spaces of infinite dimension, so $M$ is neither Noetherian nor Artinian. The theorem says that these two conditions can only fail together.

**Counterexample (The semiprimary hypothesis is needed).** The Prüfer group $\mathbb{Z}[1/p]/\mathbb{Z}$ of Section 2 is an Artinian $\mathbb{Z}$-module that is not Noetherian. The ring $\mathbb{Z}$ is not semiprimary: $J(\mathbb{Z}) = 0$, and $\mathbb{Z}/J(\mathbb{Z}) = \mathbb{Z}$ is not semisimple by the counterexample of Section 5.

**Example (An idempotent).** Let $k$ be a field and $R = k[x]/(x^2(x - 1))$, a $k$-algebra of dimension $3$. Its maximal ideals are $(\bar x)$ and $(\bar x - 1)$, and $R \cong k[x]/(x^2) \times k[x]/(x - 1) \cong k[x]/(x^2) \times k$. The decomposition comes from the idempotent $e = 1 - \bar x^2$. Indeed $e^2 - e = e(e - 1) = -\bar x^2 (1 - \bar x^2) = \bar x^2(\bar x - 1)(\bar x + 1) = 0$. So $R = Re \times R(1 - e)$. The element $e$ is $1$ modulo $x^2$ and $0$ modulo $x - 1$, so $Re \cong k[x]/(x^2)$ and $R(1 - e) = R\bar x^2 \cong k$.

**Counterexample (Dimension $0$ is needed).** The ring $\mathbb{Z}$ is Noetherian and not Artinian. The prime $(0)$ is not maximal, so the theorem of Akizuki-Hopkins does not apply.

**Counterexample (The Noetherian hypothesis is needed).** Let $k$ be a field, $A = k[x_1, x_2, \dots]$ and $R = A/m^2$ with $m = (x_1, x_2, \dots)$. Write $\bar m = m/m^2$. Then $\bar m^2 = 0$, so every element of $\bar m$ is nilpotent and lies in every prime. Since $R/\bar m \cong k$ is a field, $\bar m$ is the only prime ideal, and every prime is maximal. But $\bar m$ is a $k$-vector space with basis $\bar x_1, \bar x_2, \dots$, and since $\bar m \cdot \bar m = 0$, every subspace of $\bar m$ is an ideal of $R$. By the lemma on vector spaces, $\bar m$ has strictly ascending and strictly descending chains of subspaces. So $R$ has dimension $0$ and is neither Noetherian nor Artinian.

### The library around it

Mathlib proves the comparison through semiprimary rings, which covers noncommutative rings. This section gives the commutative proof. A second form of the structure theorem uses localizations: when the prime spectrum is discrete, as for an Artinian ring, `MaximalSpectrum.toPiLocalizationEquiv` in `Mathlib.RingTheory.Spectrum.Prime.Topology` gives $R \cong \prod_m R_m$.

The class `IsSemiprimaryRing` is in `Mathlib.RingTheory.Jacobson.Semiprimary`. By `isSemiprimaryRing_iff`, a ring is semiprimary when $R / J(R)$ is semisimple and $J(R)$ is nilpotent. The same module proves that the Jacobson radical of a semisimple module is zero, `IsSemisimpleModule.jacobson_eq_bot`, and so `IsSemisimpleRing.jacobson_eq_bot` holds for a semisimple ring. The instance `instIsReducedOfIsSemisimpleRing` says that a commutative semisimple ring is reduced.

Common errors of a learner:

- `IsArtinianRing.quotNilradicalPowEquivPi` indexes the product by `MaximalSpectrum R`, not by a list of ideals. To get a product of `n` factors, compose with an equivalence of index types.
- An Artinian ring need not be reduced, so `IsArtinianRing.equivPi` needs `[IsReduced R]`.

### Exercises

1. (A) Write $\mathbb{Z}/600$ as a product of local Artinian rings.
2. (A) Find the idempotents of $\mathbb{Q}[x]/(x^3 - x)$ and the decomposition that they give.
3. (A) Show that a finite-dimensional algebra over a field has only finitely many prime ideals, and that all of them are maximal.
4. (B) Let $(R, m)$ be local Artinian. Show that every element of $R$ is a unit or nilpotent.
5. (B) Let $(R, m)$ be a Noetherian local ring with $m^k \ne m^{k+1}$ for all $k$. Show that $R$ is not Artinian. Hint: by Nakayama's lemma of Section 1, $m^k = m^{k+1}$ implies $m^k = 0$.
6. (B) Let $R$ be Artinian. Show that $\operatorname{Spec} R$ with the Zariski topology of Chapter 2 is finite and discrete.
7. (B) Let $k$ be a field and $R$ the ring of upper triangular $2 \times 2$ matrices over $k$. Show that $J(R)$ is the set of matrices with zero diagonal, that $J(R)^2 = 0$, and that $R/J(R) \cong k \times k$. Conclude that $R$ is semiprimary and that a left $R$-module is Noetherian if and only if it is Artinian.
8. (C) Let $R$ be Artinian and $M$ a finitely generated $R$-module. Show that $M$ has a chain of submodules $M = M_0 \supsetneq M_1 \supsetneq \cdots \supsetneq M_r = 0$ with each $M_{i-1}/M_i \cong R/m$ for a maximal ideal $m$. Hint: the lemma on a product of maximal ideals, applied to $M$ in place of $R$.

### Notes and history

Yasuo Akizuki proved the commutative case in 1935. Charles Hopkins and Jacob Levitzki proved in 1939 that a ring with the descending chain condition on left ideals satisfies the ascending one, for rings that need not be commutative. This section follows Atiyah and Macdonald, *Introduction to Commutative Algebra*, Chapter 8.

### Reference

<?reference?>
