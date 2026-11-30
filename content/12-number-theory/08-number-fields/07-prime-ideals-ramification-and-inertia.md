---
title: Prime ideals, ramification and inertia
kind: api
modules:
  - Mathlib.NumberTheory.RamificationInertia.Basic
  - Mathlib.NumberTheory.RamificationInertia.Ramification
  - Mathlib.NumberTheory.RamificationInertia.Inertia
  - Mathlib.NumberTheory.RamificationInertia.Valuation
  - Mathlib.NumberTheory.RamificationInertia.Galois
  - Mathlib.NumberTheory.RamificationInertia.HilbertTheory
  - Mathlib.NumberTheory.RamificationInertia.Unramified
  - Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
  - Mathlib.NumberTheory.NumberField.Discriminant.Different
  - Mathlib.NumberTheory.NumberField.ExistsRamified
  - Mathlib.NumberTheory.NumberField.Ideal.Basic
  - Mathlib.NumberTheory.NumberField.Ideal.Asymptotics
  - Mathlib.NumberTheory.NumberField.FractionalIdeal
explains:
  E2: [Ideal.exists_smul_eq_of_isGaloisGroup, Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn, Ideal.card_inertia_eq_ramificationIdxIn, IsInertiaField.rank_left, NumberField.Ideal.primesOverSpanEquivMonicFactorsMod, NumberField.absNorm_differentIdeal, NumberField.not_dvd_discr_iff_isUnramifiedIn, NumberField.exists_not_isUnramifiedIn, NumberField.torsionOrder_dvd_absNorm_sub_one, Ideal.inertiaDeg_eq_of_isGaloisGroup, Ideal.ramificationIdx_eq_of_isGaloisGroup, Ideal.inertiaDegIn, Ideal.ramificationIdxIn, NumberField.RingOfIntegers.exponent, NumberField.RingOfIntegers.exponent_eq_sInf, NumberField.RingOfIntegers.ZModXQuotSpanEquivQuotSpan, NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply, NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply, NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow, NumberField.natAbs_discr_eq_natAbs_discr_pow_mul_natAbs_discr_pow]
  E1: auto
lower:
  Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn: "the Galois case of the fundamental identity Ideal.sum_ramification_inertia_eq_finrank of Volume 10, where all terms are equal"
  Ideal.card_inertia_eq_ramificationIdxIn: "a step in the Galois theory of a prime, from the surjection of the decomposition group onto the residue Galois group; it gives the degree IsInertiaField.rank_left"
  Ideal.inertiaDeg_eq_of_isGaloisGroup: "a consequence of the transitivity Ideal.exists_smul_eq_of_isGaloisGroup: an automorphism carries one residue field onto the other"
  Ideal.ramificationIdx_eq_of_isGaloisGroup: "a consequence of the transitivity Ideal.exists_smul_eq_of_isGaloisGroup: an automorphism permutes the factors of pB and keeps their exponents"
  Ideal.inertiaDegIn: "the common inertia degree of a Galois extension, a definition that Ideal.inertiaDeg_eq_of_isGaloisGroup makes independent of the prime"
  Ideal.ramificationIdxIn: "the common ramification index of a Galois extension, a definition that Ideal.ramificationIdx_eq_of_isGaloisGroup makes independent of the prime"
  NumberField.Ideal.primesOverSpanEquivMonicFactorsMod: "the number field form of the Kummer-Dedekind theorem KummerDedekind.normalizedFactors_ideal_map_eq_normalizedFactors_min_poly_mk_map of Section 1, for the ideal pZ"
  NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply: "the inertia degree part of the Kummer-Dedekind theorem of Section 1, read in the residue field of a factor"
  NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply: "the multiplicity part of the Kummer-Dedekind theorem of Section 1 for the ideal pZ"
  NumberField.RingOfIntegers.exponent: "the positive generator of the integers in the conductor of Z[theta], the hypothesis of the Kummer-Dedekind theorem in number field form"
  NumberField.RingOfIntegers.exponent_eq_sInf: "the characterization of NumberField.RingOfIntegers.exponent as the least positive integer of the conductor, from the definition by a generator"
  NumberField.RingOfIntegers.ZModXQuotSpanEquivQuotSpan: "the ring isomorphism that is the main step of the proof of the Kummer-Dedekind theorem for number fields"
  NumberField.absNorm_differentIdeal: "the number field case of the link between the different and the discriminant, a step to NumberField.not_dvd_discr_iff_isUnramifiedIn"
  NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow: "the tower formula for discriminants, from the multiplicativity of the different in a tower and NumberField.absNorm_differentIdeal"
  NumberField.natAbs_discr_eq_natAbs_discr_pow_mul_natAbs_discr_pow: "the discriminant of a compositum with coprime differents, a corollary of the tower formula natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow"
families: []
requires: [V10.C04, V11.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Prime ideals, ramification and inertia

### Overview

Let $L/K$ be an extension of number fields of degree $n$, and let $\mathfrak p$ be a nonzero prime of $\mathcal{O}_K$. The ideal $\mathfrak p \mathcal{O}_L$ factors as $\mathfrak P_1^{e_1} \cdots \mathfrak P_g^{e_g}$. The exponent $e_i$ is the ramification index of $\mathfrak P_i$, and the degree $f_i = [\mathcal{O}_L/\mathfrak P_i : \mathcal{O}_K/\mathfrak p]$ is its inertia degree. The fundamental identity is $\sum_i e_i f_i = n$. Volume 10, Chapter 4 defines $e$ and $f$ for general ring extensions and proves this identity.

This section is about the number theory that uses these invariants. In a Galois extension, the Galois group permutes the primes over $\mathfrak p$ transitively, so all $e_i$ are equal and all $f_i$ are equal, and $g e f = n$. The decomposition and inertia groups give a tower of fields with degrees $g$, $f$ and $e$. The Kummer-Dedekind theorem reads $e$ and $f$ off the factorization of a polynomial modulo $p$. A rational prime ramifies in $K$ exactly when it divides the discriminant, and each number field other than $\mathbb{Q}$ has a ramified prime. The section ends with some smaller results on ideals of $\mathcal{O}_K$: roots of unity modulo a prime, the number of ideals of bounded norm, and bases of fractional ideals.

### The library around it

#### Two forms of the invariants

The current definitions are `Ideal.ramificationIdx` and `Ideal.inertiaDeg` from `Mathlib.RingTheory.RamificationInertia`, treated in Volume 10, Chapter 4. For a prime `P : Ideal S` and a ring `R` below it, `P.ramificationIdx R` and `P.inertiaDeg R` are the invariants of `P` over the prime `P.under R`. The fundamental identity in this form is `Ideal.sum_ramification_inertia_eq_finrank`.

The modules `Mathlib.NumberTheory.RamificationInertia.Basic`, `.Ramification` and `.Inertia` hold an older form with the base ideal as an explicit argument: `Ideal.ramificationIdx' p P` is $\sup \{ n \mid p S \le P^n \}$ (`Ideal.ramificationIdx'_spec`), and `Ideal.inertiaDeg' p P` is the residue degree. In the index of this edition, all of `.Basic`, `Ideal.inertiaDeg'` and many unprimed lemma names of `.Ramification` are deprecated. Among them is the deprecated `Ideal.sum_ramification_inertia`, the old form of the fundamental identity. The lemmas about `Ideal.ramificationIdx'` still stand. Some examples are the tower formula `Ideal.ramificationIdx'_algebra_tower`, the localization criterion `Ideal.IsDedekindDomain.ramificationIdx'_eq_one_iff` and the count in the factorization `Ideal.IsDedekindDomain.ramificationIdx'_eq_normalizedFactors_count`. New code uses the unprimed forms. The module `Mathlib.NumberTheory.RamificationInertia.Valuation` has no declarations in this edition.

#### Galois extensions

`Mathlib.NumberTheory.RamificationInertia.Galois` works with a ring extension $A \subseteq B$ and a finite group $G$ that acts on $B$ with the predicate `IsGaloisGroup G A B`: the invariants of $G$ are $A$, and the action is faithful. The main example is $\mathcal{O}_K \subseteq \mathcal{O}_L$ with $G = \operatorname{Gal}(L/K)$. The set `p.primesOver B` is the set of primes of $B$ over $p$. The group $G$ acts on it (`Ideal.instMulActionElemPrimesOver`).

**Theorem (Transitivity).** Let $P$ and $Q$ be primes of $B$ over $p$. Then $\sigma P = Q$ for some $\sigma \in G$ (`Ideal.exists_smul_eq_of_isGaloisGroup`).

*Proof.* Assume that $Q \ne \sigma P$ for each $\sigma$. Primes over the same $p$ are incomparable, so $Q \not\subseteq \sigma P$ for each $\sigma$. By prime avoidance, there is $x \in Q$ outside all the primes $\sigma P$. The norm $N(x) = \prod_{\sigma \in G} \sigma(x)$ is in $A$ and in $Q$, so it is in $Q \cap A = p \subseteq P$. Since $P$ is prime, some factor $\sigma(x)$ is in $P$, so $x \in \sigma^{-1} P$. This is a contradiction. $\square$

The same statement for `galRestrict` is `Ideal.exists_comap_galRestrict_eq`, and the instance form is `Ideal.isPretransitive_of_isGaloisGroup`.

**Corollary.** All primes of $B$ over $p$ have the same ramification index and the same inertia degree (`Ideal.ramificationIdx_eq_of_isGaloisGroup`, `Ideal.inertiaDeg_eq_of_isGaloisGroup`).

*Proof.* Let $P$ and $Q$ be primes over $p$. By the theorem, $Q = \sigma P$ for some $\sigma \in G$. The ring automorphism $\sigma$ fixes $A$, so it induces an isomorphism $B/P \cong B/Q$ over $A/p$, and the inertia degrees agree. It also maps the ideal $pB$ to itself and the powers $P^n$ to $Q^n$. So $pB \subseteq P^n$ if and only if $pB \subseteq Q^n$, and the ramification indices agree. $\square$

**Definition (Common invariants).** For a prime $p$ of $A$, `Ideal.ramificationIdxIn p B` and `Ideal.inertiaDegIn p B` are the ramification index and the inertia degree of one prime of $B$ over $p$, chosen by choice, and $0$ if there is no such prime. By the corollary, the choice does not matter in the Galois case. For each prime $P$ over $p$ they equal `P.ramificationIdx A` and `P.inertiaDeg A` (`Ideal.ramificationIdxIn_eq_ramificationIdx`, `Ideal.inertiaDegIn_eq_inertiaDeg`).

**Corollary.** If $A$ and $B$ are domains, $B$ is finite and flat over $A$, and $p$ is prime, then $g \cdot (e \cdot f) = |G|$, with $g$ the number of primes over $p$ (`Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn`).

*Proof.* In the fundamental identity $\sum_{P} e_P f_P = [B : A] = |G|$, each of the $g$ terms is $e f$. $\square$

For $\mathbb{Z}[i]$ over $\mathbb{Z}$, with $|G| = 2$: the prime $2 = -i(1+i)^2$ has $g = 1$, $e = 2$, $f = 1$. The prime $5 = (2+i)(2-i)$ has $g = 2$, $e = f = 1$. The prime $3$ stays prime, so $g = e = 1$ and $f = 2$.

The decomposition group of $P$ is its stabilizer `MulAction.stabilizer G P`, and its inertia group `Ideal.inertia G P` is the subgroup of elements that act trivially on $B/P$. When the residue field extension is separable (the class `Algebra.HasSeparableResidueFieldsAt A B p`), the counts are as follows.

| Lean name | Statement |
|---|---|
| `Ideal.card_inertia_eq_ramificationIdxIn` | $|I_P| = e$ |
| `Ideal.card_stabilizer_eq_card_inertia_mul_finrank` | $|D_P| = |I_P| \cdot f$ |
| `Ideal.ncard_primesOver_mul_card_inertia_mul_finrank` | $g \cdot |I_P| \cdot f = |G|$ |
| `Ideal.ramificationIdxIn_mul_ramificationIdxIn` | $e$ is multiplicative in a tower |
| `Ideal.inertiaDegIn_mul_inertiaDegIn` | $f$ is multiplicative in a tower |

**Proposition.** If the residue extension at $P$ is separable, then $|I_P| = e$ (`Ideal.card_inertia_eq_ramificationIdxIn`).

*Proof.* The orbit of $P$ has $g$ elements, so $|D_P| = |G|/g = e f$ by the corollary. The map $D_P \to \operatorname{Gal}(\kappa(P)/\kappa(p))$ is surjective with kernel $I_P$, and the separability makes the Galois group of order $f$. So $|I_P| = ef/f = e$. $\square$

#### Decomposition and inertia fields

`Mathlib.NumberTheory.RamificationInertia.HilbertTheory` names the fixed fields of $D_P$ and $I_P$. For a Galois extension $L/K$ and a prime $P$ of $B$, the predicate `IsDecompositionField K L P D` says that an intermediate field $D$ is the fixed field of $D_P$, and `IsInertiaField K L P E` says the same for $E$ and $I_P$. Instances give the actual fixed fields. A field with the predicate is unique up to isomorphism (`IsDecompositionField.ringEquiv`, `IsInertiaField.ringEquiv`). The ring forms `Ideal.IsDecompositionRing` and `Ideal.IsInertiaRing` say the same thing for an intermediate ring.

**Theorem.** In the tower $K \subseteq D \subseteq E \subseteq L$, the degrees are $[D : K] = g$, $[E : D] = f$ and $[L : E] = e$.

In Lean these are `IsDecompositionField.rank_right`, `IsInertiaField.rank_decompositionField` and `IsInertiaField.rank_left`. The companions `IsDecompositionField.rank_left` ($[L : D] = e f$) and `IsInertiaField.rank_right` ($[E : K] = g f$) follow. The degrees follow from Galois theory and the counts of the previous table: $[L : E] = |I_P| = e$ and $[L : D] = |D_P| = e f$. Over $D$ the prime $P$ is the only prime above $P \cap D$ (`IsDecompositionField.primesOver_eq_singleton`), with the same $e$ and $f$ (`IsDecompositionField.ramificationIdx_eq`, `IsDecompositionField.inertiaDeg_eq`).

#### Unramified primes

An extension is unramified at a prime $P$ of $S$ (`Algebra.IsUnramifiedAt R P`) when the localization of $S$ at $P$ is unramified over $R$ in the sense of étale algebra. It is unramified over a prime $p$ of $R$ (`Algebra.IsUnramifiedIn S p`) when it is unramified at each prime over $p$. `Mathlib.NumberTheory.RamificationInertia.Unramified` connects these predicates with the ramification index.

| Lean name | Statement |
|---|---|
| `Ideal.ramificationIdx_eq_one_of_isUnramifiedAt` | unramified at $P$ gives $e_P = 1$ |
| `Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one` | over $\mathbb{Z}$-finite $R$ of characteristic $0$: unramified over $p$ iff $e_P = 1$ for all $P$ over $p$ |
| `Algebra.IsUnramifiedIn.ramificationIdx_eq_one` | the forward direction |
| `Algebra.isUnramifiedIn_iff_forall_of_isDedekindDomain` | unramified over $p$ iff unramified at each maximal $P$ over $p$ |

The residue fields of a number field are finite and so perfect. Thus the condition $e_P = 1$ is the full condition: the residue extension is separable without an extra hypothesis.

#### The Kummer-Dedekind theorem

Let $\theta \in \mathcal{O}_K$ generate $K$, and let $f$ be its minimal polynomial. The ring $\mathbb{Z}[\theta]$ can be smaller than $\mathcal{O}_K$. `Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind` measures the difference by `NumberField.RingOfIntegers.exponent θ`, the positive generator of the conductor $\{ x \in \mathbb{Z} \mid x \mathcal{O}_K \subseteq \mathbb{Z}[\theta] \}$. It is $1$ exactly when $\mathbb{Z}[\theta] = \mathcal{O}_K$ (`NumberField.RingOfIntegers.exponent_eq_one_iff`). A prime $p$ does not divide it exactly when the conductor and $p$ are coprime (`NumberField.RingOfIntegers.not_dvd_exponent_iff`). The finset `NumberField.RingOfIntegers.monicFactorsMod θ p` holds the monic irreducible factors of $\bar f \in \mathbb{F}_p[X]$ (`NumberField.RingOfIntegers.mem_monicFactorsMod_iff`).

**Theorem (Kummer-Dedekind).** Let $p$ be a prime that does not divide the exponent of $\theta$. Then the primes of $\mathcal{O}_K$ over $p$ correspond to the monic irreducible factors $\bar Q$ of $\bar f$. The prime of $\bar Q$ is $(p, Q(\theta))$, its ramification index is the multiplicity of $\bar Q$ in $\bar f$, and its inertia degree is $\deg \bar Q$.

This is the theorem of Section 1 for $R = \mathbb{Z}$, $S = \mathcal{O}_K$ and the ideal $p\mathbb{Z}$, and Section 1 proves it in full. In Lean the bijection is `NumberField.Ideal.primesOverSpanEquivMonicFactorsMod`. Its properties are `NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span` for the generators, `NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply` for $e$ and `NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply` for $f$. The primed forms `NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'` and `NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'` use the older invariants.

**Definition (Exponent).** The integers in the conductor of $\mathbb{Z}[\theta]$ form a nonzero ideal $d\mathbb{Z}$ of $\mathbb{Z}$, and `NumberField.RingOfIntegers.exponent θ` is its generator $d \geq 1$. It is the least positive integer in the conductor (`NumberField.RingOfIntegers.exponent_eq_sInf`).

*Proof.* The index $[\mathcal{O}_K : \mathbb{Z}[\theta]]$ annihilates the finite group $\mathcal{O}_K / \mathbb{Z}[\theta]$, so it is a positive integer in the conductor, and the ideal is nonzero. The positive elements of $d\mathbb{Z}$ are the multiples of $d$, and the least one is $d$. $\square$

**Proposition.** If $p \nmid d$, then $\mathbb{F}_p[X]/(\bar f) \cong \mathcal{O}_K / p\mathcal{O}_K$ as rings, by $X \mapsto \theta$ (`NumberField.RingOfIntegers.ZModXQuotSpanEquivQuotSpan`).

*Proof.* The map $\mathbb{Z}[X]/(f) \to \mathbb{Z}[\theta]$ is an isomorphism, so $\mathbb{F}_p[X]/(\bar f) \cong \mathbb{Z}[\theta]/p\mathbb{Z}[\theta]$. Choose $d' \in \mathbb{Z}$ with $d d' \equiv 1 \pmod p$. For $x \in \mathcal{O}_K$, $dx \in \mathbb{Z}[\theta]$ and $x \equiv d'(dx) \pmod{p\mathcal{O}_K}$, so the map $\mathbb{Z}[\theta] \to \mathcal{O}_K/p\mathcal{O}_K$ is surjective. Both $\mathbb{Z}[\theta]/p$ and $\mathcal{O}_K/p$ have $p^n$ elements, since both rings are free of rank $n$ over $\mathbb{Z}$. So the surjection is a bijection. $\square$

With this isomorphism, the primes of $\mathcal{O}_K$ over $p$ are the maximal ideals of $\mathbb{F}_p[X]/(\bar f)$, which are the ideals $(\bar Q)$, and the residue field $\mathbb{F}_p[X]/(\bar Q)$ has degree $\deg \bar Q$ over $\mathbb{F}_p$. The general theorem for an order is `Mathlib.NumberTheory.KummerDedekind` of Section 1.

For $K = \mathbb{Q}(i)$ and $\theta = i$: $\mathbb{Z}[i] = \mathcal{O}_K$, so each $p$ qualifies. Modulo $2$, $X^2 + 1 = (X+1)^2$, so $2$ has one prime $(2, 1+i)$ with $e = 2$. Modulo $5$, $X^2 + 1 = (X-2)(X+2)$, so $5$ splits into $(5, i-2)$ and $(5, i+2)$. Modulo $3$, $X^2 + 1$ is irreducible, so $3$ stays prime with $f = 2$.

#### The different and the discriminant

The different ideal `differentIdeal` and the general criterion `not_dvd_differentIdeal_iff` (a prime $P$ is unramified iff $P$ does not divide the different) are in Volume 10, Chapter 4. `Mathlib.NumberTheory.NumberField.Discriminant.Different` applies them to number fields.

**Theorem.** $N(\mathfrak D_{K/\mathbb{Q}}) = |d_K|$ (`NumberField.absNorm_differentIdeal`). For a prime $p$, $p \nmid d_K$ if and only if $p$ is unramified in $K$ (`NumberField.not_dvd_discr_iff_isUnramifiedIn`).

*Proof idea for the first statement.* The trace dual $\mathcal{O}_K^\vee = \{x \in K \mid \operatorname{Tr}(x\mathcal{O}_K) \subseteq \mathbb{Z}\}$ is the fractional ideal $\mathfrak D^{-1}$. In an integral basis, the Gram matrix of the trace form has determinant $d_K$, so $[\mathcal{O}_K^\vee : \mathcal{O}_K] = |d_K|$. The same index is $[\mathfrak D^{-1} : \mathcal{O}_K] = N(\mathfrak D)$.

*Proof of the second statement from the first.* The norm of $\mathfrak D$ is the product of $N(P)^{v_P(\mathfrak D)}$, and $N(P)$ is a power of the prime under $P$. So $p \mid N(\mathfrak D)$ if and only if some prime $P$ over $p$ divides $\mathfrak D$. By `not_dvd_differentIdeal_iff`, this is the case if and only if $K$ is ramified at some $P$ over $p$. $\square$

Other forms of the criterion are `NumberField.not_dvd_discr_iff_forall_liesOver` and `NumberField.not_dvd_discr_iff_forall_mem`. The module also proves $d_K \in \mathfrak D_{K/\mathbb{Q}}$ (`NumberField.discr_mem_differentIdeal`).

**Proposition (Tower formula).** For an extension $L/K$ of number fields, $|d_L| = N(\mathfrak D_{L/K}) \cdot |d_K|^{[L:K]}$ (`NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow`).

*Proof.* The different is multiplicative in a tower: $\mathfrak D_{L/\mathbb{Q}} = \mathfrak D_{L/K} \cdot \mathfrak D_{K/\mathbb{Q}}\mathcal{O}_L$ (`differentIdeal_eq_differentIdeal_mul_differentIdeal`). Take absolute norms. An ideal $I$ of $\mathcal{O}_K$ satisfies $N(I\mathcal{O}_L) = N(I)^{[L:K]}$. Then apply the theorem above to $L$ and to $K$. $\square$

A consequence is $d_K \mid d_L$ (`NumberField.discr_dvd_discr`).

**Proposition (Compositum).** Let $K_1, K_2 \subseteq L$ be linearly disjoint with $K_1 K_2 = L$, and assume that the differents of $K_1$ and $K_2$ generate coprime ideals of $\mathcal{O}_L$. Then $|d_L| = |d_{K_1}|^{[K_2 : \mathbb{Q}]} \cdot |d_{K_2}|^{[K_1 : \mathbb{Q}]}$ (`NumberField.natAbs_discr_eq_natAbs_discr_pow_mul_natAbs_discr_pow`).

*Proof idea.* The tower formula for $L/K_1$ gives $|d_L| = N(\mathfrak D_{L/K_1}) \cdot |d_{K_1}|^{[L : K_1]}$, and linear disjointness gives $[L : K_1] = [K_2 : \mathbb{Q}]$. The coprimality of the differents shows $\mathfrak D_{L/K_1} = \mathfrak D_{K_2/\mathbb{Q}}\mathcal{O}_L$, whose norm is $|d_{K_2}|^{[L : K_2]} = |d_{K_2}|^{[K_1 : \mathbb{Q}]}$.

For two Galois fields with coprime discriminants, `NumberField.linearDisjoint_of_isGalois_isCoprime_discr` gives the linear disjointness.

**Theorem (Existence of a ramified prime).** If $K \ne \mathbb{Q}$, then some prime $p$ ramifies in $K$ (`NumberField.exists_not_isUnramifiedIn`).

*Proof.* If $[K : \mathbb{Q}] > 1$, then $|d_K| > 2$ by the Minkowski bound (`NumberField.abs_discr_gt_two`). So $d_K$ has a prime factor $p$, and $p$ ramifies by the previous theorem. $\square$

The forms of `Mathlib.NumberTheory.NumberField.ExistsRamified` for a prime $P$ of $\mathcal{O}_K$ are `NumberField.exists_not_isUnramifiedAt_int` and, for Galois $K$, `NumberField.exists_not_isUnramifiedAt_int_of_isGalois`. In the language of étale algebras, `NumberField.finrank_eq_one_of_unramified` says that $\mathcal{O}_K$ unramified over $\mathbb{Z}$ forces $K = \mathbb{Q}$, and `bijective_algebraMap_int_of_finite_of_unramified` says that $\mathbb{Z}$ is the only such ring that is a domain and finite over $\mathbb{Z}$.

#### Roots of unity modulo an ideal

`Mathlib.NumberTheory.NumberField.Ideal.Basic` reduces the roots of unity of $K$ modulo an ideal $I$. The map is `Ideal.torsionMapQuot I` from the torsion subgroup to $(\mathcal{O}_K/I)^\times$, and `Ideal.rootsOfUnityMapQuot` is the same map for the $n$-th roots of unity. If $N(I) \ne 1$ and $N(I)$ is coprime to the number $w$ of roots of unity, the map is injective (`Ideal.torsionMapQuot_injective`).

**Corollary.** For a nonzero prime $P$ with $N(P)$ coprime to $w$, $w \mid N(P) - 1$ (`NumberField.torsionOrder_dvd_absNorm_sub_one`).

*Proof.* The map embeds the cyclic group of order $w$ into $(\mathcal{O}_K/P)^\times$, which has order $N(P) - 1$. By Lagrange, $w \mid N(P) - 1$. $\square$

For $K = \mathbb{Q}(\zeta_n)$ this gives the classical fact that the primes $p \nmid n$ satisfy $N(P) \equiv 1 \pmod n$.

#### Counting ideals

`Mathlib.NumberTheory.NumberField.Ideal.Asymptotics` proves an asymptotic formula for the number of ideals of bounded norm:
$$\lim_{s \to \infty} \frac{\#\{ I \subseteq \mathcal{O}_K \mid N(I) \le s \}}{s} = \frac{2^{r_1} (2\pi)^{r_2} R_K h_K}{w_K \sqrt{|d_K|}}.$$
This is `NumberField.Ideal.tendsto_norm_le_div_atTop`, with the regulator `NumberField.Units.regulator` and the class number `NumberField.classNumber` of Section 2. The limit counts lattice points of a cone in the mixed space, and that count is not reproduced here. `NumberField.Ideal.tendsto_norm_le_and_mk_eq_div_atTop` gives the same limit for the ideals of one class, without the factor $h_K$.

#### Bases of fractional ideals

`Mathlib.NumberTheory.NumberField.FractionalIdeal` gives a fractional ideal $I$ of $K$ a $\mathbb{Z}$-basis `NumberField.fractionalIdealBasis K I`. For an invertible $I$, the rank is $[K : \mathbb{Q}]$ (`NumberField.fractionalIdeal_rank`), and `NumberField.basisOfFractionalIdeal K I` is the same basis seen as a $\mathbb{Q}$-basis of $K$. Its determinant in the integral basis has absolute value $N(I)$ (`NumberField.det_basisOfFractionalIdeal_eq_absNorm`). This is the covolume identity that the asymptotic count and the class group section use.

#### Common errors

1. The two forms of the ramification index take their arguments in a different order. `Ideal.ramificationIdx'` takes the lower ideal first (`p.ramificationIdx' P`), and `Ideal.ramificationIdx` takes the prime and then the ring (`P.ramificationIdx R`). A rewrite with a lemma of one form fails on a goal of the other form.
2. The results on inertia groups need the instance `Algebra.HasSeparableResidueFieldsAt A B p`. If instance search does not find it in a general setting, give it by hand: it holds when the residue fields are perfect, for example finite.
3. The primes above $p$ are a `Set` in `Ideal.primesOver`, so the count is `Set.ncard`. The Galois statements use `(p.primesOver B).ncard`. The finset `IsDedekindDomain.primesOverFinset` belongs to the deprecated older form.

### Exercises

1. (A) Use the Kummer-Dedekind theorem with $\theta = \sqrt{-5}$ to factor $2$, $3$ and $7$ in $\mathbb{Z}[\sqrt{-5}]$. For each prime, give $g$, $e$ and $f$, and check $g e f = 2$.
2. (A) In a Galois extension of degree $6$, list the possible triples $(g, e, f)$.
3. (B) Show that $2$ is ramified in $\mathbb{Q}(\sqrt d)$ for $d \equiv 2, 3 \pmod 4$ and unramified for $d \equiv 1 \pmod 4$, with the discriminant criterion.
4. (B) Let $K = \mathbb{Q}(\zeta_3)$, with $w = 6$. Use the corollary on roots of unity to show that $N(P) \equiv 1 \pmod 6$ for each prime $P$ over a prime $p \ge 5$. Conclude that a prime $p \equiv 2 \pmod 3$ with $p \ge 5$ stays prime in $\mathcal{O}_K$.
5. (B) Show that in an abelian extension, the decomposition group and the inertia group of $P$ depend only on $p$, and not on $P$.
6. (C) Show that if $L/K$ is Galois and $p$ is unramified in $L$, then $D_P$ is cyclic of order $f$.

### Reference

<?reference?>
