---
title: Checking properties at maximal ideals
kind: theory
modules:
  - Mathlib.RingTheory.LocalProperties.Basic
  - Mathlib.RingTheory.LocalProperties.IntegrallyClosed
  - Mathlib.RingTheory.LocalProperties.Projective
  - Mathlib.RingTheory.LocalProperties.Injective
  - Mathlib.RingTheory.RingHomProperties
explains:
  E3: [IsIntegrallyClosed.of_localization_maximal]
  E2: [ideal_eq_bot_of_localization, LinearMap.split_surjective_of_localization_maximal, Module.injective_of_localization_maximal, Module.injective_of_isLocalizedModule, LocalizationPreserves, RingHom.LocalizationPreserves, RingHom.OfLocalizationSpan, RingHom.CodescendsAlong]
  E1: auto
lower:
  ideal_eq_bot_of_localization: "the form for ideals of the local principle Module.subsingleton_of_localization_maximal"
  LinearMap.split_surjective_of_localization_maximal: "a technical step of the proof of Module.projective_of_localization_maximal"
  Module.injective_of_localization_maximal: "the local principle for injective modules, a consequence of Baer's criterion and the localization of Hom for finitely presented modules"
  Module.injective_of_isLocalizedModule: "the companion of Module.injective_of_localization_maximal that passes injectivity to a localization, with the same proof"
  LocalizationPreserves: "a predicate on properties of rings that names one half of the local principle; the companion of OfLocalizationMaximal"
  RingHom.LocalizationPreserves: "the form of LocalizationPreserves for properties of ring maps, one of the conditions of RingHom.PropertyIsLocal"
  RingHom.OfLocalizationSpan: "a predicate on properties of ring maps that is one of the conditions of RingHom.PropertyIsLocal"
  RingHom.CodescendsAlong: "a predicate on properties of ring maps for descent along a base change, the algebraic part of descent theory of Volume 28"
families: []
requires: [V07.C08, V09, V10.C01]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Checking properties at maximal ideals

### Overview

Section 3 of this chapter surveys the local principle: many properties of rings, modules and maps hold if they hold after localization at each maximal ideal. This section proves the local principle in full for one property of rings, the property of being integrally closed. It also proves the local principle for split surjections and for injective modules, and it states the predicates that Mathlib uses to name local properties.

All the proofs follow one pattern. To show that an element $x$ lies in a submodule $N$, or that a module is zero, consider an ideal of $R$ that measures the failure: the ideal of the $r$ with $rx \in N$, or the annihilator of an element. The hypothesis at a maximal ideal $\mathfrak m$ gives an element of this ideal outside $\mathfrak m$. An ideal that is in no maximal ideal is the unit ideal, so the failure is empty.

For integrally closed domains, the ideal that measures the failure is the conductor of an element of the fraction field. For split surjections, it is the image of a map of Hom modules, and finite presentation lets Hom commute with localization.

### Definitions

**Definition (Properties preserved by localization).** A property $P$ of commutative rings is preserved by localization if $M^{-1}R$ has $P$ for each ring $R$ with $P$ and each submonoid $M \subseteq R$. This is `LocalizationPreserves P`. Together with `OfLocalizationMaximal P` of Section 3, it says that $P$ is a local property: $R$ has $P$ if and only if each $R_{\mathfrak m}$ has $P$.

**Definition (Local conditions on properties of ring maps).** Let $P$ be a property of ring maps $f : R \to S$.

1. $P$ is preserved by localization if $P(f)$ gives $P(M^{-1}R \to f(M)^{-1}S)$ for each submonoid $M$ of $R$. This is `RingHom.LocalizationPreserves P`.
2. $P$ holds when it holds on a cover of the source if $P(f)$ holds when there are $r_1, \dots, r_n$ that generate the unit ideal of $R$ with $P(R_{r_i} \to S_{r_i})$ for each $i$. This is `RingHom.OfLocalizationSpan P`.
3. $P$ codescends along a property $Q$ if, for each ring map $R \to R'$ with $Q$, the property $P$ for $R' \to R' \otimes_R S$ gives $P$ for $R \to S$. This is `RingHom.CodescendsAlong P Q`.

The first two conditions are parts of the structure `RingHom.PropertyIsLocal` of Section 3. In algebraic geometry, they let a property of ring maps define a property of morphisms of schemes. The third condition is descent: the usual case is a faithfully flat $R \to R'$, and properties such as finiteness and finite presentation codescend along it.

The integral closure of a domain $R$ in its fraction field $K$ is the set of the elements of $K$ that are roots of a monic polynomial with coefficients in $R$, as in Chapter 1, Section 2. The domain $R$ is integrally closed if its integral closure is $R$. For $x \in K$, the conductor of $x$ is the ideal $(R : x) = \{r \in R : rx \in R\}$. It is the unit ideal if and only if $x \in R$.

### Theorems and proofs

#### The local principle for ideals

**Proposition.** Let $I$ be an ideal of $R$. If $I R_{\mathfrak m} = 0$ for each maximal ideal $\mathfrak m$, then $I = 0$. This is `ideal_eq_bot_of_localization`.

*Proof.* Let $x \in I$. For each $\mathfrak m$, $x/1 = 0$ in $R_{\mathfrak m}$, so $sx = 0$ for some $s \notin \mathfrak m$. So the annihilator of $x$ is in no maximal ideal. It is the unit ideal, and $x = 1 \cdot x = 0$. $\square$

#### Integrally closed domains

**Theorem (Integral closure is local).** Let $R$ be a domain. If the localization $R_{\mathfrak m}$ is integrally closed for each maximal ideal $\mathfrak m$, then $R$ is integrally closed.

::: mathlib
`IsIntegrallyClosed.of_localization_maximal` · `Mathlib.RingTheory.LocalProperties.IntegrallyClosed`

Mathlib asks the hypothesis only for the maximal ideals $\mathfrak m \ne 0$, with `IsIntegrallyClosed (Localization.AtPrime p)`. If $0$ is a maximal ideal, then $R$ is a field and the statement is trivial. The form with `OfLocalizationMaximal` is `isIntegrallyClosed_ofLocalizationMaximal`.

<?decl IsIntegrallyClosed.of_localization_maximal?>
:::

*Proof.* Let $K$ be the fraction field of $R$. Each localization $R_{\mathfrak m}$ is a subring of $K$ that contains $R$, with the same fraction field $K$. If $0$ is a maximal ideal, then $R$ is a field, and $R = K$ is integrally closed. So assume that $R$ is not a field.

Let $x \in K$ be integral over $R$, with $x^n + a_{n-1} x^{n-1} + \dots + a_0 = 0$ and $a_i \in R$. Let $I = (R : x)$ be the conductor of $x$. The ideal $I$ measures the failure of $x$ to be in $R$.

Let $\mathfrak m$ be a maximal ideal. Then $\mathfrak m \ne 0$, since $R$ is not a field. The same equation shows that $x$ is integral over $R_{\mathfrak m}$, because $a_i \in R \subseteq R_{\mathfrak m}$. By the hypothesis, $x \in R_{\mathfrak m}$. So $x = a/s$ with $a \in R$ and $s \in R \setminus \mathfrak m$. Then $sx = a \in R$, so $s \in I$ and $s \notin \mathfrak m$. So $I \not\subseteq \mathfrak m$.

The ideal $I$ is in no maximal ideal. Each proper ideal is in a maximal ideal, by Krull's theorem (Volume 6, Chapter 2, Section 3). So $I = R$, and $1 \in I$. This means $x = 1 \cdot x \in R$. So each element of $K$ that is integral over $R$ is in $R$, and $R$ is integrally closed. $\square$

The converse also holds: a localization of an integrally closed domain is integrally closed (Chapter 1, Section 2). So being integrally closed is a local property of domains.

#### Split surjections and injective modules

**Proposition.** Let $f : M \to N$ be a map of $R$-modules with $N$ finitely presented. If for each maximal ideal $\mathfrak m$ there is $g_{\mathfrak m} : N_{\mathfrak m} \to M_{\mathfrak m}$ with $f_{\mathfrak m} \circ g_{\mathfrak m} = \mathrm{id}$, then there is $g : N \to M$ with $f \circ g = \mathrm{id}$. This is `LinearMap.split_surjective_of_localization_maximal`.

*Proof.* Consider the map $\Phi : \operatorname{Hom}_R(N, M) \to \operatorname{Hom}_R(N, N)$, $g \mapsto f \circ g$. Its image is a submodule $E$, and the goal is $\mathrm{id} \in E$. Since $N$ is finitely presented, $\operatorname{Hom}_R(N, -)$ commutes with localization (Volume 9, Chapter 2, Section 6). So $\Phi_{\mathfrak m}$ is the map $g \mapsto f_{\mathfrak m} \circ g$ from $\operatorname{Hom}(N_{\mathfrak m}, M_{\mathfrak m})$ to $\operatorname{Hom}(N_{\mathfrak m}, N_{\mathfrak m})$, and $E_{\mathfrak m}$ is its image. By the hypothesis, $\mathrm{id}/1 \in E_{\mathfrak m}$ for each $\mathfrak m$. By `Submodule.mem_of_localization_maximal` (Section 3), $\mathrm{id} \in E$. $\square$

Section 3 deduces from this proposition that a finitely presented module that is projective at each maximal ideal is projective, `Module.projective_of_localization_maximal`.

**Proposition.** Let $R$ be a Noetherian ring and $M$ an $R$-module. If $M_{\mathfrak m}$ is an injective $R_{\mathfrak m}$-module for each maximal ideal $\mathfrak m$, then $M$ is injective. This is `Module.injective_of_localization_maximal`.

*Proof.* By Baer's criterion (Volume 7, Chapter 8, Section 6), it is enough to show that for each ideal $I$ the restriction map $\rho : \operatorname{Hom}_R(R, M) \to \operatorname{Hom}_R(I, M)$ is surjective. Since $R$ is Noetherian, $I$ is finitely presented. So $\operatorname{Hom}_R(I, M)_{\mathfrak m} = \operatorname{Hom}_{R_{\mathfrak m}}(I_{\mathfrak m}, M_{\mathfrak m})$, and $\rho_{\mathfrak m}$ is the restriction map for the ideal $I_{\mathfrak m}$ of $R_{\mathfrak m}$. It is surjective by Baer's criterion for the injective module $M_{\mathfrak m}$. A map that is surjective at each maximal ideal is surjective, by `surjective_of_localized_maximal` (Section 3). $\square$

**Proposition.** Let $R$ be a Noetherian ring, $S$ a submonoid and $M$ an injective $R$-module. Then $S^{-1}M$ is an injective $S^{-1}R$-module. This is `Module.injective_of_isLocalizedModule`.

*Proof idea.* Each ideal of $S^{-1}R$ is $S^{-1}I$ for an ideal $I$ of $R$. A map $S^{-1}I \to S^{-1}M$ comes from a map $I \to M$ divided by an element of $S$, since $I$ is finitely presented and Hom commutes with localization. Extend $I \to M$ to $R \to M$ by Baer's criterion, and localize. Baer's criterion for $S^{-1}R$ gives the result. $\square$

The two propositions say that, over a Noetherian ring, being injective is a local property of modules. The hypothesis is used for the finite presentation of ideals.

### Examples

**Example (The cusp).** Let $k$ be a field and $R = k[t^2, t^3] \subseteq k[t]$, the ring of the polynomials with no term of degree $1$. Its fraction field is $k(t)$, since $t = t^3 / t^2$. The element $t$ is integral over $R$, a root of $X^2 - t^2$, and $t \notin R$. So $R$ is not integrally closed. The conductor of $t$ is $(R : t) = \{r \in R : rt \in R\}$. A polynomial $r \in R$ has $rt \in R$ if and only if $r$ has no constant term. So $(R : t) = \mathfrak m_0 = (t^2, t^3)$, the maximal ideal of the polynomials that vanish at $0$. By the proof of the theorem, $t \in R_{\mathfrak m}$ for each maximal ideal $\mathfrak m \ne \mathfrak m_0$: indeed $t = t^3 / t^2$, and $t^2 \notin \mathfrak m$ when $\mathfrak m$ is not $\mathfrak m_0$, since a maximal ideal that contains $t^2$ contains $t^6 = (t^3)^2$, so it contains $t^3$ because it is prime, and then it contains $\mathfrak m_0$. So the failure of integral closure is concentrated at the one point $\mathfrak m_0$, the cusp.

**Example (The integers).** For $R = \mathbb{Z}$, the localizations at the maximal ideals are the rings $\mathbb{Z}_{(p)}$. Each of them is a discrete valuation ring (Chapter 3), so it is integrally closed. By the theorem, $\mathbb{Z}$ is integrally closed. This is a second proof of a special case of the result of Chapter 1, Section 2 for unique factorization domains.

**Counterexample (A property that is not local).** Being Noetherian is preserved by localization, so it satisfies `LocalizationPreserves`. It does not satisfy `OfLocalizationMaximal`. The ring $R = \prod_{n \in \mathbb{N}} \mathbb{F}_2$ has $f^2 = f$ for each $f$. Each localization $R_{\mathfrak m}$ is a local ring whose elements are idempotent, so it is the field $\mathbb{F}_2$, which is Noetherian. But $R$ is not Noetherian: the ideals $I_n$ of the sequences that vanish after the index $n$ form a strictly increasing chain.

**Example (A split surjection).** Let $R = \mathbb{Z}$ and $f : \mathbb{Z}^2 \to \mathbb{Z}$, $(a, b) \mapsto 2a + 3b$. At each prime $p$, one of $2$ and $3$ is a unit of $\mathbb{Z}_{(p)}$, so $f_{(p)}$ has a section: $c \mapsto (c/2, 0)$ for $p \ne 2$ and $c \mapsto (0, c/3)$ for $p = 2$. By the proposition, $f$ has a section over $\mathbb{Z}$. Indeed $g(c) = (-c, c)$ works, since $2(-c) + 3c = c$.

### The library around it

- `ideal_eq_bot_of_localization`: an ideal that vanishes at each maximal ideal is zero, with the localized ideal as `IsLocalization.coeSubmodule`. The form with `Ideal.map` is `ideal_eq_bot_of_localization'`.
- `LinearMap.split_surjective_of_localization_maximal` in `Mathlib.RingTheory.LocalProperties.Projective`: a map onto a finitely presented module has a section if it has one at each maximal ideal.
- `Module.injective_of_localization_maximal` in `Mathlib.RingTheory.LocalProperties.Injective`: over a Noetherian ring, a module that is injective at each maximal ideal is injective. Mathlib asks `Small.{v} R` for the universe of the module.
- `Module.injective_of_isLocalizedModule`: over a Noetherian ring, a localization of an injective module is injective.
- `LocalizationPreserves`: the predicate that a property of rings passes to localizations.
- `RingHom.LocalizationPreserves`: the same predicate for a property of ring maps.
- `RingHom.OfLocalizationSpan`: the predicate that a property of ring maps holds if it holds on a cover of the source by sets $D(r_i)$. By `RingHom.ofLocalizationSpan_iff_finite`, finite covers are enough.
- `RingHom.CodescendsAlong`: the predicate that a property of ring maps descends along base change by maps with another property.

The proof of the theorem in Mathlib goes through `IsIntegrallyClosed.of_iInf_eq_bot`: a domain that is the intersection of integrally closed subrings of its fraction field is integrally closed. The equality $R = \bigcap_{\mathfrak m} R_{\mathfrak m}$ in the fraction field is `MaximalSpectrum.iInf_localization_eq_bot`. Reducedness is a second local property of rings, `isReduced_ofLocalizationMaximal`.

### Exercises

1. (A) Show that an element $x$ of a module $M$ is zero if $x/1 = 0$ in $M_{\mathfrak m}$ for each maximal ideal $\mathfrak m$, by the proof of the proposition on ideals.
2. (A) Show that the property of being a field is not preserved by localization in the sense of `LocalizationPreserves`. Hint: localize at a submonoid that contains $0$.
3. (B) Let $R = k[x, y]/(y^2 - x^3 - x^2)$, the nodal cubic. Find an element $u$ of the fraction field that is integral over $R$ and not in $R$, and compute its conductor. At which maximal ideal does $R$ fail to be integrally closed?
4. (B) Prove the equality $R = \bigcap_{\mathfrak m} R_{\mathfrak m}$ for a domain $R$, with the conductor argument of the theorem.
5. (B) Let $f : \mathbb{Z}^2 \to \mathbb{Z}$, $(a, b) \mapsto 6a + 10b$. Find the primes $p$ where $f_{(p)}$ is surjective, and explain why $f$ has no section.
6. (B) Show that the property of ring maps of being surjective satisfies `RingHom.LocalizationPreserves`.
7. (C) Show that $\mathbb{Q}/\mathbb{Z}$ is an injective $\mathbb{Z}$-module by checking that each localization $(\mathbb{Q}/\mathbb{Z})_{(p)}$ is injective over $\mathbb{Z}_{(p)}$, and identify this localization.

### Notes and history

The local principle for integral closure is the reason that the theory of Dedekind domains and of normal rings can be studied one maximal ideal at a time. A Noetherian domain is integrally closed if and only if each of its localizations at a prime is, and for a Noetherian domain of dimension $1$ this reduces the theory to discrete valuation rings. The local principle for injective modules over Noetherian rings is part of the theory of the injective hulls and the structure theorem of Matlis.

### Reference

<?reference?>
