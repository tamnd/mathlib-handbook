---
title: Images and embeddings of maps of spectra
kind: theory
modules:
  - Mathlib.RingTheory.Spectrum.Prime.Topology
  - Mathlib.RingTheory.Spectrum.Prime.Homeomorph
  - Mathlib.RingTheory.Spectrum.Prime.Module
  - Mathlib.RingTheory.Spectrum.Prime.Polynomial
  - Mathlib.RingTheory.Spectrum.Prime.TensorProduct
explains:
  E2: [PrimeSpectrum.isClosedEmbedding_comap_of_surjective, PrimeSpectrum.localization_comap_range, PrimeSpectrum.localization_away_comap_range, PrimeSpectrum.localization_comap_isEmbedding, PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical, PrimeSpectrum.denseRange_comap_iff_minimalPrimes, PrimeSpectrum.stableUnderSpecialization_range_iff, PrimeSpectrum.isClosedMap_comap_of_isIntegral, PrimeSpectrum.isIntegral_of_isClosedMap_comap_mapRingHom, PrimeSpectrum.isHomeomorph_comap, PrimeSpectrum.isHomeomorph_comap_of_isPurelyInseparable, Module.isClosed_support, LocalizedModule.subsingleton_iff_disjoint, MvPolynomial.isOpenMap_comap_C, isNilpotent_tensor_residueField_iff, Polynomial.exists_image_comap_of_monic, PrimeSpectrum.isEmbedding_tensorProductTo_of_surjectiveOnStalks]
  E1: auto
lower:
  PrimeSpectrum.isClosedEmbedding_comap_of_surjective: "the topological form of the correspondence between the primes of R/I and the primes that contain I"
  PrimeSpectrum.localization_comap_range: "the topological form of the correspondence between the primes of a localization and the primes disjoint from the submonoid"
  PrimeSpectrum.localization_away_comap_range: "the special case of PrimeSpectrum.localization_comap_range for the powers of one element"
  PrimeSpectrum.localization_comap_isEmbedding: "the companion of PrimeSpectrum.localization_comap_range that gives the topology on the image"
  PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical: "a direct consequence of the description of closures by vanishing ideals, PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure"
  PrimeSpectrum.denseRange_comap_iff_minimalPrimes: "a variant of PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical stated with minimal primes"
  PrimeSpectrum.stableUnderSpecialization_range_iff: "a corollary of PrimeSpectrum.denseRange_comap_iff_minimalPrimes applied to the map from R modulo the kernel"
  PrimeSpectrum.isClosedMap_comap_of_isIntegral: "the topological form of the lying over theorem of Chapter 1, Section 3"
  PrimeSpectrum.isIntegral_of_isClosedMap_comap_mapRingHom: "the converse of PrimeSpectrum.isClosedMap_comap_of_isIntegral, a criterion that belongs to the theory of universally closed morphisms of schemes"
  PrimeSpectrum.isHomeomorph_comap: "a criterion that combines lying over and PrimeSpectrum.isClosedMap_comap_of_isIntegral for maps with nil kernel and radicial image"
  PrimeSpectrum.isHomeomorph_comap_of_isPurelyInseparable: "a special case of PrimeSpectrum.isHomeomorph_comap for the base change to a purely inseparable field extension"
  Module.isClosed_support: "a corollary of the description of the support of a finitely generated module by its annihilator, Module.mem_support_iff_of_finite"
  LocalizedModule.subsingleton_iff_disjoint: "the form of the local principle for the vanishing of a module on the open set D(f)"
  MvPolynomial.isOpenMap_comap_C: "the form of Polynomial.isOpenMap_comap_C for several variables, with the same proof"
  isNilpotent_tensor_residueField_iff: "a technical step of the proof of Chevalley's theorem, PrimeSpectrum.isConstructible_comap_image"
  Polynomial.exists_image_comap_of_monic: "a technical step of the proof of Chevalley's theorem, the case of a quotient by a monic polynomial"
  PrimeSpectrum.isEmbedding_tensorProductTo_of_surjectiveOnStalks: "an auxiliary result on fiber products of affine schemes, stated in the language of rings"
families: []
requires: [V09, V10.C01, V10.C07]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Images and embeddings of maps of spectra

### Overview

A ring map $f : R \to S$ gives the continuous map $f^* : \operatorname{Spec} S \to \operatorname{Spec} R$, $\mathfrak q \mapsto f^{-1}(\mathfrak q)$, of Section 2 of this chapter. This section collects the results that describe the image of $f^*$ and the topology on it. They are the supporting results of the theory of maps of spectra, and each of them is a translation of an algebraic fact into the language of the space.

There are four groups. Surjections and localizations give embeddings, and their images are a closed set $V(I)$ and a set of primes disjoint from a submonoid. The closure of the image is described by the kernel of $f$, and the image is closed as soon as it is stable under specialization. Integral maps give closed maps, and a map with a nil kernel whose image contains a power of each element gives a homeomorphism. Last, the section treats the support of a module, the image of the map of polynomial rings and the spectrum of a tensor product. These are steps on the way to Chevalley's theorem in Section 2.

The proofs use the tools of Sections 4 and 5. The closure of a set $T$ is $V(I(T))$. A module is zero if it is zero at each prime. And a prime of $S$ over a prime $\mathfrak p$ of $R$ is the same as a prime of the fiber $S \otimes_R \kappa(\mathfrak p)$.

### Definitions

The notation follows Section 5. For an ideal $J$ of $S$, the set $f^*(V(J))$ is contained in $V(f^{-1}(J))$, since a prime $\mathfrak q \supseteq J$ has $f^{-1}(\mathfrak q) \supseteq f^{-1}(J)$. The results below say when this inclusion is an equality.

For a module $M$ over $R$, the support $\operatorname{Supp} M$ is the set of primes $\mathfrak p$ with $M_{\mathfrak p} \ne 0$, as in Chapter 7. For $R \to T$, the map $\operatorname{Spec}(S \otimes_R T) \to \operatorname{Spec} S \times \operatorname{Spec} T$ sends a prime to its two contractions. It is `PrimeSpectrum.tensorProductTo`.

### Theorems and proofs

#### Quotients and localizations

**Proposition.** Let $f : R \to S$ be surjective with kernel $I$. Then $f^*$ is a closed embedding with image $V(I)$. This is `PrimeSpectrum.isClosedEmbedding_comap_of_surjective`.

*Proof.* By the correspondence theorem, $\mathfrak q \mapsto f^{-1}(\mathfrak q)$ is a bijection from the primes of $S \cong R/I$ to the primes of $R$ that contain $I$. So $f^*$ is injective with image $V(I)$. For an ideal $J$ of $S$, $f^*(V(J)) = V(f^{-1}(J))$, by the same correspondence. So $f^*$ is a continuous, injective and closed map, that is, a closed embedding. $\square$

**Proposition.** Let $M$ be a submonoid of $R$ and $S = M^{-1}R$. The map $f^*$ for $f : R \to S$ is an embedding, and its image is the set of primes $\mathfrak p$ with $\mathfrak p \cap M = \emptyset$. For $M = \{1, r, r^2, \dots\}$ the image is $D(r)$. These are `PrimeSpectrum.localization_comap_isEmbedding`, `PrimeSpectrum.localization_comap_range` and `PrimeSpectrum.localization_away_comap_range`.

*Proof.* The primes of $M^{-1}R$ correspond to the primes of $R$ disjoint from $M$, by $\mathfrak q \mapsto f^{-1}(\mathfrak q)$ and $\mathfrak p \mapsto M^{-1}\mathfrak p$ (Volume 9, Chapter 2, Section 2). This gives the injectivity and the image. For $M$ the powers of $r$, a prime is disjoint from $M$ if and only if $r \notin \mathfrak p$, that is, $\mathfrak p \in D(r)$. For the topology, each ideal $J$ of $S$ is $M^{-1}f^{-1}(J)$, so a prime $\mathfrak q$ of $S$ contains $J$ if and only if $f^{-1}(\mathfrak q)$ contains $f^{-1}(J)$. So $f^*(V(J))$ is the trace of $V(f^{-1}(J))$ on the image, and $f^*$ is an embedding. $\square$

#### Dense and closed images

**Proposition.** The image of $f^*$ is dense if and only if $\ker f$ is contained in the nilradical of $R$. This is `PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical`.

*Proof.* The closure of the image is $V$ of its vanishing ideal, by Section 4. The vanishing ideal is $\bigcap_{\mathfrak q} f^{-1}(\mathfrak q) = f^{-1}(\sqrt{0_S})$. So the image is dense if and only if $f^{-1}(\sqrt{0_S}) \subseteq \sqrt{0_R}$. This contains the condition $\ker f \subseteq \sqrt{0_R}$. Conversely, if $\ker f \subseteq \sqrt{0_R}$ and $f(x)^n = 0$, then $x^n \in \ker f$ is nilpotent, so $x$ is nilpotent. $\square$

**Proposition.** The image of $f^*$ is dense if and only if it contains each minimal prime of $R$. This is `PrimeSpectrum.denseRange_comap_iff_minimalPrimes`.

*Proof.* Each prime contains a minimal prime, so the closures $V(\mathfrak p)$ of the minimal primes cover $\operatorname{Spec} R$. This gives one direction. Conversely, let the image be dense and $\mathfrak p$ be minimal. Localize at $\mathfrak p$: $R_{\mathfrak p}$ has the single prime $\mathfrak p R_{\mathfrak p}$. The ring $S_{\mathfrak p} = S \otimes_R R_{\mathfrak p}$ is not zero, since otherwise $f(s) = 0$ for some $s \notin \mathfrak p$, and $s \in \ker f \subseteq \sqrt 0 \subseteq \mathfrak p$ by the last proposition. A prime of $S_{\mathfrak p}$ contracts to $\mathfrak p R_{\mathfrak p}$, so its contraction to $S$ is a prime over $\mathfrak p$. $\square$

**Proposition.** The image of $f^*$ is closed if and only if it is stable under specialization. This is `PrimeSpectrum.stableUnderSpecialization_range_iff`.

*Proof.* A closed set is stable under specialization. Conversely, let the image be stable under specialization. Its closure is $V(\ker f)$, by the proof above, since $f^{-1}(\sqrt{0_S})$ and $\ker f$ have the same radical. Let $\mathfrak p \supseteq \ker f$ and choose a prime $\mathfrak p_0 \subseteq \mathfrak p$ minimal over $\ker f$. The map $R / \ker f \to S$ is injective, so its image is dense, and it contains the minimal prime $\mathfrak p_0 / \ker f$ by the last proposition. So $\mathfrak p_0$ is in the image of $f^*$, and $\mathfrak p$ is a specialization of $\mathfrak p_0$. So $\mathfrak p$ is in the image. $\square$

#### Integral maps and homeomorphisms

**Proposition.** If $f : R \to S$ is integral, then $f^*$ is a closed map, and $f^*(V(J)) = V(f^{-1}(J))$ for each ideal $J$ of $S$. This is `PrimeSpectrum.isClosedMap_comap_of_isIntegral`.

*Proof.* Each closed set of $\operatorname{Spec} S$ is $V(J)$. Put $I = f^{-1}(J)$. The induced map $R/I \to S/J$ is injective and integral. By the lying over theorem of Chapter 1, Section 3, each prime of $R/I$ is the contraction of a prime of $S/J$. So each prime $\mathfrak p \supseteq I$ is $f^{-1}(\mathfrak q)$ for a prime $\mathfrak q \supseteq J$, and $f^*(V(J)) = V(I)$. $\square$

**Proposition.** Let $f : R \to S$. If the map $\operatorname{Spec} S[X] \to \operatorname{Spec} R[X]$ given by $f$ on the coefficients is closed, then $f$ is integral. This is `PrimeSpectrum.isIntegral_of_isClosedMap_comap_mapRingHom`.

*Proof idea.* Let $s \in S$. The closed set $V(1 - sX)$ of $\operatorname{Spec} S[X]$ does not meet $V(X)$. Its image is closed, and it does not meet $V(X)$ in $\operatorname{Spec} R[X]$. So the image is $V(I)$ with $I + (X) = R[X]$, and $I$ contains an element $g = 1 + a_1 X + \dots + a_d X^d$ whose image in $S[X]$ has a power in $(1 - sX)$. Put $X = 1/s$ in $S[1/s]$: then $s^d g(1/s) = s^d + a_1 s^{d - 1} + \dots + a_d$ is nilpotent in $S[1/s]$. Clearing the denominators gives a monic equation for $s$ over $R$. $\square$

The two propositions say that $f$ is integral if and only if the map of spectra stays closed after the base change to polynomial rings. This is the form that algebraic geometry uses: integral morphisms are universally closed.

**Proposition.** Let $f : R \to S$ be a ring map with $\ker f$ in the nilradical of $R$, such that for each $x \in S$ some power $x^n$ with $n > 0$ is in $f(R)$. Then $f^*$ is a homeomorphism. This is `PrimeSpectrum.isHomeomorph_comap`.

*Proof.* Each $x \in S$ is a root of $X^n - f(r)$, so $f$ is integral. By the last proposition but one, $f^*$ is continuous and closed. It is surjective: each prime of $R$ contains $\ker f$, so it is a prime of $R / \ker f$, and lying over for the injective integral map $R / \ker f \to S$ gives a prime of $S$ above it. It is injective: if $f^{-1}(\mathfrak q) = f^{-1}(\mathfrak q')$ and $x \in \mathfrak q$, write $x^n = f(r)$. Then $r \in f^{-1}(\mathfrak q) = f^{-1}(\mathfrak q')$, so $x^n \in \mathfrak q'$ and $x \in \mathfrak q'$. A continuous, closed bijection is a homeomorphism. $\square$

**Corollary.** Let $K/k$ be a purely inseparable extension of fields and $R$ a $k$-algebra. The map $\operatorname{Spec}(R \otimes_k K) \to \operatorname{Spec} R$ is a homeomorphism. This is `PrimeSpectrum.isHomeomorph_comap_of_isPurelyInseparable`.

*Proof.* The map $R \to R \otimes_k K$ is injective, since $K$ is a free $k$-module. If $k$ has characteristic $0$, then $K = k$. If $k$ has characteristic $p$, each $a \in K$ has $a^{p^m} \in k$ for some $m$. In characteristic $p$, the map $x \mapsto x^{p^m}$ is additive. So $(\sum_i r_i \otimes a_i)^{p^m} = \sum_i r_i^{p^m} \otimes a_i^{p^m}$ lies in $R \otimes_k k = R$ for $m$ large. Apply the proposition. $\square$

#### Supports, polynomial rings and tensor products

**Proposition.** Let $M$ be an $R$-module and $f \in R$. Then $M_f = 0$ if and only if $D(f)$ does not meet $\operatorname{Supp} M$. This is `LocalizedModule.subsingleton_iff_disjoint`.

*Proof.* The primes of $R_f$ are the primes $\mathfrak p \in D(f)$, and the localization of $M_f$ at $\mathfrak p R_f$ is $M_{\mathfrak p}$. A module is zero if and only if it is zero at each prime. So $M_f = 0$ if and only if $M_{\mathfrak p} = 0$ for each $\mathfrak p \in D(f)$. $\square$

**Proposition.** If $M$ is a finitely generated $R$-module, then $\operatorname{Supp} M = V(\operatorname{Ann} M)$, so the support is closed. This is `Module.isClosed_support`.

*Proof.* Let $m_1, \dots, m_n$ generate $M$. Then $M_{\mathfrak p} = 0$ if and only if each $m_i$ is killed by some $s_i \notin \mathfrak p$. Then $s = s_1 \cdots s_n \notin \mathfrak p$ kills $M$, so $\operatorname{Ann} M \not\subseteq \mathfrak p$. Conversely, an element $s \in \operatorname{Ann} M$ outside $\mathfrak p$ kills $M_{\mathfrak p}$. This is `Module.mem_support_iff_of_finite`. $\square$

**Proposition.** For each set $\sigma$ of variables, the map $\operatorname{Spec} R[X_i : i \in \sigma] \to \operatorname{Spec} R$ is open. This is `MvPolynomial.isOpenMap_comap_C`.

*Proof.* The proof is the proof of `Polynomial.isOpenMap_comap_C` in Section 2. A prime $\mathfrak p$ is in the image of $D(g)$ if and only if $g$ is not nilpotent in the fiber $\kappa(\mathfrak p)[X_i : i \in \sigma]$. This ring is a domain, so the condition is that some coefficient of $g$ is not in $\mathfrak p$. So the image of $D(g)$ is open, and the sets $D(g)$ form a basis. $\square$

**Proposition.** Let $A$ be an $R$-algebra that is free of rank $n$ as an $R$-module, let $a \in A$ and let $\mathfrak p$ be a prime of $R$. Let $\chi(X) = X^n + c_{n-1} X^{n-1} + \dots + c_0$ be the characteristic polynomial of multiplication by $a$. Then $a$ is nilpotent in $A \otimes_R \kappa(\mathfrak p)$ if and only if $c_0, \dots, c_{n-1} \in \mathfrak p$. This is `isNilpotent_tensor_residueField_iff`.

*Proof.* The characteristic polynomial of multiplication by $a$ on the $\kappa(\mathfrak p)$-vector space $A \otimes_R \kappa(\mathfrak p)$ is the image of $\chi$. An endomorphism of a vector space of dimension $n$ is nilpotent if and only if its characteristic polynomial is $X^n$: by the theorem of Cayley and Hamilton in one direction, and by the eigenvalues over an algebraic closure in the other. $\square$

**Proposition.** Let $g, h \in R[X]$ with $g$ monic. The image of $V(g) \setminus V(h)$ in $\operatorname{Spec} R$ is the complement of $V(t)$ for a set $t \subseteq R$, so it is open. This is `Polynomial.exists_image_comap_of_monic`.

*Proof.* Put $A = R[X]/(g)$. It is free of rank $\deg g$ over $R$, and $V(g) \setminus V(h)$ is the image of $D(\bar h)$ in $\operatorname{Spec} A$. A prime $\mathfrak p$ is in the image if and only if $\bar h$ is not nilpotent in the fiber $A \otimes_R \kappa(\mathfrak p)$. By the last proposition, this holds if and only if some coefficient $c_i$ with $i < \deg g$ of the characteristic polynomial of $\bar h$ is not in $\mathfrak p$. So $t = \{c_0, \dots, c_{\deg g - 1}\}$. $\square$

**Proposition.** Let $R \to T$ be surjective on stalks, in the sense of Section 3, and let $S$ be an $R$-algebra. Then $\operatorname{Spec}(S \otimes_R T) \to \operatorname{Spec} S \times \operatorname{Spec} T$ is an embedding. This is `PrimeSpectrum.isEmbedding_tensorProductTo_of_surjectiveOnStalks`.

*Proof idea.* For each $x \in S \otimes_R T$ and each prime $\mathfrak q$ of $T$, surjectivity on stalks gives $t \notin \mathfrak q$ and $r \in R$ with $rt \notin \mathfrak q$ and $(1 \otimes rt) x = a \otimes t$ for some $a \in S$. This is `RingHom.SurjectiveOnStalks.exists_mul_eq_tmul`. A prime contains $a \otimes t$ if and only if one of its two contractions contains $a$ or $t$. So near each point, membership of $x$ in a prime is decided by the two contractions. This gives the injectivity, and it writes each $D(x)$ as a union of traces of open sets $D(a) \times D(t)$. $\square$

### Examples

**Example (An image that is not closed).** Let $f : \mathbb{Z} \to \mathbb{Z}[1/2]$. The image of $f^*$ is $D(2)$, the set of primes other than $(2)$, by the proposition on localizations. It contains the generic point $(0)$, and $(2)$ is a specialization of $(0)$. So the image is not stable under specialization, and it is not closed. It is dense, since $\ker f = 0$.

**Example (A closed image).** Let $f : \mathbb{Z} \to \mathbb{Z}[i]$. This map is integral, since $i^2 + 1 = 0$. So $f^*$ is closed, and its image is $V(\ker f) = V(0) = \operatorname{Spec} \mathbb{Z}$. Each prime $p$ has a prime of $\mathbb{Z}[i]$ above it: $(1 + i)$ over $2$, $(3)$ over $3$, and $(2 + i)$ and $(2 - i)$ over $5$.

**Example (The Frobenius map).** Let $R$ be a ring of characteristic $p$ and $F : R \to R$, $x \mapsto x^p$. Its kernel is the set of $x$ with $x^p = 0$, which is in the nilradical, and each $x$ has $x^p = F(x)$ in the image. So $F^*$ is a homeomorphism. In fact $F^{-1}(\mathfrak q) = \mathfrak q$ for each prime $\mathfrak q$, since $x^p \in \mathfrak q$ if and only if $x \in \mathfrak q$. So $F^*$ is the identity map.

**Example (The support of a cyclic module).** Let $M = \mathbb{Z}/12$ over $\mathbb{Z}$. Its annihilator is $(12)$, so $\operatorname{Supp} M = V(12) = \{(2), (3)\}$, a closed set. By the proposition on localizations of modules, $M_f = 0$ exactly when $D(f)$ avoids $(2)$ and $(3)$, that is, when $6$ divides a power of $f$. For instance $M_6 = 0$ and $M_2 = \mathbb{Z}/3 \ne 0$.

**Example (A monic quotient).** Let $R = \mathbb{Z}$, $g = X^2 - 2$ and $h = X$. In $A = \mathbb{Z}[X]/(X^2 - 2)$ with basis $1, X$, multiplication by $X$ has the matrix with rows $(0, 2)$ and $(1, 0)$, and the characteristic polynomial $X^2 - 2$. So $t = \{-2, 0\}$, and the image of $V(g) \setminus V(X)$ is the complement of $V(2)$. Indeed, over $(2)$ the fiber is $\mathbb{F}_2[X]/(X^2)$, where $X$ is nilpotent.

### The library around it

- `PrimeSpectrum.isClosedEmbedding_comap_of_surjective`: a surjective ring map gives a closed embedding of spectra.
- `PrimeSpectrum.localization_comap_range`: the image for a localization is the set of primes disjoint from the submonoid.
- `PrimeSpectrum.localization_away_comap_range`: the image for $R \to R_r$ is $D(r)$.
- `PrimeSpectrum.localization_comap_isEmbedding`: a localization gives an embedding of spectra.
- `PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical`: the image is dense if and only if the kernel is nil.
- `PrimeSpectrum.denseRange_comap_iff_minimalPrimes`: the image is dense if and only if it contains the minimal primes.
- `PrimeSpectrum.stableUnderSpecialization_range_iff`: the image is closed if and only if it is stable under specialization.
- `PrimeSpectrum.isClosedMap_comap_of_isIntegral`: an integral map gives a closed map.
- `PrimeSpectrum.isIntegral_of_isClosedMap_comap_mapRingHom`: closedness after the base change to polynomial rings gives integrality.
- `PrimeSpectrum.isHomeomorph_comap` in `Mathlib.RingTheory.Spectrum.Prime.Homeomorph`: a nil kernel and powers in the image give a homeomorphism.
- `PrimeSpectrum.isHomeomorph_comap_of_isPurelyInseparable`: a purely inseparable base change gives a homeomorphism.
- `LocalizedModule.subsingleton_iff_disjoint` in `Mathlib.RingTheory.Spectrum.Prime.Module`: $M_f = 0$ if and only if $D(f)$ misses the support.
- `Module.isClosed_support`: the support of a finitely generated module is closed.
- `MvPolynomial.isOpenMap_comap_C` in `Mathlib.RingTheory.Spectrum.Prime.Polynomial`: the projection from the spectrum of a polynomial ring is open.
- `isNilpotent_tensor_residueField_iff`: nilpotence in a fiber of a finite free algebra, by the characteristic polynomial.
- `Polynomial.exists_image_comap_of_monic`: the image of $V(g) \setminus V(h)$ for a monic $g$ is open, with explicit equations.
- `PrimeSpectrum.isEmbedding_tensorProductTo_of_surjectiveOnStalks` in `Mathlib.RingTheory.Spectrum.Prime.TensorProduct`: the spectrum of a tensor product embeds into the product of the spectra.

### Exercises

1. (A) Find the image of $\operatorname{Spec} \mathbb{Z}/6 \to \operatorname{Spec} \mathbb{Z}$ and check that it is $V(6)$.
2. (A) Show that the image of $\operatorname{Spec} \mathbb{Q} \to \operatorname{Spec} \mathbb{Z}$ is dense but not closed.
3. (B) Let $f : k[x] \to k[x, y]/(xy - 1)$. Show that $\ker f = 0$, that the image of $f^*$ is $D(x)$, and that $f$ is not integral.
4. (B) Show that $\operatorname{Spec} R \to \operatorname{Spec} R/\sqrt 0$ is a homeomorphism in two ways: by the proposition on closed embeddings, and by the proposition on homeomorphisms.
5. (B) Let $M = \mathbb{Q}$ over $\mathbb{Z}$. Find $\operatorname{Supp} M$ and show that it is not closed. Which hypothesis of `Module.isClosed_support` fails?
6. (C) Let $S$ be an $R$-algebra that is finitely presented and flat as an $R$-module. Prove that the image of $\operatorname{Spec} S \to \operatorname{Spec} R$ is open and closed. Hint: use the rank function of Section 2.

### Notes and history

The closedness of integral maps is the topological form of the theorems of Cohen and Seidenberg. The criterion with polynomial rings is the affine form of the theorem that a morphism of schemes is integral if and only if it is affine and universally closed. The results on monic polynomials and characteristic polynomials are the steps of the proof of Chevalley's theorem on constructible sets in Section 2.

### Reference

<?reference?>
