---
title: The spectrum as a spectral space
kind: theory
modules:
  - Mathlib.RingTheory.Spectrum.Prime.Topology
  - Mathlib.RingTheory.Spectrum.Prime.LTSeries
explains:
  E3: [PrimeSpectrum.instSpectralSpace, minimalPrimes.equivIrreducibleComponents]
  E2: [PrimeSpectrum.isRadical_vanishingIdeal, PrimeSpectrum.zeroLocus_eq_iff, PrimeSpectrum.isClosed_iff_zeroLocus_radical_ideal, PrimeSpectrum.vanishingIdeal_anti_mono_iff, Ideal.minimalPrimes.equivIrreducibleComponents, IsLocalRing.closedPoint, PrimeSpectrum.discreteTopology_iff_finite_and_krullDimLE_zero, PrimeSpectrum.mulZeroAddOneEquivClopens, PrimeSpectrum.primeSpectrumProdHomeo, PrimeSpectrum.exist_ltSeries_mem_one_of_mem_last]
  E1: auto
lower:
  PrimeSpectrum.isRadical_vanishingIdeal: "a first step of the correspondence between closed sets and radical ideals, used for PrimeSpectrum.isClosed_iff_zeroLocus_radical_ideal"
  PrimeSpectrum.zeroLocus_eq_iff: "a direct corollary of PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical"
  PrimeSpectrum.isClosed_iff_zeroLocus_radical_ideal: "the form of PrimeSpectrum.isClosed_iff_zeroLocus with a radical ideal in place of a set"
  PrimeSpectrum.vanishingIdeal_anti_mono_iff: "the order reversal of the correspondence between closed sets and radical ideals, a two line consequence of PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure"
  Ideal.minimalPrimes.equivIrreducibleComponents: "the form of minimalPrimes.equivIrreducibleComponents for the closed set V(I), through the spectrum of R/I"
  IsLocalRing.closedPoint: "the maximal ideal of a local ring as a point of the spectrum, a name for the top element of the order"
  PrimeSpectrum.discreteTopology_iff_finite_and_krullDimLE_zero: "a corollary of PrimeSpectrum.isClosed_singleton_iff_isMaximal and the compactness of the spectrum"
  PrimeSpectrum.mulZeroAddOneEquivClopens: "the form of PrimeSpectrum.isIdempotentElemEquivClopens for semirings, with a pair of elements in place of an idempotent"
  PrimeSpectrum.primeSpectrumProdHomeo: "the topological form of PrimeSpectrum.primeSpectrumProd, a special case of the correspondence between clopen sets and idempotents"
  PrimeSpectrum.exist_ltSeries_mem_one_of_mem_last: "a technical step of the dimension theory of Chapter 7, obtained from PrimeSpectrum.exist_mem_one_of_mem_two by induction"
families: []
requires: [V09, V10.C07]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The spectrum as a spectral space

### Overview

Section 4 of this chapter builds the Zariski topology on $\operatorname{Spec} R$ and proves that it is a compact $T_0$ space whose closed points are the maximal ideals. This section continues the topological study. It proves that $\operatorname{Spec} R$ is a spectral space, and it describes the closed sets, the irreducible components and the clopen sets by ideals and elements of $R$.

The results form a dictionary between the ring and the space. Closed sets correspond to radical ideals, with the order reversed. Irreducible closed sets correspond to prime ideals, so the irreducible components correspond to the minimal primes. Clopen sets correspond to idempotents.

The spectral property is the main theorem. A spectral space is a compact, sober, quasi-separated space whose compact open sets form a basis. The theorem of Hochster says that each spectral space is the spectrum of some ring. So the spectral property is exactly what a space must have to be a prime spectrum, and this section proves the easy half of that statement.

The section ends with the discrete spectra and a step on chains of primes.

### Definitions

The notation follows Section 4. For a subset $S \subseteq R$, $V(S)$ is the set of primes that contain $S$. For a set $T$ of primes, $I(T) = \bigcap_{\mathfrak p \in T} \mathfrak p$ is its vanishing ideal. For $f \in R$, $D(f)$ is the complement of $V(f)$.

A topological space $X$ is sober if each irreducible closed set is the closure of exactly one point. It is quasi-separated if the intersection of two compact open sets is compact. It is spectral if it is $T_0$, compact, sober and quasi-separated, and its compact open sets form a basis of the topology. Volume 13, Chapter 10, Section 7 treats these notions in general. An irreducible component of $X$ is a maximal irreducible subset.

**Definition (Closed point of a local ring).** Let $R$ be a local ring with maximal ideal $\mathfrak m$. The closed point of $\operatorname{Spec} R$ is the point $\mathfrak m$. It is the only closed point, because $\mathfrak m$ is the only maximal ideal. Each prime is contained in $\mathfrak m$, so $\mathfrak m$ is in the closure $V(\mathfrak p)$ of each point $\mathfrak p$. So each nonempty closed set contains the closed point, and each open set that contains the closed point is the whole space.

### Theorems and proofs

#### Closed sets and radical ideals

**Lemma.** For each set $T$ of primes, the vanishing ideal $I(T)$ is a radical ideal. This is `PrimeSpectrum.isRadical_vanishingIdeal`.

*Proof.* Let $f^n \in I(T)$. Then $f^n \in \mathfrak p$ for each $\mathfrak p \in T$. Since $\mathfrak p$ is prime, $f \in \mathfrak p$. So $f \in I(T)$. $\square$

**Proposition.** For ideals $I$ and $J$ of $R$, $V(I) = V(J)$ if and only if $\sqrt I = \sqrt J$. This is `PrimeSpectrum.zeroLocus_eq_iff`.

*Proof.* By the theorem of Section 1 on `PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical`, $I(V(I)) = \sqrt I$ and $I(V(J)) = \sqrt J$. So $V(I) = V(J)$ gives $\sqrt I = \sqrt J$. Conversely, $V(I) = V(\sqrt I)$, because a prime contains $I$ if and only if it contains $\sqrt I$. So $\sqrt I = \sqrt J$ gives $V(I) = V(J)$. $\square$

**Proposition.** A set $Z \subseteq \operatorname{Spec} R$ is closed if and only if $Z = V(I)$ for a radical ideal $I$. This is `PrimeSpectrum.isClosed_iff_zeroLocus_radical_ideal`.

*Proof.* A set $V(I)$ is closed. Conversely, if $Z$ is closed, then $Z$ is its own closure, and the closure is $V(I(Z))$ by the theorem on closures of Section 4. The ideal $I(Z)$ is radical by the lemma. $\square$

**Proposition.** Let $s, t \subseteq \operatorname{Spec} R$ with $t$ closed. Then $s \subseteq t$ if and only if $I(t) \subseteq I(s)$. This is `PrimeSpectrum.vanishingIdeal_anti_mono_iff`.

*Proof.* If $s \subseteq t$, each element that vanishes on $t$ vanishes on $s$. Conversely, if $I(t) \subseteq I(s)$, then $s \subseteq V(I(s)) \subseteq V(I(t)) = t$, where the last equality holds because $t$ is closed. $\square$

So the maps $Z \mapsto I(Z)$ and $I \mapsto V(I)$ are inverse bijections between the closed sets of $\operatorname{Spec} R$ and the radical ideals of $R$, and both reverse inclusions.

#### The spectral property

The proof needs one fact on compact open sets.

**Lemma (Compact open sets).** Each set $D(f)$ is compact. An open set of $\operatorname{Spec} R$ is compact if and only if it is a finite union $D(f_1) \cup \dots \cup D(f_n)$.

*Proof.* The localization map $R \to R_f$ gives a continuous map $\operatorname{Spec} R_f \to \operatorname{Spec} R$ whose image is $D(f)$, by `PrimeSpectrum.localization_away_comap_range` (Section 6 of this chapter). The space $\operatorname{Spec} R_f$ is compact by the theorem of Section 4, and a continuous image of a compact space is compact. So $D(f)$ is compact, and a finite union of such sets is compact. Conversely, let $U$ be a compact open set. The sets $D(f)$ form a basis, so $U$ is a union of sets $D(f)$ contained in $U$. By compactness finitely many of them cover $U$. $\square$

**Theorem (The spectrum is spectral).** For each commutative ring $R$, the space $\operatorname{Spec} R$ is a spectral space.

::: mathlib
`PrimeSpectrum.instSpectralSpace` · `Mathlib.RingTheory.Spectrum.Prime.Topology`

Mathlib states the theorem as an instance of the class `SpectralSpace`, so each lemma about spectral spaces applies to `PrimeSpectrum R` without a proof. The class puts together the classes `T0Space`, `CompactSpace`, `QuasiSober`, `QuasiSeparatedSpace` and `PrespectralSpace`. The instance holds for commutative semirings.

<?decl PrimeSpectrum.instSpectralSpace?>
:::

*Proof.* There are five conditions to check.

1. The space is $T_0$ and compact. This is the theorem on closures and the theorem on compactness of Section 4.
2. The compact open sets form a basis. The sets $D(f)$ form a basis, by the theorem on basic open sets of Section 4, and each $D(f)$ is compact by the lemma.
3. The space is quasi-separated. Let $U$ and $U'$ be compact open sets. By the lemma, $U = \bigcup_{i \le n} D(f_i)$ and $U' = \bigcup_{j \le m} D(g_j)$. Since $D(f) \cap D(g) = D(fg)$, the intersection is $U \cap U' = \bigcup_{i, j} D(f_i g_j)$. This is a finite union of sets $D(h)$, so it is compact by the lemma.
4. Each irreducible closed set has a generic point. Let $Z$ be an irreducible closed set. By the proposition of Section 1 on `PrimeSpectrum.isIrreducible_iff_vanishingIdeal_isPrime`, the ideal $\mathfrak p = I(Z)$ is prime, so $\mathfrak p$ is a point of the spectrum. Its closure is $V(\mathfrak p) = V(I(Z))$. Since $Z$ is closed, this is $Z$.
5. The generic point is unique. If $\{\mathfrak p\}$ and $\{\mathfrak q\}$ have the same closure, then $V(\mathfrak p) = V(\mathfrak q)$. So $\mathfrak q \supseteq \mathfrak p$ and $\mathfrak p \supseteq \mathfrak q$, and $\mathfrak p = \mathfrak q$.

Steps 4 and 5 say that the space is sober. With steps 1 to 3, the space is spectral. $\square$

#### Irreducible components and minimal primes

**Theorem (Minimal primes and irreducible components).** The map $\mathfrak p \mapsto V(\mathfrak p)$ is a bijection from the set of minimal primes of $R$ to the set of irreducible components of $\operatorname{Spec} R$. It reverses the order: $\mathfrak p \subseteq \mathfrak q$ if and only if $V(\mathfrak q) \subseteq V(\mathfrak p)$.

::: mathlib
`minimalPrimes.equivIrreducibleComponents` · `Mathlib.RingTheory.Spectrum.Prime.Topology`

Mathlib gives an order isomorphism from `minimalPrimes R` to the order dual of the set `irreducibleComponents (PrimeSpectrum R)`. The minimal primes are a set of ideals, not of points of the spectrum. The form for the closed set $V(I)$ is `Ideal.minimalPrimes.equivIrreducibleComponents`.

<?decl minimalPrimes.equivIrreducibleComponents?>
:::

The proof has two steps. The first step identifies the irreducible components with the maximal irreducible closed sets. The second step uses the order reversing bijection between primes and irreducible closed sets.

**Lemma.** In each topological space, the irreducible components are the irreducible closed sets that are maximal among the irreducible closed sets.

*Proof.* The closure of an irreducible set is irreducible: if $\overline W \subseteq F \cup G$ with $F$ and $G$ closed, then $W \subseteq F \cup G$, so $W \subseteq F$ or $W \subseteq G$, and the same holds for $\overline W$. Let $W$ be an irreducible component. Then $W \subseteq \overline W$ with $\overline W$ irreducible, so $W = \overline W$ by maximality, and $W$ is closed. It is maximal among irreducible closed sets, because it is maximal among all irreducible sets. Conversely, let $Z$ be maximal among irreducible closed sets, and let $W \supseteq Z$ be irreducible. Then $\overline W$ is an irreducible closed set that contains $Z$, so $\overline W = Z$. So $W \subseteq Z$ and $W = Z$. $\square$

*Proof of the theorem.* By the theorem on closures of Section 4, $V(\mathfrak p)$ is the closure of the point $\mathfrak p$. It is irreducible, since it is the closure of an irreducible set. By the spectral theorem, each irreducible closed set $Z$ is $V(\mathfrak p)$ for exactly one prime $\mathfrak p$, namely $\mathfrak p = I(Z)$. So $\mathfrak p \mapsto V(\mathfrak p)$ is a bijection from the primes to the irreducible closed sets. It reverses the order: if $\mathfrak p \subseteq \mathfrak q$, each prime that contains $\mathfrak q$ contains $\mathfrak p$, so $V(\mathfrak q) \subseteq V(\mathfrak p)$. If $V(\mathfrak q) \subseteq V(\mathfrak p)$, then $\mathfrak q \in V(\mathfrak p)$, so $\mathfrak p \subseteq \mathfrak q$. An order reversing bijection sends the minimal elements to the maximal elements. So the minimal primes go to the maximal irreducible closed sets, which are the irreducible components by the lemma. $\square$

**Corollary.** Let $I$ be an ideal of $R$. The map $\mathfrak p \mapsto V(\mathfrak p)$ is an order reversing bijection from the minimal primes over $I$ to the irreducible components of $V(I)$. This is `Ideal.minimalPrimes.equivIrreducibleComponents`.

*Proof.* The primes of $R/I$ correspond to the primes of $R$ that contain $I$, and $\operatorname{Spec} R/I \to V(I)$ is a homeomorphism, by `Ideal.primeSpectrumQuotientOrderIsoZeroLocus` and `PrimeSpectrum.isClosedEmbedding_comap_of_surjective`. The minimal primes of $R/I$ correspond to the minimal primes over $I$. Apply the theorem to $R/I$. $\square$

A Noetherian ring has finitely many minimal primes, so its spectrum has finitely many irreducible components. This is the algebraic form of the fact that a Noetherian space is a finite union of irreducible closed sets.

#### Clopen sets and products

**Proposition.** The map $(a, b) \mapsto D(a)$ is a bijection from the pairs $(a, b)$ of elements of $R$ with $ab = 0$ and $a + b = 1$ to the clopen subsets of $\operatorname{Spec} R$. It preserves the order, for the order on pairs given by the first element. This is `PrimeSpectrum.mulZeroAddOneEquivClopens`.

*Proof.* Let $ab = 0$ and $a + b = 1$. Each prime contains $ab = 0$, so it contains $a$ or $b$. No prime contains both, since $a + b = 1$. So $D(a) = V(b)$ is open and closed. For the injectivity, note that $a = a(a + b) = a^2$. If $(a, b)$ and $(a', b')$ give the same set, then $ab'$ vanishes at each prime, so it is nilpotent. It is also idempotent, so $ab' = 0$, and $a = a(a' + b') = aa'$. In the same way $a' = a'a$, so $a = a'$, and $b = 1 - a = b'$. For the surjectivity, let $U$ be clopen. Write $U = V(I)$ and its complement as $V(J)$. Then $V(I + J) = \emptyset$, so $I + J = R$, and $V(IJ) = \operatorname{Spec} R$, so $IJ$ is in the nilradical. Write $1 = x + y$ with $x \in I$ and $y \in J$, and choose $n$ with $(xy)^n = 0$. The elements $x^n$ and $y^n$ are in no common prime, so $1 = c x^n + d y^n$ for some $c, d \in R$. Put $b = c x^n \in I$ and $a = d y^n \in J$. Then $a + b = 1$ and $ab = cd (xy)^n = 0$. Since $V(I) \subseteq V(b)$, $V(J) \subseteq V(a)$, and $V(a)$ and $V(b)$ are disjoint, $U = V(I) = V(b) = D(a)$. $\square$

In a ring, $b = 1 - a$ and $a$ is an idempotent, so the proposition is the correspondence of Section 1 between idempotents and clopen sets, `PrimeSpectrum.isIdempotentElemEquivClopens`. The form with pairs also holds in a semiring, where $1 - a$ does not exist.

**Proposition.** For rings $R$ and $S$, the map $\operatorname{Spec} R \sqcup \operatorname{Spec} S \to \operatorname{Spec}(R \times S)$ that sends $\mathfrak p$ to $\mathfrak p \times S$ and $\mathfrak q$ to $R \times \mathfrak q$ is a homeomorphism. This is `PrimeSpectrum.primeSpectrumProdHomeo`, which goes in the other direction.

*Proof.* Put $a = (1, 0)$ and $b = (0, 1)$. Then $ab = 0$ and $a + b = 1$, so $\operatorname{Spec}(R \times S)$ is the disjoint union of the clopen sets $V(b)$ and $V(a)$. The ideal generated by $b$ is $0 \times S$, with quotient $R$. So $V(b)$ is the image of the closed embedding $\operatorname{Spec} R \to \operatorname{Spec}(R \times S)$, whose points are the primes $\mathfrak p \times S$. In the same way, $V(a)$ is the image of $\operatorname{Spec} S$. A space that is the union of two disjoint clopen sets is their disjoint union as a topological space. $\square$

#### Local rings, discrete spectra and chains

**Proposition.** The space $\operatorname{Spec} R$ is discrete if and only if it is finite and each prime of $R$ is maximal, that is, $R$ has Krull dimension at most $0$. This is `PrimeSpectrum.discreteTopology_iff_finite_and_krullDimLE_zero`.

*Proof.* If the space is discrete, each point is closed, so each prime is maximal by the theorem on closed points of Section 4. The singletons form an open cover, and the space is compact, so it is finite. Conversely, if each prime is maximal, each point is closed. In a finite space, each subset is a finite union of points, so it is closed. So each subset is open, and the space is discrete. $\square$

**Proposition.** Let $R$ be a Noetherian ring, let $\mathfrak p_0 \subsetneq \mathfrak p_1 \subsetneq \dots \subsetneq \mathfrak p_n$ be a chain of primes, and let $x \in \mathfrak p_n$. There is a chain $\mathfrak p_0 = \mathfrak q_0 \subsetneq \mathfrak q_1 \subsetneq \dots \subsetneq \mathfrak q_n = \mathfrak p_n$ of the same length with $x \in \mathfrak q_1$. This is `PrimeSpectrum.exist_ltSeries_mem_one_of_mem_last`.

*Proof idea.* For $n \le 1$ there is nothing to prove. The case $n = 2$ is `PrimeSpectrum.exist_mem_one_of_mem_two`. If $x \in \mathfrak p_0$, take $\mathfrak q_1 = \mathfrak p_1$. Otherwise, pass to the local domain $(R/\mathfrak p_0)_{\mathfrak p_2}$ and take a minimal prime $\mathfrak q$ over the image of $x$. By Krull's principal ideal theorem (Chapter 7), $\mathfrak q$ has height $1$, so $\mathfrak p_0 \subsetneq \mathfrak q \subsetneq \mathfrak p_2$, since $\mathfrak p_2$ has height at least $2$ over $\mathfrak p_0$. For $n \ge 3$, apply the case $n = 2$ to $\mathfrak p_{n-2} \subsetneq \mathfrak p_{n-1} \subsetneq \mathfrak p_n$ to replace $\mathfrak p_{n-1}$ by a prime that contains $x$, and apply induction to the chain of length $n - 1$ that ends there. $\square$

The proposition says that a chain through $\mathfrak p_n$ can be bent so that $x$ enters the chain at the second step. It is a step in the study of the dimension of $R/(x)$ in Chapter 7.

### Examples

**Example (Two lines that cross).** Let $k$ be a field and $R = k[x, y]/(xy)$. The ideals $(x)$ and $(y)$ of $R$ are prime, since $R/(x) \cong k[y]$ and $R/(y) \cong k[x]$ are domains. Each prime of $R$ contains $xy = 0$, so it contains $x$ or $y$. So each prime contains $(x)$ or $(y)$, and these two are the minimal primes. By the theorem on minimal primes, $\operatorname{Spec} R$ has the two irreducible components $V(x) \cong \operatorname{Spec} k[y]$ and $V(y) \cong \operatorname{Spec} k[x]$. They meet at the point $(x, y)$.

**Example (The clopen sets of $\operatorname{Spec} \mathbb{Z}/12$).** The primes of $\mathbb{Z}/12$ are $(2)$ and $(3)$, and both are maximal. So the spectrum is finite and of dimension $0$, and it is discrete by the proposition on discrete spectra. Its four subsets are clopen, so $\mathbb{Z}/12$ has four idempotents. They are $0$, $1$, $4$ and $9$: $4^2 = 16 = 4$ and $9^2 = 81 = 9$ in $\mathbb{Z}/12$. The pair $(4, 9)$ has $4 \cdot 9 = 36 = 0$ and $4 + 9 = 13 = 1$. Since $4 \in (2)$ and $4 \notin (3)$, $D(4) = \{(3)\}$. This matches $\mathbb{Z}/12 \cong \mathbb{Z}/4 \times \mathbb{Z}/3$ and the proposition on products.

**Counterexample (Dimension zero is not enough).** Let $R = \prod_{n \in \mathbb{N}} \mathbb{F}_2$. Each element satisfies $f^2 = f$. For a prime $\mathfrak p$, the domain $R/\mathfrak p$ has only the idempotents $0$ and $1$, so $R/\mathfrak p = \mathbb{F}_2$ and $\mathfrak p$ is maximal. So $R$ has dimension $0$. The kernels of the projections $R \to \mathbb{F}_2$ are infinitely many distinct primes. The spectrum is compact and infinite, so it is not discrete: the open cover by singletons has no finite subcover. The finiteness condition of the proposition is needed.

**Example (The closed point of $\mathbb{Z}_{(p)}$).** The local ring $\mathbb{Z}_{(p)}$ has the two primes $(0)$ and $(p)$, as in Section 4. The closed point is $(p)$. The only open set that contains it is the whole space, and the closure of $(0)$ is the whole space, which contains the closed point.

### The library around it

The module `Mathlib.RingTheory.Spectrum.Prime.Topology` proves the results of this section.

- `PrimeSpectrum.isRadical_vanishingIdeal`: the vanishing ideal of each set of primes is radical.
- `PrimeSpectrum.zeroLocus_eq_iff`: two ideals have the same zero locus if and only if they have the same radical.
- `PrimeSpectrum.isClosed_iff_zeroLocus_radical_ideal`: the closed sets are the zero loci of radical ideals.
- `PrimeSpectrum.vanishingIdeal_anti_mono_iff`: for a closed set $t$, $s \subseteq t$ if and only if $I(t) \subseteq I(s)$.
- `Ideal.minimalPrimes.equivIrreducibleComponents`: the minimal primes over $I$ correspond to the irreducible components of $V(I)$.
- `IsLocalRing.closedPoint`: the maximal ideal of a local ring as a point of `PrimeSpectrum R`. It is the top element of the order.
- `PrimeSpectrum.discreteTopology_iff_finite_and_krullDimLE_zero`: the spectrum is discrete if and only if it is finite and `Ring.KrullDimLE 0 R` holds.
- `PrimeSpectrum.mulZeroAddOneEquivClopens`: the order isomorphism from the pairs $(a, b)$ with $ab = 0$ and $a + b = 1$ to the clopen sets.
- `PrimeSpectrum.primeSpectrumProdHomeo`: the homeomorphism from $\operatorname{Spec}(R \times S)$ to the disjoint union of the spectra.
- `PrimeSpectrum.exist_ltSeries_mem_one_of_mem_last` in `Mathlib.RingTheory.Spectrum.Prime.LTSeries`: a chain of primes in a Noetherian ring can be changed so that a given element of the last prime is in the second prime.

The sober part of the spectral theorem is the instance `PrimeSpectrum.quasiSober`.

### Exercises

1. (A) Find the minimal primes of $\mathbb{Z}/36$ and of $k[x, y]/(x^2 y)$, and the irreducible components of their spectra.
2. (A) Show that the spectrum of a local ring is connected.
3. (B) Show that $\operatorname{Spec} R$ is irreducible if and only if the nilradical of $R$ is prime.
4. (B) Let $R = k[x, y, z]/(xy, xz)$. Find the irreducible components of $\operatorname{Spec} R$ and the clopen sets.
5. (B) Show that each set $D(f)$, with the subspace topology, is a spectral space.
6. (B) Prove the case $n = 2$ of the proposition on chains for $R = k[x, y, z]$, the chain $0 \subsetneq (y) \subsetneq (x, y)$ and the element $x$, by an explicit prime $\mathfrak q$.

### Notes and history

The theorem of Hochster says that each spectral space is homeomorphic to the spectrum of a ring. It is the converse of the theorem of this section, and its proof is much harder. The dictionary between closed sets and radical ideals is the abstract form of the Nullstellensatz of Hilbert.

### Reference

<?reference?>
