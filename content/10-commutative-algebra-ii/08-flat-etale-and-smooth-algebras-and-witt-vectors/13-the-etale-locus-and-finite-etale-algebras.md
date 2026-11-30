---
title: The étale locus, standard étale algebras and finite étale algebras
kind: theory
modules:
  - Mathlib.RingTheory.Etale.StandardEtale
  - Mathlib.RingTheory.Etale.Locus
  - Mathlib.RingTheory.Etale.Kaehler
  - Mathlib.RingTheory.Etale.Descent
  - Mathlib.RingTheory.Etale.QuasiFinite
  - Mathlib.RingTheory.Etale.Finite
explains:
  E2: [Algebra.IsStandardEtale, StandardEtalePair.equivPolynomialQuotient, StandardEtalePair.equivMvPolynomialQuotient, StandardEtalePair.equivAwayAdjoinRoot, StandardEtalePair.equivAwayQuotient, Algebra.etaleLocus, Algebra.basicOpen_subset_etaleLocus_iff, Algebra.etaleLocus_eq_univ_iff, Algebra.tensorH1CotangentOfIsLocalization, Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat, Algebra.exists_etale_isIdempotentElem_forall_liesOver_eq, CommAlgCat.FiniteEtale, CommAlgCat.FiniteEtale.fiber]
  E1: auto
lower:
  Algebra.IsStandardEtale: "the class form of StandardEtalePair: it says that an isomorphism to the ring of a standard étale pair exists, and the main results are stated for the pair"
  StandardEtalePair.equivPolynomialQuotient: "the API of the definition StandardEtalePair: the ring of the pair written as a quotient of a polynomial ring over a polynomial ring"
  StandardEtalePair.equivMvPolynomialQuotient: "the API of the definition StandardEtalePair: the form of StandardEtalePair.equivPolynomialQuotient with two variables of one polynomial ring"
  StandardEtalePair.equivAwayAdjoinRoot: "the API of the definition StandardEtalePair: the ring of the pair as a localization of R[X]/(f)"
  StandardEtalePair.equivAwayQuotient: "the API of the definition StandardEtalePair: the ring of the pair as a quotient of the localization R[X]_g"
  Algebra.etaleLocus: "the étale analogue of Algebra.smoothLocus, equal to the intersection of the unramified and the smooth locus by Algebra.etaleLocus_eq_unramifiedLocus_inter_smoothLocus"
  Algebra.basicOpen_subset_etaleLocus_iff: "the API of the definition Algebra.etaleLocus: it tests the locus on a basic open set"
  Algebra.etaleLocus_eq_univ_iff: "the case f = 1 of Algebra.basicOpen_subset_etaleLocus_iff"
  Algebra.tensorH1CotangentOfIsLocalization: "a technical step for Algebra.basicOpen_subset_etaleLocus_iff: the first homology of the cotangent complex commutes with localization"
  Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat: "the smooth half of Algebra.Etale.of_etale_tensorProduct_of_faithfullyFlat"
  Algebra.exists_etale_isIdempotentElem_forall_liesOver_eq: "a technical step toward the local structure of quasi-finite algebras, from Algebra.ZariskisMainProperty.of_finiteType"
  CommAlgCat.FiniteEtale: "the category in which CommAlgCat.FiniteEtale.equivOfIsSepClosed is stated"
  CommAlgCat.FiniteEtale.fiber: "the fiber functor of the Galois theory of finite étale algebras, whose main property is CommAlgCat.FiniteEtale.equivOfIsSepClosed"
families: []
requires: [V10.C02, V11]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The étale locus, standard étale algebras and finite étale algebras

### Overview

Section 2 of this chapter defines an étale algebra by the infinitesimal lifting property, and Section 5 describes the library that comes after this definition. This section gives the statements and the proofs of the supporting results of Section 5. They fall into four groups.

The first group is about the local model of an étale algebra. A standard étale pair $(f, g)$ gives the ring $(R[X]/(f))_g$, and the library writes this ring in four ways. Each form is useful for a different task: the quotient form for maps out of the ring, the form with two variables for presentations, and the two forms with a localization for the theory of localizations.

The second group is about the étale locus: the set of primes of $A$ at which $A$ is étale over $R$. The results say how to test the locus on a basic open set $D(f)$, and that the locus is all of $\operatorname{Spec} A$ exactly when $A$ is formally étale. The proof needs one fact on the cotangent complex: its first homology commutes with localization.

The third group is about descent. Smoothness of $S$ over $R$ can be checked after a faithfully flat base change $R \to T$. With the same result for unramified algebras, this gives the descent of étaleness of Section 5.

The fourth group is about finite étale algebras. They form a category, and a field $\Omega$ over $R$ gives a functor from this category to finite sets. Over a separably closed field this functor is an equivalence, by Section 5. The section ends with a lemma on quasi-finite algebras: after an étale base change, the part of the fiber near a quasi-finite point splits off as a finite algebra.

### Definitions

Let $R$ be a commutative ring. Recall from Section 5 that a standard étale pair is a pair $(f, g)$ of polynomials in $R[X]$ with $f$ monic, such that $f' p_1 + f p_2 = g^n$ for some $p_1, p_2 \in R[X]$ and some $n$. Its ring is $R[X][Y]/(f, Yg - 1)$.

**Definition (Standard étale algebra).** An $R$-algebra $S$ is *standard étale* if there is a standard étale pair $(f, g)$ and an isomorphism of $R$-algebras from $S$ to the ring of the pair.

The class gives a name to the local model of an étale algebra. By the local structure theorem of Section 9, each étale algebra is standard étale near each prime. In Mathlib the data of the isomorphism is a `StandardEtalePresentation R S`, and the class `Algebra.IsStandardEtale R S` says that such a presentation exists. The instance `Algebra.instEtaleOfIsStandardEtale` says that a standard étale algebra is étale.

::: mathlib
`Algebra.IsStandardEtale` · `Mathlib.RingTheory.Etale.StandardEtale`

`Algebra.IsStandardEtale R S` is a class with one field, `Algebra.IsStandardEtale.nonempty_standardEtalePresentation`. A presentation stores a `StandardEtalePair R`, an element $x \in S$ with `StandardEtalePair.HasMap`, and a proof that the map `StandardEtalePair.lift` from the ring of the pair to $S$ is bijective.

<?decl Algebra.IsStandardEtale?>
:::

Let $A$ be an $R$-algebra. For a prime $\mathfrak q$ of $A$, say that $A$ is *étale at* $\mathfrak q$ if the localization $A_{\mathfrak q}$ is formally étale over $R$.

**Definition (Étale locus).** The *étale locus* of $A$ over $R$ is the set of primes $\mathfrak q \in \operatorname{Spec} A$ at which $A$ is étale over $R$.

The étale locus is the place where the map $\operatorname{Spec} A \to \operatorname{Spec} R$ looks like a local isomorphism. Section 5 shows that it is open for $A$ of finite presentation, and that it is the intersection of the unramified locus and the smooth locus. In Mathlib it is `Algebra.etaleLocus R A`, a set of `PrimeSpectrum A`, and the predicate at one prime is `Algebra.IsEtaleAt R q`.

Let $R$ be a commutative ring.

**Definition (Category of finite étale algebras).** The category of finite étale $R$-algebras has as objects the $R$-algebras $S$ that are finite as $R$-modules and étale over $R$. Its morphisms are the $R$-algebra maps.

This is the category of the Galois theory of rings. Over a field $k$, its objects are the finite products of finite separable field extensions of $k$, by Section 2.

**Definition (Fiber functor).** Let $\Omega$ be a field with an $R$-algebra structure. The *fiber functor* at $\Omega$ sends a finite étale $R$-algebra $S$ to the set $\operatorname{Hom}_R(S, \Omega)$ of $R$-algebra maps, and a map $S \to S'$ to the composition map $\operatorname{Hom}_R(S', \Omega) \to \operatorname{Hom}_R(S, \Omega)$.

The set $\operatorname{Hom}_R(S, \Omega)$ is finite. It is equal to $\operatorname{Hom}_\Omega(\Omega \otimes_R S, \Omega)$, and $\Omega \otimes_R S$ is a finite dimensional $\Omega$-algebra. Distinct algebra maps into a field are linearly independent, so there are at most $\dim_\Omega (\Omega \otimes_R S)$ of them. The functor is contravariant. In Mathlib it is `CommAlgCat.FiniteEtale.fiber R Ω`, a functor from the opposite category of `CommAlgCat.FiniteEtale R` to `FintypeCat`.

::: mathlib
`CommAlgCat.FiniteEtale` · `Mathlib.RingTheory.Etale.Finite`

`CommAlgCat.FiniteEtale R` is the full subcategory of `CommAlgCat R` on the property `CommAlgCat.finiteEtale R`, which asks for `Module.Finite R S` and `Algebra.Etale R S`. An object is built from a type with `CommAlgCat.FiniteEtale.of`. The category lives in a fixed universe of the algebras.

<?decl CommAlgCat.FiniteEtale?>
:::

### Theorems and proofs

#### Four forms of a standard étale ring

Let $(f, g)$ be a standard étale pair over $R$, and let $B$ be its ring.

**Proposition.** There is an isomorphism of $R$-algebras $B \cong R[X][Y]/(f, Yg - 1)$, where $R[X][Y]$ is the polynomial ring in $Y$ over $R[X]$.

*Proof.* The ring of the pair is defined as this quotient. The isomorphism is the identity map. $\square$

**Proposition.** There is an isomorphism of $R$-algebras $B \cong R[X_1, X_2]/(f(X_1), X_2\,g(X_1) - 1)$.

*Proof.* The ring $R[X][Y]$ is isomorphic to the polynomial ring $R[X_1, X_2]$ by $X \mapsto X_1$ and $Y \mapsto X_2$. This isomorphism sends $f$ to $f(X_1)$ and $Yg - 1$ to $X_2 g(X_1) - 1$. So it induces an isomorphism of the quotients. $\square$

**Proposition.** Let $\bar g$ be the class of $g$ in $R[X]/(f)$. There is an isomorphism of $R$-algebras $B \cong (R[X]/(f))_{\bar g}$.

*Proof.* First divide by $f$: $R[X][Y]/(f) \cong (R[X]/(f))[Y]$. In this ring the class of $Yg - 1$ is $Y\bar g - 1$. For each ring $C$ and each $c \in C$, the map $C[Y]/(Yc - 1) \to C_c$, $Y \mapsto 1/c$, is an isomorphism: both rings have the universal property of the ring in which $c$ becomes a unit. Apply this with $C = R[X]/(f)$ and $c = \bar g$. $\square$

**Proposition.** There is an isomorphism of $R$-algebras $B \cong R[X]_g/(f)$.

*Proof.* By the last proof with $C = R[X]$ and $c = g$, the ring $R[X][Y]/(Yg - 1)$ is $R[X]_g$. Dividing a quotient by a second element is the same as dividing by both elements at once. So $B = R[X][Y]/(Yg - 1, f) \cong R[X]_g/(f)$. $\square$

The four forms have different uses. The first gives maps out of $B$: an $R$-algebra map $B \to S$ is a pair of elements $x, y \in S$ with $f(x) = 0$ and $y g(x) = 1$. The second is a presentation with finitely many variables and relations, as in Section 7. The third and the fourth let a proof use the theory of localizations, for example to see that $B$ is flat over $R[X]/(f)$.

#### The cotangent complex and localization

The test of the étale locus on a basic open set needs one fact: the first homology $H_1(L_{S/R})$ of Section 6 commutes with localization. The proof uses the independence of $H_1$ from the choice of a formally smooth extension, which Section 6 proves.

**Lemma.** Let $S$ be an $R$-algebra, $M \subseteq S$ a multiplicative set and $T = M^{-1}S$. Then there is an isomorphism of $T$-modules $T \otimes_S H_1(L_{S/R}) \cong H_1(L_{T/R})$.

*Proof.* Choose a polynomial ring $P$ over $R$ with a surjection $P \to S$, and let $I$ be its kernel. Let $N$ be the preimage of $M$ in $P$ and $P' = N^{-1}P$. The map $P' \to T$ is surjective, with kernel $I' = N^{-1}I$. The ring $P'$ is formally smooth over $R$: it is a localization of a polynomial ring, a localization is formally étale by Section 2, and a composite of formally smooth maps is formally smooth. So, by Section 6, $H_1(L_{T/R})$ is the kernel of the map $d' : I'/I'^2 \to T \otimes_{P'} \Omega_{P'/R}$. Now $I'/I'^2 = M^{-1}(I/I^2)$. The differentials of a localization are the localization of the differentials, so $T \otimes_{P'} \Omega_{P'/R} = M^{-1}(S \otimes_P \Omega_{P/R})$. Under these identifications $d'$ is the localization of the map $d$ of $P \to S$. Localization is exact, so the kernel of $d'$ is $M^{-1}\ker d = T \otimes_S H_1(L_{S/R})$. $\square$

::: mathlib
`Algebra.tensorH1CotangentOfIsLocalization` · `Mathlib.RingTheory.Etale.Kaehler`

`Algebra.tensorH1CotangentOfIsLocalization R T M` is a $T$-linear equivalence `T ⊗[S] Algebra.H1Cotangent R S ≃ₗ[T] Algebra.H1Cotangent R T`, for any `T` with `[IsLocalization M T]` and a scalar tower $R \to S \to T$. The form for the differentials is the instance `KaehlerDifferential.isLocalizedModule_map`.

<?decl Algebra.tensorH1CotangentOfIsLocalization?>
:::

#### The étale locus on a basic open set

**Proposition.** Let $A$ be an $R$-algebra and $f \in A$. Then the basic open set $D(f)$ lies in the étale locus of $A$ if and only if $A_f$ is formally étale over $R$.

*Proof.* By Section 2, an $R$-algebra $B$ is formally étale if and only if $\Omega_{B/R} = 0$ and $H_1(L_{B/R}) = 0$. Apply this to $B = A_{\mathfrak q}$ for a prime $\mathfrak q$. The differentials of $A_{\mathfrak q}$ are $(\Omega_{A/R})_{\mathfrak q}$, and by the lemma its first homology is $H_1(L_{A/R})_{\mathfrak q}$. So $\mathfrak q$ is in the étale locus if and only if $\mathfrak q$ is outside the supports of $\Omega_{A/R}$ and $H_1(L_{A/R})$. In the same way, $A_f$ is formally étale if and only if $(\Omega_{A/R})_f = 0$ and $H_1(L_{A/R})_f = 0$. For an $A$-module $N$, the module $N_f$ is zero if and only if $N_{\mathfrak q} = 0$ for each prime $\mathfrak q$ with $f \notin \mathfrak q$, since these primes are the primes of $A_f$ and a module is zero when all its localizations at primes are zero. Apply this to the two modules. $\square$

**Corollary.** The étale locus of $A$ is all of $\operatorname{Spec} A$ if and only if $A$ is formally étale over $R$.

*Proof.* Take $f = 1$ in the proposition. Then $D(1) = \operatorname{Spec} A$ and $A_1 = A$. $\square$

In Mathlib the proposition is `Algebra.basicOpen_subset_etaleLocus_iff` and the corollary is `Algebra.etaleLocus_eq_univ_iff`. With finite presentation, `Algebra.etaleLocus_eq_univ_iff_etale` replaces formally étale by étale.

#### Descent of smoothness

**Theorem.** Let $T$ be a faithfully flat $R$-algebra and $S$ an $R$-algebra. If $T \otimes_R S$ is smooth over $T$, then $S$ is smooth over $R$.

*Proof.* Smooth means formally smooth and of finite presentation. Finite presentation descends along a faithfully flat map, by Chapter 9, Section 1. By Section 6, $S$ is formally smooth if and only if $H_1(L_{S/R}) = 0$ and $\Omega_{S/R}$ is a projective $S$-module.

For $H_1$: $T$ is flat over $R$, so $T \otimes_R H_1(L_{S/R}) \cong H_1(L_{(T \otimes_R S)/T})$ by the base change result of Section 6. The right side is $0$, because $T \otimes_R S$ is formally smooth over $T$. A faithfully flat module detects zero modules, by Section 11, so $H_1(L_{S/R}) = 0$.

For $\Omega$: put $S' = T \otimes_R S$. The differentials commute with base change, so $\Omega_{S'/T} \cong S' \otimes_S \Omega_{S/R}$. The left side is projective, so it is flat over $S'$. The ring $S'$ is faithfully flat over $S$, as a base change of $T$. Flatness descends along a faithfully flat map, so $\Omega_{S/R}$ is flat over $S$. It is also finitely presented, since $S$ is finitely presented over $R$. A flat module of finite presentation is projective, by Section 3. $\square$

The theorem is `Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat`. Together with the same result for unramified algebras, `Algebra.Unramified.of_unramified_tensorProduct_of_faithfullyFlat`, it gives `Algebra.Etale.of_etale_tensorProduct_of_faithfullyFlat` of Section 5, since étale means smooth and unramified.

#### Quasi-finite points become finite after an étale base change

Let $S$ be an $R$-algebra of finite type, $\mathfrak q$ a prime of $S$ and $\mathfrak p$ its contraction to $R$. Suppose that $S$ is quasi-finite at $\mathfrak q$, as in Section 9.

**Proposition.** There is an étale $R$-algebra $R'$, a prime $\mathfrak P$ of $R'$ over $\mathfrak p$ with $\kappa(\mathfrak p) \to \kappa(\mathfrak P)$ bijective, an idempotent $e$ of $R' \otimes_R S$ and a prime $\mathfrak P'$ of $R' \otimes_R S$ over $\mathfrak P$ and over $\mathfrak q$, with these properties: $e \notin \mathfrak P'$, the ring $(R' \otimes_R S)_e$ is finite over $R'$, and $\mathfrak P'$ is the only prime of $R' \otimes_R S$ over $\mathfrak P$ that does not contain $e$.

*Proof idea.* By Zariski's main theorem of Section 9, there is $r \notin \mathfrak q$ and a subalgebra $S_0 \subseteq S$, finite over $R$, with $(S_0)_r \cong S_r$. For the finite algebra $S_0$, the fiber over $\mathfrak p$ is a finite set. After an étale base change $R \to R'$ that keeps the residue field at $\mathfrak p$, the finite algebra $R' \otimes_R S_0$ splits as a product near $\mathfrak P$, one factor for each prime over $\mathfrak P$. This is the step that uses the theory of henselian rings of Chapter 6: the henselization of $R_{\mathfrak p}$ is a limit of such étale algebras, and over a henselian local ring a finite algebra is a product of local rings. The idempotent $e$ cuts out the factor at the prime over $\mathfrak q$. $\square$

The proposition is `Algebra.exists_etale_isIdempotentElem_forall_liesOver_eq`. In the language of schemes it says that a quasi-finite morphism is finite near a point after an étale base change. The form that separates all the primes over $\mathfrak p$ at once is `Algebra.exists_etale_completeOrthogonalIdempotents_forall_liesOver_eq`.

### Examples

**Example.** Let $R$ be a ring in which $2$ is a unit, and let $a \in R$ be a unit. Take $f = X^2 - a$ and $g = X$. Then $f' = 2X$, and in $R[X]/(f)$ the element $X$ is a unit, because $X \cdot X = a$. So $(f, g)$ is a standard étale pair, and $R[X]/(X^2 - a)$ is a standard étale $R$-algebra. By the fourth form, an $R$-algebra map from it to $B$ is the same as an element $b \in B$ with $b^2 = a$. For $R = \mathbb{Q}$ and $a = 2$, this is the field $\mathbb{Q}(\sqrt 2)$, and the fiber functor at $\Omega = \mathbb{C}$ sends it to a set with two points, the two square roots of $2$.

**Example.** Let $R$ be a field $k$ of characteristic $p > 0$ and $A = k[X]/(X^p)$. Then $\Omega_{A/k}$ is free of rank one on $dX$, since $d(X^p) = pX^{p-1}dX = 0$. The ring $A$ is local, so its only prime is $(X)$, and $\Omega_{A/k}$ is not zero at this prime. So the étale locus of $A$ is empty. Compare with $A = k[X]/(X^2 - X)$, which is $k \times k$: here $f' = 2X - 1$ is a unit, because $(2X - 1)^2 = 1$ in $A$, so the étale locus is all of $\operatorname{Spec} A$.

**Example.** Let $R = \mathbb{Z}$ and $A = \mathbb{Z}[X]/(X^2 + 1)$. The derivative $2X$ is not a unit in $A$, but $X$ is a unit, so $2$ is a unit in $A_2$. Thus $A_2$ is standard étale over $\mathbb{Z}$ and the basic open set $D(2)$ lies in the étale locus. The only prime of $A$ that contains $2$ is $(2, X + 1)$, and at this prime $\Omega_{A/\mathbb{Z}} = A/(2X)$ does not vanish. So the étale locus is exactly $D(2)$.

### The library around it

- `Algebra.IsStandardEtale`: the class of $R$-algebras that are isomorphic to the ring of some standard étale pair.
- `StandardEtalePair.equivAwayAdjoinRoot`: the ring of a standard étale pair is $R[X]/(f)$ with $g$ inverted.
- `StandardEtalePair.equivAwayQuotient`: the ring of a standard étale pair is a quotient of $R[X]_g$ by $f$.
- `StandardEtalePair.equivMvPolynomialQuotient`: the ring of a standard étale pair is $R[X, Y]/(f, Yg - 1)$.
- `StandardEtalePair.equivPolynomialQuotient`: the ring of a standard étale pair is $R[X][Y]/(f, Yg - 1)$, as an iterated polynomial ring.
- `Algebra.etaleLocus`: the set of primes $\mathfrak q$ of $A$ with $A_{\mathfrak q}$ formally étale over $R$.
- `Algebra.basicOpen_subset_etaleLocus_iff`: $D(f)$ lies in the étale locus if and only if $A_f$ is formally étale.
- `Algebra.etaleLocus_eq_univ_iff`: the étale locus is the whole spectrum if and only if $A$ is formally étale.
- `Algebra.tensorH1CotangentOfIsLocalization`: the first homology of the cotangent complex commutes with localization.
- `Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat`: smoothness descends along a faithfully flat base change.
- `Algebra.exists_etale_isIdempotentElem_forall_liesOver_eq`: a quasi-finite point becomes finite after an étale base change, in an idempotent factor.
- `CommAlgCat.FiniteEtale`: the category of finite étale $R$-algebras, a full subcategory of `CommAlgCat R`.
- `CommAlgCat.FiniteEtale.fiber`: the functor that sends a finite étale $R$-algebra $A$ to the finite set of $R$-algebra maps $A \to \Omega$.

### Exercises

1. (A) Show that $(X^3 - 2, X)$ is a standard étale pair over $\mathbb{Z}[\frac{1}{6}]$. Give the ring in each of the four forms.
2. (A) Let $A = R[X]_g/(f)$ be standard étale. Show that $\Omega_{A/R} = 0$ directly from the relation $f'(X)\,dX = 0$.
3. (B) Let $k$ be a field and $A = k[X, Y]/(XY)$. Find the étale locus of $A$ over $k$. Find the smooth locus too.
4. (B) Use the proposition on basic open sets to show that the étale locus of a finitely presented $R$-algebra is open. Compare with `Algebra.isOpen_etaleLocus` of Section 5.
5. (B) Let $T$ be faithfully flat over $R$. Show that $S$ is unramified over $R$ if $T \otimes_R S$ is unramified over $T$, given that finite type descends.
6. (B) Let $k$ be a field and $\Omega$ a separably closed field that contains $k$. Show that the fiber functor sends $k \times k$ to a set with two points, and sends a finite separable field extension $L$ of $k$ to a set with $[L : k]$ points.
7. (C) Show by an example that the lemma on localization of $H_1$ is false for a quotient instead of a localization. Hint: take $S = k[X]$ and $T = k[X]/(X^2)$.
8. (C) Let $R$ be a henselian local ring and $S$ a finite $R$-algebra. Show that $S$ is a product of local rings, and relate this to the proposition on quasi-finite points.

### Notes and history

Standard étale algebras give the local form of étale maps: each étale algebra is, near each prime, a standard étale algebra. In Mathlib this local structure theorem is in `Mathlib.RingTheory.Etale.StandardEtale`, which also gives the universal property used in the fourth form. The étale locus is the algebraic form of the open set of a scheme where a morphism is étale. The descent of smoothness along faithfully flat maps is the base for the fpqc local nature of smooth morphisms. The result on quasi-finite points is the algebraic core of the local structure of quasi-finite morphisms, which leads to the theory of étale neighbourhoods. The category of finite étale algebras with its fiber functor is the start of the Galois theory of rings: over a connected base, the fiber functor makes this category equivalent to the finite sets with an action of the étale fundamental group.

### Reference

<?reference?>
