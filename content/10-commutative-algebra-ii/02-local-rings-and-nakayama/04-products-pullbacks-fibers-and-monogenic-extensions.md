---
title: Products, pullbacks, fibers and monogenic extensions of local rings
kind: theory
modules:
  - Mathlib.RingTheory.LocalRing.NonLocalRing
  - Mathlib.RingTheory.LocalRing.Pullback
  - Mathlib.RingTheory.LocalRing.LocalSubring
  - Mathlib.RingTheory.LocalRing.ResidueField.Polynomial
  - Mathlib.RingTheory.LocalRing.Etale
explains:
  E2: [RingHom.pullback, RingHom.pullbackFst, RingHom.pullbackSnd, LocalSubring.ofPrime, IsLocalRing.not_isLocalRing_of_prod_of_nontrivial, IsLocalRing.not_isLocalRing_of_nontrivial_pi, IsLocalRing.exists_surjective_of_not_isLocalRing, RingHom.isLocalRing_eqLocus, Polynomial.fiberEquivQuotient, Polynomial.residueFieldMapCAlgEquiv, IsLocalRing.exists_adjoin_eq_top, IsLocalRing.isUnit_aeval_derivative_minpoly_of_adjoin_eq_top]
  E1: auto
lower:
  RingHom.pullback: "a construction of rings, the subring of a product cut out by an equation; its main property is RingHom.isLocalRing_pullback"
  RingHom.pullbackFst: "the first projection of the construction RingHom.pullback"
  RingHom.pullbackSnd: "the second projection of the construction RingHom.pullback"
  LocalSubring.ofPrime: "the localization of a subring at a prime as an element of LocalSubring, a tool for the order of domination of Chapter 3"
  IsLocalRing.not_isLocalRing_of_prod_of_nontrivial: "a direct consequence of the criterion IsLocalRing.not_isLocalRing_def for a product of two rings"
  IsLocalRing.not_isLocalRing_of_nontrivial_pi: "the form of IsLocalRing.not_isLocalRing_of_prod_of_nontrivial for a product of a family of rings"
  IsLocalRing.exists_surjective_of_not_isLocalRing: "a consequence of IsLocalRing.not_isLocalRing_tfae and the Chinese remainder theorem"
  RingHom.isLocalRing_eqLocus: "a variant of RingHom.isLocalRing_pullback for the equalizer of two maps"
  Polynomial.fiberEquivQuotient: "a computation of the fiber Ideal.Fiber for a quotient of a polynomial ring, by right exactness of the tensor product"
  Polynomial.residueFieldMapCAlgEquiv: "a computation of the residue field Ideal.ResidueField of an extended prime of a polynomial ring"
  IsLocalRing.exists_adjoin_eq_top: "a technical lemma on finite unramified extensions of local rings, from the primitive element theorem and Nakayama's lemma"
  IsLocalRing.isUnit_aeval_derivative_minpoly_of_adjoin_eq_top: "a technical lemma on finite étale extensions of local rings, a companion of IsLocalRing.exists_adjoin_eq_top"
families: []
requires: [V06, V09, V10.C01]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Products, pullbacks, fibers and monogenic extensions of local rings

### Overview

Section 1 gives the criteria for a ring to be local, and Section 3 lists the library on residue fields and fibers. This section proves the supporting results of that library. They answer three questions that come up in practice.

The first question is when a constructed ring is local. A product of two nonzero rings is never local, because the idempotents $(1, 0)$ and $(0, 1)$ are non-units with sum $1$. A non-local ring always maps onto a product of two fields. In the other direction, a pullback of rings is local when one factor is local and the other map is local, and an equalizer of two maps out of a local ring is local. Pullbacks give many local rings that are not domains, such as the ring $k[[X, Y]]/(XY)$ of two formal lines that cross at a point.

The second question is how to compute a fiber. For a quotient $S = R[X]/I$ of a polynomial ring, the fiber over a prime $\mathfrak p$ is $\kappa(\mathfrak p)[X]/I\kappa(\mathfrak p)[X]$. This turns the primes of $S$ over $\mathfrak p$ into the primes of a quotient of a polynomial ring over a field, which are known. The residue field of the extended prime $\mathfrak p R[X]$ is the field of rational functions $\kappa(\mathfrak p)(X)$.

The third question is the structure of a finite étale extension $R \to S$ of local rings. Such an extension is monogenic, $S = R[\beta]$, and the derivative of the minimal polynomial of $\beta$ is a unit at $\beta$. This is the local form of the statement that an étale algebra looks like $R[X]/(f)$ with $f'$ invertible. Chapter 8 treats étale algebras in general.

### Definitions

**Definition (Pullback of rings).** Let $f : R \to T$ and $g : S \to T$ be ring maps. The pullback of $f$ and $g$ is the subring
$$R \times_T S = \{(r, s) \in R \times S \mid f(r) = g(s)\}$$
of $R \times S$, with the two projections $p_1 : R \times_T S \to R$ and $p_2 : R \times_T S \to S$.

The square $f \circ p_1 = g \circ p_2$ commutes, and the pullback is universal for this property: a pair of maps $u : C \to R$ and $v : C \to S$ with $f \circ u = g \circ v$ factors through $R \times_T S$ by $c \mapsto (u(c), v(c))$. In geometry the pullback glues two spaces along a common closed part. For $R = k[X]$, $S = k[Y]$ and the maps to $T = k$ that send the variable to $0$, the pullback is the ring of the two coordinate axes in the plane, glued at the origin.

::: mathlib
`RingHom.pullback` · `Mathlib.RingTheory.LocalRing.Pullback`

`f.pullback g : Subring (R × S)` for `f : R →+* T` and `g : S →+* T`, with `R` and `S` rings and `T` a semiring. The projections are `RingHom.pullbackFst` and `RingHom.pullbackSnd`, and the commuting square is `RingHom.pullback_comm_sq`. The version for algebra maps is `AlgHom.pullback`.

<?decl RingHom.pullback?>
:::

**Definition (Localization of a subring of a field).** Let $K$ be a field, $A \subseteq K$ a subring and $\mathfrak p$ a prime of $A$. The ring
$$A_{\mathfrak p} = \{a/s \mid a \in A,\ s \in A \setminus \mathfrak p\} \subseteq K$$
is a local subring of $K$ that contains $A$.

It is the image of the abstract localization of $A$ at $\mathfrak p$ in $K$, and the map from the abstract localization is injective, since $A$ is a domain. Its maximal ideal is $\mathfrak p A_{\mathfrak p}$, and it dominates $A$ at $\mathfrak p$: the contraction of this maximal ideal to $A$ is $\mathfrak p$. Chapter 3 uses these subrings as the starting points of chains of local subrings that end in valuation rings.

::: mathlib
`LocalSubring.ofPrime` · `Mathlib.RingTheory.LocalRing.LocalSubring`

`LocalSubring.ofPrime A P : LocalSubring K` for `A : Subring K` and a prime `P : Ideal A`. The lemma `LocalSubring.le_ofPrime` says that it contains $A$, and `LocalSubring.ofPrimeEquiv` is the isomorphism with `Localization.AtPrime P`.

<?decl LocalSubring.ofPrime?>
:::

### Theorems and proofs

#### Rings that are not local

**Proposition (Products).** Let $R_1$ and $R_2$ be nonzero rings. Then $R_1 \times R_2$ is not local. More generally, let $(R_i)_{i \in I}$ be a family of nonzero rings with at least two indices. Then $\prod_i R_i$ is not local.

*Proof.* In a local ring the non-units form an ideal, so a sum of two non-units is a non-unit. In $R_1 \times R_2$ the element $(1, 0)$ is not a unit, since its second coordinate $0$ is not a unit of the nonzero ring $R_2$. In the same way $(0, 1)$ is not a unit, and $(1, 0) + (0, 1) = 1$. For a family, fix two indices $i \ne j$, let $e$ be the element with coordinate $1$ at $i$ and $0$ elsewhere, and let $e'$ be the element with coordinate $0$ at $i$ and $1$ elsewhere. Then $e$ has the coordinate $0$ at $j$, and $e'$ has the coordinate $0$ at $i$, so both are non-units, and $e + e' = 1$. $\square$

::: mathlib
`IsLocalRing.not_isLocalRing_of_prod_of_nontrivial` · `Mathlib.RingTheory.LocalRing.NonLocalRing`

Stated for semirings `R₁` and `R₂` with `[Nontrivial R₁] [Nontrivial R₂]`. The form for a family is `IsLocalRing.not_isLocalRing_of_nontrivial_pi`, with `[Nontrivial ι]` for at least two indices. Both proofs apply `IsLocalRing.not_isLocalRing_def`: two non-units with sum $1$ show that a ring is not local.

<?decl IsLocalRing.not_isLocalRing_of_prod_of_nontrivial?>
:::

**Proposition (A non-local ring maps onto two fields).** Let $R$ be a nonzero ring that is not local. Then there are fields $K_1, K_2$ and a surjective ring map $R \to K_1 \times K_2$.

*Proof.* A nonzero ring that is not local has two different maximal ideals $\mathfrak m_1 \ne \mathfrak m_2$, by the equivalence `IsLocalRing.not_isLocalRing_tfae` of Section 3. Two different maximal ideals are comaximal: $\mathfrak m_1 + \mathfrak m_2$ is strictly larger than $\mathfrak m_1$, so it is $R$. By the Chinese remainder theorem the map $R \to R/\mathfrak m_1 \times R/\mathfrak m_2$ is surjective, and both factors are fields. $\square$

So a ring is local if and only if it has no surjection onto a product of two fields. The proposition reduces many statements about non-local rings to the simplest non-local ring $K_1 \times K_2$.

::: mathlib
`IsLocalRing.exists_surjective_of_not_isLocalRing` · `Mathlib.RingTheory.LocalRing.NonLocalRing`

The conclusion is `∃ (K₁ K₂ : Type u) (_ : Field K₁) (_ : Field K₂) (f : R →+* K₁ × K₂), Function.Surjective f`, with the fields in the same universe as `R`. The proof uses `Ideal.quotientInfEquivQuotientProd` for the Chinese remainder theorem.

<?decl IsLocalRing.exists_surjective_of_not_isLocalRing?>
:::

#### Rings that are local

**Proposition (Equalizers).** Let $R$ be a local ring and $f, g : R \to T$ two ring maps. Then the equalizer $E = \{r \in R \mid f(r) = g(r)\}$ is a local ring.

*Proof.* Let $r \in E$ be a unit of $R$. Then $f(r^{-1}) = f(r)^{-1} = g(r)^{-1} = g(r^{-1})$, so $r^{-1} \in E$. So the units of $E$ are the elements of $E$ that are units of $R$, and the non-units of $E$ form the set $E \cap \mathfrak m_R$. This set is an ideal of $E$, since $\mathfrak m_R$ is an ideal of $R$. A ring whose non-units form an ideal is local (Section 1). $\square$

The pullback of the definition is local when $R$ is local and $g$ is a local homomorphism, by the same argument: Section 3 gives the proof, as `RingHom.isLocalRing_pullback`. The hypothesis on $g$ is needed. For the inclusion $g : \mathbb{Z} \to \mathbb{Q}$, which is not local, and the identity $f$ of the local ring $\mathbb{Q}$, the pullback is isomorphic to $\mathbb{Z}$, which is not local.

::: mathlib
`RingHom.isLocalRing_eqLocus` · `Mathlib.RingTheory.LocalRing.Pullback`

The equalizer is the subring `f.eqLocus g` of `R`, and the statement is `IsLocalRing ↥(f.eqLocus g)` for `[IsLocalRing R]`. The target `T` can be a semiring.

<?decl RingHom.isLocalRing_eqLocus?>
:::

#### Fibers of quotients of polynomial rings

**Proposition (The fiber of a quotient of $R[X]$).** Let $S = R[X]/I$ and let $\mathfrak p$ be a prime of $R$. Then the fiber of $S$ over $\mathfrak p$ is
$$\kappa(\mathfrak p) \otimes_R S \cong \kappa(\mathfrak p)[X]/I\kappa(\mathfrak p)[X],$$
where $I\kappa(\mathfrak p)[X]$ is the ideal generated by the images of the elements of $I$.

*Proof.* The sequence $I \to R[X] \to S \to 0$ is exact. The tensor product with $\kappa(\mathfrak p)$ is right exact, so $\kappa(\mathfrak p) \otimes_R I \to \kappa(\mathfrak p) \otimes_R R[X] \to \kappa(\mathfrak p) \otimes_R S \to 0$ is exact. The middle term is $\kappa(\mathfrak p)[X]$, and the image of the first map is the ideal generated by the images of the elements of $I$. $\square$

With Section 3, the primes of $S$ over $\mathfrak p$ are the primes of $\kappa(\mathfrak p)[X]/I\kappa(\mathfrak p)[X]$. This ring is a quotient of a principal ideal domain, so its primes are easy to list.

::: mathlib
`Polynomial.fiberEquivQuotient` · `Mathlib.RingTheory.LocalRing.ResidueField.Polynomial`

The input is a surjective `f : R[X] →ₐ[R] S`, in place of a quotient. The result is an isomorphism of `p.Fiber S` with `p.ResidueField[X]` modulo the image of `RingHom.ker f` under `Polynomial.mapRingHom`.

<?decl Polynomial.fiberEquivQuotient?>
:::

**Proposition (The residue field of an extended prime).** Let $\mathfrak p$ be a prime of $R$, and let $\mathfrak P = \mathfrak p R[X]$. Then $\mathfrak P$ is a prime of $R[X]$, and $\kappa(\mathfrak P) \cong \kappa(\mathfrak p)(X)$, the field of rational functions over $\kappa(\mathfrak p)$.

*Proof.* The quotient $R[X]/\mathfrak p R[X]$ is $(R/\mathfrak p)[X]$, a domain, so $\mathfrak P$ is prime. The residue field of a prime is the fraction field of the quotient by it. The fraction field of $(R/\mathfrak p)[X]$ is $F(X)$, where $F$ is the fraction field of $R/\mathfrak p$, and $F = \kappa(\mathfrak p)$. $\square$

::: mathlib
`Polynomial.residueFieldMapCAlgEquiv` · `Mathlib.RingTheory.LocalRing.ResidueField.Polynomial`

The statement takes a prime `J` of `R[X]` over `I` with the hypothesis `J = Ideal.map Polynomial.C I`, and gives `J.ResidueField ≃ₐ[I.ResidueField] RatFunc I.ResidueField`.

<?decl Polynomial.residueFieldMapCAlgEquiv?>
:::

#### Finite étale extensions of local rings

Let $R \to S$ be a finite injective map of local rings, with residue fields $k_R$ and $k_S$. Chapter 8 defines unramified and étale algebras. Two facts from there are used here. If $S$ is unramified over $R$, then $\mathfrak m_R S = \mathfrak m_S$ and $k_S$ is a finite separable extension of $k_R$. If $S$ is étale over $R$, then it is also flat, so it is free over $R$ by the proposition on flatness and freeness of Section 2.

**Proposition (Monogenic extensions).** Let $R \to S$ be a finite injective map of local rings, and let $S$ be unramified over $R$. Then $S = R[\beta]$ for some $\beta \in S$.

*Proof idea.* The extension $k_S/k_R$ is finite and separable, so by the primitive element theorem $k_S = k_R(\bar\beta)$ for some $\bar\beta$, and this holds also for finite fields. Lift $\bar\beta$ to $\beta \in S$. The subring $R[\beta]$ maps onto $k_S = S/\mathfrak m_S = S/\mathfrak m_R S$, so $R[\beta] + \mathfrak m_R S = S$. Since $S$ is a finite $R$-module, the submodule form of Nakayama's lemma (Section 2) gives $R[\beta] = S$. $\square$

::: mathlib
`IsLocalRing.exists_adjoin_eq_top` · `Mathlib.RingTheory.LocalRing.Etale`

The hypotheses are `[Module.Finite R S] [FaithfulSMul R S] [Algebra.FormallyUnramified R S]` for local rings `R` and `S`, and the conclusion is `∃ β, R[β] = ⊤`, where `R[β]` is `Algebra.adjoin R {β}`. The step with Nakayama's lemma is `IsLocalRing.adjoin_residue_eq_top_iff_adjoin_eq_top`.

<?decl IsLocalRing.exists_adjoin_eq_top?>
:::

**Proposition (The derivative is a unit).** Let $R \to S$ be a finite injective map of local rings, let $S$ be étale over $R$, and let $S = R[\beta]$. Let $f$ be the minimal polynomial of $\beta$ over $R$. Then $f'(\beta)$ is a unit of $S$.

*Proof idea.* The ring $S$ is free over $R$, and its rank $n$ is the degree $[k_S : k_R]$, since $S/\mathfrak m_R S = k_S$. The elements $1, \bar\beta, \ldots, \bar\beta^{n-1}$ form a basis of $k_S$ over $k_R$, so by Nakayama's lemma $1, \beta, \ldots, \beta^{n-1}$ form a basis of $S$ over $R$. So $f$ is monic of degree $n$, and its reduction $\bar f$ is the minimal polynomial of $\bar\beta$ over $k_R$. This polynomial is separable, so $\bar f'(\bar\beta) \ne 0$. So $f'(\beta) \notin \mathfrak m_S$, and $f'(\beta)$ is a unit. $\square$

So $S \cong R[X]/(f)$ with $f'$ invertible modulo $f$: a finite étale extension of local rings is standard étale. The hypothesis "étale" is needed, as the second example below shows.

::: mathlib
`IsLocalRing.isUnit_aeval_derivative_minpoly_of_adjoin_eq_top` · `Mathlib.RingTheory.LocalRing.Etale`

The statement is `IsUnit (aeval β (derivative (minpoly R β)))` under `[Algebra.Etale R S]` and `R[β] = ⊤`. The reduction of the minimal polynomial is `IsLocalRing.minpoly_map_residue`, and the equality of ranks is `IsLocalRing.finrank_eq_finrank_residueField`.

<?decl IsLocalRing.isUnit_aeval_derivative_minpoly_of_adjoin_eq_top?>
:::

### Examples

**Example ($\mathbb{Z}/6\mathbb{Z}$).** The ring $\mathbb{Z}/6\mathbb{Z}$ is isomorphic to $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$ by the Chinese remainder theorem. The elements $3$ and $4$ correspond to $(1, 0)$ and $(0, 1)$. They are non-units, since $\gcd(3, 6) = 3$ and $\gcd(4, 6) = 2$, and $3 + 4 = 7 = 1$. So the ring is not local. Its two maximal ideals are $(2)$ and $(3)$, and the surjection of the proposition is the isomorphism $\mathbb{Z}/6\mathbb{Z} \to \mathbb{F}_2 \times \mathbb{F}_3$.

**Example (Two formal lines).** Let $k$ be a field, and let $f : k[[X]] \to k$ and $g : k[[Y]] \to k$ take the constant term. The pullback is the set of pairs $(a(X), b(Y))$ with $a(0) = b(0)$. The map $k[[X, Y]] \to k[[X]] \times_k k[[Y]]$ that sends $h(X, Y)$ to $(h(X, 0), h(0, Y))$ is surjective: the pair $(a, b)$ is the image of $a(X) + b(Y) - a(0)$. Its kernel is the ideal $(XY)$, since a series with $h(X, 0) = 0$ and $h(0, Y) = 0$ has no monomial that is a pure power of $X$ or of $Y$. So the pullback is $k[[X, Y]]/(XY)$. It is local, by the theorem on pullbacks, since $g$ is local. It is not a domain, since $X \cdot Y = 0$.

**Example (Fibers of the Gaussian integers).** Let $S = \mathbb{Z}[i] = \mathbb{Z}[X]/(X^2 + 1)$. By the proposition on fibers, the fiber over $(p)$ is $\mathbb{F}_p[X]/(X^2 + 1)$. For $p = 2$ this is $\mathbb{F}_2[X]/((X + 1)^2)$, with one prime, so one prime of $\mathbb{Z}[i]$ lies over $2$. For $p = 3$ the polynomial is irreducible, and the fiber is the field $\mathbb{F}_9$, so $(3)$ stays prime. For $p = 5$ the polynomial is $(X - 2)(X + 2)$, and the fiber is $\mathbb{F}_5 \times \mathbb{F}_5$, with two primes. The fiber over the prime $(0)$ is $\mathbb{Q}[X]/(X^2 + 1) = \mathbb{Q}(i)$, with the one prime $(0)$ of $\mathbb{Z}[i]$.

**Example (Étale and not étale).** Let $R = \mathbb{Z}_{(3)}$ and $S = \mathbb{Z}_{(3)}[i] = R[X]/(X^2 + 1)$. Since $X^2 + 1$ is irreducible over $\mathbb{F}_3$, the ring $S$ is local with residue field $\mathbb{F}_9$. Here $f = X^2 + 1$ and $f'(i) = 2i$, a unit of $S$, since $2$ and $i$ are units. Now let $R = \mathbb{Z}_{(2)}$ and $S = R[i]$. Then $S$ is local with maximal ideal $(1 + i)$, and $f'(i) = 2i = (1 + i)^2$ lies in $(1 + i)$. So $f'(i)$ is not a unit. This agrees with the proposition, since $S$ is not étale over $R$: the prime $2$ ramifies in $\mathbb{Z}[i]$.

### The library around it

The files of this section are `Mathlib/RingTheory/LocalRing/NonLocalRing.lean`, `Pullback.lean`, `LocalSubring.lean`, `Etale.lean` and `ResidueField/Polynomial.lean`. Section 3 lists their main declarations. The lines below name the results of this section.

- `RingHom.pullbackFst`: the projection of `f.pullback g` to `R`, the first factor.
- `RingHom.pullbackSnd`: the projection of `f.pullback g` to `S`, the second factor.
- `RingHom.isUnit_pullback_mk_iff`: an element of the pullback is a unit if and only if both coordinates are units.
- `IsLocalRing.not_isLocalRing_of_nontrivial_pi`: a product of at least two nontrivial semirings is not local.

Common errors of a learner:

- `f.pullback g` is a `Subring (R × S)`, so its elements are pairs with a proof. Use `RingHom.pullbackFst` in place of `Prod.fst` to get a ring map.
- The monogenic result needs `FaithfulSMul R S`, the injectivity of $R \to S$. Without it, $S$ is a finite algebra over a quotient of $R$.
- `Polynomial.residueFieldMapCAlgEquiv` needs the instances of the algebra between the two localizations. They are not found by instance search in every context.

### Exercises

1. (A) Show that $\mathbb{Z}/12\mathbb{Z}$ is not local, and give a surjection onto a product of two fields.
2. (A) Let $K$ be a field and $A = \mathbb{Z} \subseteq \mathbb{Q} = K$. Describe the local subring $A_{\mathfrak p}$ for $\mathfrak p = (p)$ and for $\mathfrak p = (0)$.
3. (A) Compute the fibers of $\mathbb{Z}[\sqrt{-5}] = \mathbb{Z}[X]/(X^2 + 5)$ over $(2)$, $(3)$, $(5)$ and $(7)$, and count the primes over each.
4. (B) Show that a nonzero ring is local if and only if it has no surjection onto a product of two nonzero rings.
5. (B) Let $\sigma$ be the complex conjugation on $\mathbb{C}[[X]]$, acting on the coefficients. Show that the equalizer of $\sigma$ and the identity is $\mathbb{R}[[X]]$, and check that it is local.
6. (B) Show that the residue field of the prime $(p)$ of $\mathbb{Z}[X]$ is $\mathbb{F}_p(X)$, and that the residue field of the prime $(p, X)$ is $\mathbb{F}_p$.
7. (B) Let $R = \mathbb{Z}_{(2)}$ and $S = R[\omega]$ with $\omega^2 + \omega + 1 = 0$. Show that $S$ is local with residue field $\mathbb{F}_4$, and that $f'(\omega)$ is a unit for $f = X^2 + X + 1$.
8. (C) Let $f : R \to T$ and $g : S \to T$ be ring maps, with $g$ surjective. Show that the projection of the pullback to $R$ is surjective, and that its kernel is isomorphic to the kernel of $g$.

### Notes and history

The pullbacks of rings with one surjective map are also called Milnor squares, after their use in algebraic K-theory. In algebraic geometry the pullback glues two spectra along a common closed subscheme. The monogenic structure of finite étale extensions of local rings is the local form of the structure theorem for étale algebras, which says that an étale algebra is locally standard étale. The Mathlib file cites Lemma 3.2 of the paper arXiv:2503.07846 on monogenic extensions.

### Reference

<?reference?>
