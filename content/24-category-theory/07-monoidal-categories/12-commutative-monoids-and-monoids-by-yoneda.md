---
title: Commutative monoids and monoids by Yoneda
kind: api
modules:
  - Mathlib.CategoryTheory.Monoidal.CommMon_
  - Mathlib.CategoryTheory.Monoidal.Cartesian.CommMon_
  - Mathlib.CategoryTheory.Monoidal.Cartesian.Mon
  - Mathlib.CategoryTheory.Monoidal.Internal.FunctorCategory
  - Mathlib.CategoryTheory.Monoidal.Internal.Limits
  - Mathlib.CategoryTheory.Monoidal.Opposite.Mon
  - Mathlib.CategoryTheory.Monoidal.Conv
explains:
  E2: [CategoryTheory.CommMon, CategoryTheory.CommMon.forget₂Mon, CategoryTheory.yonedaMon, CategoryTheory.yonedaMonFullyFaithful, CategoryTheory.essImage_yonedaMon, CategoryTheory.MonObj.ofRepresentableBy, CategoryTheory.Hom.monoid, CategoryTheory.Monoidal.monFunctorCategoryEquivalence, CategoryTheory.Mon.limit, CategoryTheory.Conv]
  E1: auto
families: []
requires: [V24.C03, V24.C04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Commutative monoids and monoids by Yoneda

### Overview

Section 2 defines a monoid object $M$ in a monoidal category, with a unit $\eta : \mathbb{1} \to M$ and a multiplication $\mu : M \otimes M \to M$. This section continues that theory in four directions.

First, in a braided category, a monoid object is commutative when $\mu$ does not change under the braiding. The commutative monoid objects form a category. Second, in a cartesian monoidal category, a monoid object is the same as an object $M$ with a monoid structure on each hom set $\mathrm{Hom}(X, M)$, natural in $X$. This is the Yoneda description of internal algebra, and the library proves it with a fully faithful functor from monoid objects to presheaves of monoids. Third, monoid objects in a functor category are functors to monoid objects, and limits of monoid objects are computed in the base category. Fourth, the maps from a comonoid to a monoid form a monoid under convolution.

**Example.** In the category of sets with the cartesian product, a monoid object is a monoid and a commutative monoid object is a commutative monoid. In the category of abelian groups with the tensor product, a monoid object is a ring and a commutative one is a commutative ring. In the category of presheaves of sets on a space, a monoid object is a presheaf of monoids.

### The library around it

#### Commutative monoid objects

Let $C$ be a braided monoidal category. A monoid object $M$ is commutative when $\beta_{M,M} \gg \mu = \mu$; the class is `CategoryTheory.IsCommMonObj`. The structure `CategoryTheory.CommMon C` bundles an object with the instances `CategoryTheory.MonObj` and `CategoryTheory.IsCommMonObj`. A map of commutative monoid objects is a map of monoid objects, so the category is a full subcategory of `CategoryTheory.Mon C`.

The functor `CategoryTheory.CommMon.forget₂Mon` is the inclusion. It is full and faithful by `CategoryTheory.CommMon.fullyFaithfulForget₂Mon`. On objects it is `CategoryTheory.CommMon.toMon`. The trivial commutative monoid is `CategoryTheory.CommMon.trivial`, on the unit object. The constructor `CategoryTheory.CommMon.mkIso` makes an isomorphism from an isomorphism of the underlying objects that respects the unit and the multiplication; the default proofs of the two conditions use automation.

#### Monoid objects by Yoneda

Let $C$ be a cartesian monoidal category and $M$ a monoid object. For each object $X$, the set $\mathrm{Hom}(X, M)$ is a monoid: the unit is $X \to \mathbb{1} \to M$, and the product of $f$ and $g$ is
$$f \cdot g = \langle f, g \rangle \gg \mu.$$
This is the instance `CategoryTheory.Hom.monoid`, with the formulas `CategoryTheory.Hom.one_def` and `CategoryTheory.Hom.mul_def`. When $M$ is commutative, `CategoryTheory.Hom.commMonoid` makes the monoid commutative. A map $h : Y \to X$ gives a monoid map $\mathrm{Hom}(X, M) \to \mathrm{Hom}(Y, M)$ by composition, by `CategoryTheory.MonObj.comp_mul` and `CategoryTheory.MonObj.comp_one`.

So $M$ gives a presheaf of monoids `CategoryTheory.yonedaMonObj M`, of type `Cᵒᵖ ⥤ MonCat`, and the construction is a functor `CategoryTheory.yonedaMon` from `CategoryTheory.Mon C` to presheaves of monoids.

**Theorem.** The functor `CategoryTheory.yonedaMon` is fully faithful. Its essential image is the presheaves of monoids whose underlying presheaf of sets is representable.

*Proof.* Faithfulness follows from the Yoneda lemma, because the underlying map of presheaves of sets determines the map of objects. For fullness, let $\alpha$ be a map of presheaves of monoids from $\mathrm{Hom}(-, M)$ to $\mathrm{Hom}(-, N)$. By the Yoneda lemma, $\alpha$ is composition with $f = \alpha_M(\mathrm{id}_M)$. The multiplication of $M$ is the product $\mathrm{fst} \cdot \mathrm{snd}$ in the monoid $\mathrm{Hom}(M \times M, M)$, by `CategoryTheory.MonObj.mul_eq_mul`. Since $\alpha$ is a monoid map, $\mu_M \gg f = (\mathrm{fst} \gg f) \cdot (\mathrm{snd} \gg f) = (f \times f) \gg \mu_N$. The same argument with the unit shows that $f$ respects the unit. For the image, let $F$ be a presheaf of monoids whose underlying presheaf is represented by $X$. The multiplication of $F(X \times X)$ applied to the two projections gives an element of $F(X \times X) \cong \mathrm{Hom}(X \times X, X)$, which is the multiplication of $X$. The monoid axioms follow from the axioms of $F$ by naturality. $\square$

The full and faithful structure is `CategoryTheory.yonedaMonFullyFaithful`, the image is `CategoryTheory.essImage_yonedaMon`, and the monoid object from a representation is `CategoryTheory.MonObj.ofRepresentableBy`. The commutative version is `CategoryTheory.IsCommMonObj.ofRepresentableBy`, and `CategoryTheory.isCommMonObj_iff_isMulCommutative` says that $M$ is commutative if and only if the monoid $\mathrm{Hom}(X, M)$ is commutative for each object $X$.

The theorem is the reason why many statements about internal algebra reduce to statements about ordinary monoids. A monoidal functor $F$ that preserves the cartesian structure gives the monoid map `CategoryTheory.Functor.homMonoidHom` from $\mathrm{Hom}(X, M)$ to $\mathrm{Hom}(F X, F M)$, and `CategoryTheory.Functor.FullyFaithful.homMulEquiv` makes it an isomorphism when $F$ is fully faithful.

The same module puts a cartesian monoidal structure on `CategoryTheory.Mon C`, with the product of the underlying objects; this is `CategoryTheory.Mon.instCartesianMonoidalCategory`. The trivial monoid object is a zero object, by `CategoryTheory.Mon.isZero_trivial`, so `CategoryTheory.Mon C` has zero maps.

#### Functor categories, limits and opposites

Let $D$ be monoidal and $C$ a category, and give `C ⥤ D` the pointwise structure of Section 5. A monoid object in `C ⥤ D` is a functor $A$ with natural maps $\mathbb{1} \to A$ and $A \otimes A \to A$. At each object $X$ these give a monoid object $A(X)$ of $D$, and the maps $A(f)$ are maps of monoid objects.

**Theorem.** There is an equivalence `CategoryTheory.Monoidal.monFunctorCategoryEquivalence` between `CategoryTheory.Mon (C ⥤ D)` and `C ⥤ CategoryTheory.Mon D`. The same holds for comonoid objects, by `CategoryTheory.Monoidal.comonFunctorCategoryEquivalence`, and for commutative monoid objects when $D$ is braided, by `CategoryTheory.Monoidal.commMonFunctorCategoryEquivalence`.

The docstring gives the intended application: a presheaf of rings is a monoid object in presheaves of abelian groups, and a module over it is a module object in the sense of Section 13.

The module `Mathlib.CategoryTheory.Monoidal.Internal.Limits` shows that the forgetful functor from `CategoryTheory.Mon C` to $C$ creates limits. Let $F : J \to$ `CategoryTheory.Mon C` and let $c$ be a limit cone of the underlying diagram in $C$. The unit $\mathbb{1} \to c.\mathrm{pt}$ is the map into the limit with the components $\eta$. The multiplication $c.\mathrm{pt} \otimes c.\mathrm{pt} \to c.\mathrm{pt}$ is the map into the limit with the components $(\pi_j \otimes \pi_j) \gg \mu$. The result is `CategoryTheory.Mon.limit`, and the instances give `CategoryTheory.Limits.HasLimitsOfShape J (CategoryTheory.Mon C)` when $C$ has these limits. The docstring says that this could replace the separate constructions of limits of monoids, rings and algebras.

The module `Mathlib.CategoryTheory.Monoidal.Opposite.Mon` gives the equivalence `MonObj.mopEquiv` between monoid objects in $C$ and in the monoidal opposite. The multiplication of the image is $\mu$ with the factors in the other order, by the instance `MonObj.mopMonObj`. Its composite with the forgetful functors is described by `MonObj.mopEquivCompForgetIso`.

#### The convolution monoid

Let $M$ be a comonoid object, with the counit $\varepsilon$ and the comultiplication $\Delta$, and let $N$ be a monoid object. The type `CategoryTheory.Conv M N` is a copy of $\mathrm{Hom}(M, N)$ with the monoid structure
$$1 = \varepsilon \gg \eta, \qquad f * g = \Delta \gg (f \otimes g) \gg \mu,$$
by `CategoryTheory.Conv.one_eq` and `CategoryTheory.Conv.mul_eq`. The axioms follow from coassociativity, associativity and the unit laws. When $M$ and $N$ are the same bimonoid object, the antipode of a Hopf object is an inverse of the identity in this monoid; see Section 15.

#### Common errors

1. The monoid structure on $\mathrm{Hom}(X, M)$ needs a cartesian monoidal category. In the category of abelian groups with the tensor product, `CategoryTheory.Hom.monoid` does not apply, because $\langle f, g \rangle$ needs a product.
2. `CategoryTheory.Conv M N` is a type synonym. Write the map as an element of `CategoryTheory.Conv M N` before using the product; on the hom type itself Lean finds no convolution product.
3. The equivalence of monoids with the monoidal opposite is `MonObj.mopEquiv`, at the root namespace, and not a name under `CategoryTheory.Mon`.

### Exercises

1. (A) In the category of sets, check that the monoid $\mathrm{Hom}(X, M)$ is the monoid of functions $X \to M$ with the pointwise product.
2. (A) Show that a monoid map $M \to N$ gives a monoid map $\mathrm{Hom}(X, M) \to \mathrm{Hom}(X, N)$ for each $X$.
3. (B) Prove the forward direction of `CategoryTheory.isCommMonObj_iff_isMulCommutative`: if $M$ is commutative, then $f \cdot g = g \cdot f$ in $\mathrm{Hom}(X, M)$.
4. (B) Describe the monoid objects in `C ⥤ Type` for $C$ the category with two objects and one map between them.
5. (B) In the category of sets, each set $X$ is a comonoid by the diagonal. Show that `CategoryTheory.Conv X N` is the monoid of functions $X \to N$ with the pointwise product.
6. (C) Prove that the limit of a diagram of commutative monoid objects, computed in monoid objects, is commutative.

### Reference

<?reference?>
