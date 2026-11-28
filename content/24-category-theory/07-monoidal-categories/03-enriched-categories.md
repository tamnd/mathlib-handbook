---
title: Enriched categories
kind: api
modules:
  - Mathlib.CategoryTheory.Enriched.Basic
  - Mathlib.CategoryTheory.Enriched.EnrichedCat
  - Mathlib.CategoryTheory.Enriched.FunctorCategory
  - Mathlib.CategoryTheory.Enriched.HomCongr
  - Mathlib.CategoryTheory.Enriched.Opposite
  - Mathlib.CategoryTheory.Enriched.Ordinary.Basic
  - Mathlib.CategoryTheory.Enriched.Limits.HasConicalLimits
  - Mathlib.CategoryTheory.Enriched.Limits.HasConicalProducts
  - Mathlib.CategoryTheory.Enriched.Limits.HasConicalPullbacks
  - Mathlib.CategoryTheory.Enriched.Limits.HasConicalTerminal
explains:
  E2: [CategoryTheory.EnrichedCategory, CategoryTheory.eComp, CategoryTheory.EnrichedFunctor, CategoryTheory.EnrichedNatTrans, CategoryTheory.ForgetEnrichment, CategoryTheory.enrichedCategoryTypeEquivCategory, CategoryTheory.EnrichedOrdinaryCategory, CategoryTheory.eHomEquiv, CategoryTheory.Enriched.HasConicalLimit, CategoryTheory.Enriched.FunctorCategory.enrichedHom]
  E1: auto
families: []
requires: [V24.C01, V24.C02, V24.C04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Enriched categories

### Overview

In an ordinary category the morphisms from $X$ to $Y$ form a set. In many examples this set has more structure. The linear maps between two modules form a module, the continuous maps between two spaces form a space, and the morphisms between two chain complexes form a chain complex. A category *enriched* in a monoidal category $V$ has an object $\mathrm{Hom}(X, Y)$ of $V$ for each pair of objects, and its composition is a morphism $\mathrm{Hom}(X, Y) \otimes \mathrm{Hom}(Y, Z) \to \mathrm{Hom}(X, Z)$ of $V$. For $V$ the category of types with the cartesian product, this is an ordinary category.

This section describes the enriched categories, functors and natural transformations of the library, the bicategory that they form, and the comparison with ordinary categories. A category with an ordinary structure and an enriched structure that agree is an *enriched ordinary category*. The library uses this form for functor categories, for opposite categories and for conical limits. The section needs the monoidal categories of Section 1 and the braidings of Section 2, and the limits of Chapter 4.

### The library around it

#### Enriched categories and functors

The class `EnrichedCategory V C` has three fields of data: `EnrichedCategory.Hom X Y : V`, written `X ⟶[V] Y`, the identity `EnrichedCategory.id X : 𝟙_ V ⟶ X ⟶[V] X`, and the composition `EnrichedCategory.comp X Y Z : (X ⟶[V] Y) ⊗ (Y ⟶[V] Z) ⟶ X ⟶[V] Z`. The names `eId V X` and `eComp V X Y Z` give access to the last two. The axioms `EnrichedCategory.id_comp`, `EnrichedCategory.comp_id` and `EnrichedCategory.assoc` are diagrams in $V$: the unitors and the associator of $V$ appear in them where an ordinary category has equalities of composites. The library calls the first two `e_id_comp` and `e_comp_id` in their form with `eId` and `eComp`.

A $V$-functor `EnrichedFunctor V C D` has a function `EnrichedFunctor.obj` on objects and a morphism `EnrichedFunctor.map X Y : (X ⟶[V] Y) ⟶ (obj X ⟶[V] obj Y)` of $V$ for each pair. The axioms `EnrichedFunctor.map_id` and `EnrichedFunctor.map_comp` say that it respects `eId` and `eComp`. The identity `EnrichedFunctor.id` and the composite `EnrichedFunctor.comp` are the usual ones, and `EnrichedFunctor.ext` proves two $V$-functors equal from their objects and their maps.

The category $V$ need not be concrete, so a $V$-category has no underlying set of morphisms in general. The *underlying category* takes as morphisms $X \to Y$ the morphisms $𝟙_V \to \mathrm{Hom}(X, Y)$ of $V$. In Mathlib this is the type synonym `ForgetEnrichment V C` with the instance `categoryForgetEnrichment`. The functions `ForgetEnrichment.of` and `ForgetEnrichment.to` move objects in and out, and `ForgetEnrichment.homOf` and `ForgetEnrichment.homTo` move morphisms. A $V$-functor gives an ordinary functor `EnrichedFunctor.forget` between the underlying categories.

For $V = $ `Type v` the two notions agree. The equivalence `enrichedCategoryTypeEquivCategory C` identifies `EnrichedCategory (Type v) C` with `Category.{v} C`, through `categoryOfEnrichedCategoryType` and `enrichedCategoryTypeOfCategory`. The equivalence `enrichedFunctorTypeEquivFunctor` does the same for functors. The proof is a translation: a morphism $1 \to \mathrm{Hom}(X, Y)$ in types is an element of $\mathrm{Hom}(X, Y)$, and the tensor product of types is the cartesian product.

A lax monoidal functor $F : V \to W$ changes the base of the enrichment. The type synonym `TransportEnrichment F C` has `F.obj (X ⟶[V] Y)` as its objects of morphisms, and the lax structure of $F$ gives the identities and the composition, by `TransportEnrichment.eId_eq` and `TransportEnrichment.eComp_eq`.

#### Enriched natural transformations

A $V$-natural transformation $\alpha : F \to G$ has a component $𝟙_V \to \mathrm{Hom}(F X, G X)$ for each object $X$, natural in an enriched sense. This is a natural transformation between the underlying functors, so the library defines `EnrichedNatTrans F G` as a structure whose field `EnrichedNatTrans.out` is a natural transformation `F.forget ⟶ G.forget`. The instance `EnrichedFunctor.category` makes the $V$-functors from $C$ to $D$ into a category with these morphisms.

The object of natural transformations in $V$ needs limits in $V$ and is not in this module. The library gives instead the presheaf `enrichedNatTransYoneda F G : Vᵒᵖ ⥤ Type _` that this object would represent. Its value at $A$ is `GradedNatTrans`, the transformations of degree $A$. Their naturality needs the half-braidings of the Drinfeld center `Center V`, so the construction assumes that $V$ is braided and uses `Center.ofBraided`. For $V$ the category of types, `enrichedNatTransYonedaTypeIsoYonedaNatTrans` identifies this presheaf with the presheaf represented by the type of natural transformations.

The bundled $V$-categories form the type `EnrichedCat V`, with `EnrichedCat.of C` for a $V$-category $C$. The instance `EnrichedCat.bicategory` makes it a bicategory. The 1-cells are the $V$-functors, the 2-cells are the $V$-natural transformations, and `EnrichedCat.whiskerLeft`, `EnrichedCat.whiskerRight`, `EnrichedCat.associator`, `EnrichedCat.leftUnitor` and `EnrichedCat.rightUnitor` give the rest of the structure. Chapter 10 describes bicategories.

#### Enriched ordinary categories

Most examples are ordinary categories with an enrichment. The class `EnrichedOrdinaryCategory V C` asks for a category structure, an enrichment and an equivalence `EnrichedOrdinaryCategory.homEquiv : (X ⟶ Y) ≃ (𝟙_ V ⟶ X ⟶[V] Y)`. The fields `EnrichedOrdinaryCategory.homEquiv_id` and `EnrichedOrdinaryCategory.homEquiv_comp` say that it sends identities to `eId` and composites to composites through `eComp`. The name `eHomEquiv V` gives the same equivalence. The underlying category of a $V$-category is enriched ordinary, by `ForgetEnrichment.enrichedOrdinaryCategory`, and `ForgetEnrichment.equiv` is an equivalence of `ForgetEnrichment V D` with $D$ for an enriched ordinary category $D$. A full subcategory of an enriched ordinary category is again one, by `instEnrichedOrdinaryCategoryFullSubcategory`. The simplicial categories of algebraic topology are the case $V$ = simplicial sets: `SimplicialCategory` is an abbreviation of this class.

In an enriched ordinary category, an ordinary morphism acts on the objects of morphisms:

| Lean name | Statement |
|---|---|
| `eHomWhiskerLeft V X g` | postcomposition with $g : Y \to Y'$, a morphism $\mathrm{Hom}(X, Y) \to \mathrm{Hom}(X, Y')$ of $V$ |
| `eHomWhiskerRight V f Y` | precomposition with $f : X \to X'$, a morphism $\mathrm{Hom}(X', Y) \to \mathrm{Hom}(X, Y)$ of $V$ |
| `eHom_whisker_exchange` | the two actions commute |
| `eHomFunctor V C` | the functor $C^{op} \to (C \to V)$ of the objects of morphisms |
| `eCoyoneda V X` | the functor $Y \mapsto \mathrm{Hom}(X, Y)$ from $C$ to $V$ |
| `Iso.eHomCongr V α β` | isomorphisms $X \cong X_1$ and $Y \cong Y_1$ give $\mathrm{Hom}(X, Y) \cong \mathrm{Hom}(X_1, Y_1)$ |
| `Iso.eHomCongr_comp` | this isomorphism respects composition |

#### Opposites and functor categories

When $V$ is braided, the opposite $C^{op}$ of a $V$-category is a $V$-category, by the instance `EnrichedCategory.opposite`. Its object of morphisms from $X$ to $Y$ is $\mathrm{Hom}(Y, X)$, and its composition is the composition of $C$ after the braiding that swaps the two factors, by `eComp_op_eq`. A braiding is necessary for this, because the factors of the tensor product come in the wrong order. The equivalence `forgetEnrichmentOppositeEquivalence V C` compares the underlying category of $C^{op}$ with the opposite of the underlying category of $C$, and `EnrichedOrdinaryCategory.opposite` makes the opposite of an enriched ordinary category enriched ordinary.

Let $C$ be enriched ordinary over $V$ and let $J$ be a category. The $V$-object of morphisms between two functors $F_1, F_2 : J \to C$ is the end of the bifunctor $(j, j') \mapsto \mathrm{Hom}(F_1 j, F_2 j')$: it is the object of families $\mathrm{Hom}(F_1 j, F_2 j)$ that are natural in $j$. The functor `Enriched.FunctorCategory.diagram V F₁ F₂` is this bifunctor, the condition `Enriched.FunctorCategory.HasEnrichedHom V F₁ F₂` asks that the end exists, and `Enriched.FunctorCategory.enrichedHom V F₁ F₂` is the end. The equivalence `Enriched.FunctorCategory.homEquiv` identifies ordinary natural transformations with morphisms from the unit to this object. So `Enriched.FunctorCategory.enrichedOrdinaryCategory` makes the functor category enriched ordinary over $V$ when all these ends exist.

The functor category is also enriched over the functor category `J ⥤ V`. The object `Enriched.FunctorCategory.functorEnrichedHom V F₁ F₂` sends $j$ to the object of morphisms between the restrictions of $F_1$ and $F_2$ to the category `Under j`. This gives `Enriched.FunctorCategory.functorEnrichedCategory` and `Enriched.FunctorCategory.functorEnrichedOrdinaryCategory`. The limit of this functor is the $V$-object of morphisms, by `Enriched.FunctorCategory.isLimitConeFunctorEnrichedHom`.

#### Conical limits

A limit in the underlying category of an enriched category need not be a limit in the enriched sense. The enriched condition is that each functor $\mathrm{Hom}(X, -) : C \to V$ preserves it. The class `Enriched.HasConicalLimit V F` extends `HasLimit F` with the field `Enriched.HasConicalLimit.preservesLimit_eCoyoneda`, which says that `eCoyoneda V X` preserves the limit of $F$ for each $X$. The instance `Enriched.HasConicalLimit.toHasLimit` forgets the enriched part, and `Enriched.HasConicalLimit.of_iso` moves it along an isomorphism of diagrams.

The library has the usual families of this class. `Enriched.HasConicalLimitsOfShape J V C` asks for each diagram of shape $J$, and `Enriched.HasConicalLimitsOfSize` and `Enriched.HasConicalLimits` ask for all small shapes. The class `Enriched.HasConicalProducts V C` and the abbreviations `Enriched.HasConicalPullbacks V C` and `Enriched.HasConicalTerminal V C` cover products, pullbacks and the terminal object. Each one gives the corresponding ordinary limits, for example `Enriched.instHasProductsOfHasConicalProducts`, and conical products give a conical terminal object, by `Enriched.HasConicalProducts.hasConicalTerminal`. A conical limit of shape $J$ is also a conical limit of an equivalent shape, by `Enriched.HasConicalLimitsOfShape.of_equiv`.

#### Common errors

1. `ForgetEnrichment V C` is a type synonym for $C$. An object of $C$ must be moved with `ForgetEnrichment.of`, and a morphism of $V$ with `ForgetEnrichment.homOf`, or the elaborator does not find the category instance.
2. The constructions need different hypotheses on $V$. `EnrichedCat V` and the category `EnrichedFunctor.category` need only a monoidal structure. The opposite $V$-category and the presheaf `enrichedNatTransYoneda` also need `BraidedCategory V`, and an instance search for them fails without it.
3. In the classes for conical limits, $V$ is an output parameter. A category with two different monoidal structures on $V$ in scope can make instance search pick the wrong one.

### Exercises

1. (A) Show that a category enriched in `Type v` with the cartesian monoidal structure has an ordinary category structure with the same objects, by writing the composition and the identities.
2. (A) Let $V$ be the category of abelian groups with the tensor product. Show that a $V$-category with one object is a ring.
3. (B) Show that an enriched ordinary category $C$ over $V$ has, for each object $X$, the functor $\mathrm{Hom}(X, -) : C \to V$, and that it sends an isomorphism of $C$ to an isomorphism of $V$.
4. (B) Show that a conical terminal object $T$ in an enriched ordinary category over $V$ has $\mathrm{Hom}(X, T)$ isomorphic to the terminal object of $V$ for each $X$, when $V$ has a terminal object.
5. (B) Explain why the opposite of a $V$-category needs a braiding on $V$, by writing the composition of $C^{op}$ in terms of the composition of $C$.
6. (C) Let $V$ be the category of $k$-modules for a commutative ring $k$. Show that the $V$-object of morphisms between two functors $F_1, F_2 : J \to C$ is the submodule of $\prod_j \mathrm{Hom}(F_1 j, F_2 j)$ of the natural families, when $J$ is small.

### Reference

<?reference?>
