---
title: Explicit limits and colimits of types
kind: api
modules:
  - Mathlib.CategoryTheory.Limits.Types.ColimitType
  - Mathlib.CategoryTheory.Limits.Types.Products
  - Mathlib.CategoryTheory.Limits.Types.Coproducts
  - Mathlib.CategoryTheory.Limits.Types.Equalizers
  - Mathlib.CategoryTheory.Limits.Types.Coequalizers
  - Mathlib.CategoryTheory.Limits.Types.Pushouts
  - Mathlib.CategoryTheory.Limits.Types.Images
  - Mathlib.CategoryTheory.Limits.Types.Yoneda
  - Mathlib.CategoryTheory.Limits.Types.PreservesLimit
  - Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
  - Mathlib.CategoryTheory.Limits.FunctorToTypes
  - Mathlib.CategoryTheory.Limits.Set
  - Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
  - Mathlib.CategoryTheory.Limits.FintypeCat
explains:
  E2: [CategoryTheory.Functor.ιColimitType_jointly_surjective, CategoryTheory.Functor.CoconeTypes.IsColimit, CategoryTheory.Functor.ιColimitType_eq_iff, CategoryTheory.Limits.Types.productIso, CategoryTheory.Limits.Types.coproductIso, CategoryTheory.Limits.Types.binaryCofan_isColimit_iff, CategoryTheory.Limits.Types.equalizerIso, CategoryTheory.Limits.Types.Pushout, CategoryTheory.FunctorToTypes.binaryProductIso, CategoryTheory.Limits.Concrete.pullbackEquiv]
  E1: auto
families: []
requires: [V24.C01, V24.C02, V24.C03]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Explicit limits and colimits of types

### Overview

Sections 2 and 3 construct all small limits and colimits in the category of types: a limit is the set of compatible families, and a colimit is a quotient of a disjoint union. In practice a proof needs the familiar models. A product is a type of functions, a coproduct is a sigma type, an equalizer is a subtype, and a pushout along an injective map is a disjoint union with some points glued. This section gives the isomorphisms with these models, the tests for a cone or a cocone of types to be a limit or a colimit, and the same results for functors to types, for concrete categories and for finite types.

The section also explains the explicit colimit type `F.ColimitType` of a functor to types, which needs no universe conditions, and the identification of cones with sections of a functor to types.

### The library around it

#### The explicit colimit type

Let $F : J \to$ `Type`. The relation `F.ColimitTypeRel` on the pairs $(j, x)$ with $x \in F(j)$ relates $(j, x)$ to $(j', F(f)(x))$ for each map $f : j \to j'$. The type `F.ColimitType` is the quotient of the sigma type by this relation, with the maps `F.ιColimitType j`. It lives in the universe of $J$ and $F$ together, so it exists even when $J$ is large. Two classes are equal if and only if the pairs are joined by a chain of steps of the relation, `Functor.ιColimitType_eq_iff`, and each class comes from some $F(j)$, `Functor.ιColimitType_jointly_surjective`.

A cocone of $F$ in the category of types, with point in any universe, is the structure `F.CoconeTypes`: a type `CoconeTypes.pt` and maps `CoconeTypes.ι j` with the naturality condition `CoconeTypes.ι_naturality`. The proposition `CoconeTypes.IsColimit c` says that the induced map `F.descColimitType c` from the colimit type is a bijection. The cocone `F.coconeTypes` of the colimit type is a colimit, `Functor.isColimit_coconeTypes`. The lemma `CoconeTypes.IsColimit.iff_bijective` compares two cocones by a map between their points. The structure `CoconeTypes.IsColimitCore` gives the universal property as data, and `CoconeTypes.IsColimit.precompose` and `CoconeTypes.postcomp` move cocones along maps. Section 15 gives the description of this type for filtered $J$.

#### Products and terminal objects

| Lean name | Statement |
|---|---|
| `Types.productIso F` | $\prod_j F(j) \cong (j : J) \to F(j)$ |
| `Types.Small.productIso F` | the same for a small index type, through `Shrink` |
| `Types.binaryProductIso X Y` | $X \times Y$ in the category is the product type `X × Y` |
| `Types.binaryProductIsoProd` | the functor `Types.binaryProductFunctor` is isomorphic to `prod.functor` |
| `Types.isTerminalPUnit` | `PUnit` is terminal |
| `Types.isTerminalEquivUnique X` | $X$ is terminal if and only if it has exactly one element |
| `Types.terminalIso` | the chosen terminal object is `PUnit` |

The lemmas `Types.productIso_hom_comp_eval` and `Types.binaryProductIso_hom_comp_fst` compute the isomorphisms on the projections, and `Types.pi_lift_π_apply'` evaluates a map into a product. The cones `Types.productLimitCone` and `Types.binaryProductLimitCone` are the explicit limit cones.

#### Coproducts and initial objects

The coproduct of a family of types is the sigma type, `Types.coproductIso F : ∐ F ≅ (j : J) × F j`, and the binary coproduct is the sum type, `Types.binaryCoproductIso X Y : X ⨿ Y ≅ X ⊕ Y`. A type is initial if and only if it is empty, `Types.initial_iff_empty`, and `Types.isInitialPEmpty` is the explicit initial object.

**Proposition.** A binary cofan $X \to Z \leftarrow Y$ of types is a coproduct if and only if both maps are injective and their images are complementary subsets of $Z$.

*Proof sketch.* The map $X \oplus Y \to Z$ induced by the cofan is a bijection if and only if it is injective and surjective. Injectivity on each summand is the injectivity of the two maps. Injectivity across the summands says that the images are disjoint. Surjectivity says that the images cover $Z$. $\square$

The Lean statement is `Types.binaryCofan_isColimit_iff`. A special case is `Types.isCoprodOfMono f`: an injective map $f : X \to Y$ and the inclusion of the complement of its image make $Y$ a coproduct. For a family, the structure `CofanTypes` is a cofan with point in any universe, and `Cofan.nonempty_isColimit_iff_bijective_fromSigma` says that a cofan is a colimit if and only if the map from the sigma type is a bijection. Its corollaries are `Cofan.inj_injective_of_isColimit`, `Cofan.inj_jointly_surjective_of_isColimit` and `Cofan.inj_apply_eq_iff_of_isColimit`.

#### Equalizers, coequalizers and images

The equalizer of $g, h : Y \to Z$ is the subtype of the elements on which they agree, `Types.equalizerIso g h`. A fork $f : X \to Y$ is an equalizer if and only if each $y$ with $g(y) = h(y)$ has exactly one preimage under $f$, `Types.type_equalizer_iff_unique`. The coequalizer is a quotient, `Types.coequalizerIso`, and `Types.coequalizer_preimage_image_eq_of_preimage_eq` says that a subset $U$ of $Y$ with equal preimages under $f$ and $g$ is the preimage of its image in the coequalizer.

The image of a map $f$ in the category of types is its set-theoretic range, `Types.Image f`. The factorization `Types.monoFactorisation f` through it is an image factorization, `Types.isImage f`, so the category of types has images, the instance `Types.instHasImagesType`. The module `Mathlib.CategoryTheory.Limits.Types.Images` also proves that a sequential limit of types over $\mathbb{N}^{\mathrm{op}}$ with surjective transition maps has a surjective projection to the first object, `Types.surjective_π_app_zero_of_surjective_map`.

#### Pushouts

The type `Types.Pushout f g` of maps $f : S \to X_1$ and $g : S \to X_2$ is the quotient of $X_1 \oplus X_2$ by the equivalence relation generated by $f(s) \sim g(s)$, with the maps `Types.Pushout.inl` and `Types.Pushout.inr`. Its cocone is a colimit, `Types.Pushout.isColimitCocone`. When $f$ is injective, the relation `Types.Pushout.Rel'` is already an equivalence relation, `Types.Pushout.equivalence_rel'`, and the type `Types.Pushout' f g` is the quotient by it, with `Types.Pushout.equivPushout'` as the comparison. Then:

1. The map `Types.Pushout.inr f g` is injective, the instance `Types.Pushout.mono_inr`, and so is the right map of each pushout cocone, `Types.pushoutCocone_inr_mono_of_isColimit`.
2. The images of $x_1 \in X_1$ and $x_2 \in X_2$ are equal if and only if there is $s$ with $f(s) = x_1$ and $g(s) = x_2$, `Types.Pushout.inl_eq_inr_iff`.
3. A pushout square whose top map is injective is a pullback square, `Types.isPullback_of_isPushout`.

The lemma `Types.isPushout_of_isPullback_of_mono` goes the other way under conditions on the images and on injectivity.

#### Cones as sections

The cones over $F : J \to C$ with point $X$ correspond to the sections of the functor $j \mapsto \mathrm{Hom}(X, F(j))$. The module `Mathlib.CategoryTheory.Limits.Types.Yoneda` states this as `compYonedaSectionsEquiv`, `compCoyonedaSectionsEquiv` and `opCompYonedaSectionsEquiv`, with the limit forms `limitCompYonedaIsoCocone` and `limitCompCoyonedaIsoCone`. The isomorphism `whiskeringLimYonedaIsoCones` assembles them into an isomorphism of functors with the functor of cones. The module `Mathlib.CategoryTheory.Limits.Types.PreservesLimit` characterizes the presheaves of types that preserve a limit as the objects that are local for a family of maps, `Presheaf.preservesLimitsOfShape_eq_isLocal`, with `Presheaf.nonempty_isLimit_mapCone_iff` for one limit.

#### Functors to types and concrete categories

For $F, G : C \to$ `Type`, the functor `FunctorToTypes.prod F G` sends $a$ to the product type `F.obj a × G.obj a`, and `FunctorToTypes.binaryProductIso F G` identifies it with the categorical product. The coproduct is `FunctorToTypes.coprod F G` with `FunctorToTypes.binaryCoproductIso F G`. The lemma `FunctorToTypes.prod_ext` gives equality in the product from equality of the components. Each element of a colimit of functors to types comes from one stage, `FunctorToTypes.jointly_surjective`. The instance `Set.instPreservesColimitsOfShapeFunctorToTypesOfIsFilteredOrEmpty` says that the functor `Set.functorToTypes` from subsets of $X$ to types preserves filtered colimits: a directed union of subsets is the colimit.

For a concrete category $C$ whose forgetful functor preserves the limit, the module `Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory` gives the underlying types. The elements of a product are families, `Concrete.productEquiv`. The elements of a pullback of $f_1$ and $f_2$ are the pairs with $f_1(x_1) = f_2(x_2)$, `Concrete.pullbackEquiv`, with `Concrete.pullbackMk` to build an element. The elements of a multiequalizer are given by `Concrete.multiequalizerEquiv`. A terminal object has exactly one element, `Concrete.terminalIffUnique`, and an initial object is empty, `Concrete.initial_iff_empty_of_preserves_of_reflects`, when the forgetful functor preserves and reflects them. The lemmas `Concrete.widePullback_ext` and `Concrete.widePushout_exists_rep` give extensionality for wide pullbacks and representatives for wide pushouts.

#### Finite types

The category `FintypeCat` has finite limits and finite colimits, the instances `FintypeCat.hasFiniteLimits` and `FintypeCat.hasFiniteColimits`. The inclusion `FintypeCat.incl` into types creates and preserves them, `FintypeCat.inclusionCreatesFiniteLimits` and `FintypeCat.inclusion_preservesFiniteLimits`. So a finite limit of finite types is computed as in types. A colimit of finite types over a finite category is finite, `FintypeCat.finite_of_isColimit`, and `FintypeCat.productEquiv` describes a finite product.

#### Common errors

1. `Types.productIso F` needs `F : J → Type (max v u)` with the index in the universe `v`. For an index type in a larger universe use `Types.Small.productIso`.
2. The pushout lemmas `Types.Pushout.inl_eq_inr_iff` and `Types.pushoutCocone_inr_mono_of_isColimit` need `Mono f` for the first map $f$. Without it, the equivalence relation has longer chains.
3. `F.ColimitType` and `colimit F` are different types. The second exists only with universe conditions. To compare them, use `Functor.isColimit_coconeTypes` with `CoconeTypes.IsColimit.iff_bijective`.

### Exercises

1. (A) Show that the empty type is initial and that a type with one element is terminal in the category of types.
2. (A) Compute the equalizer of the maps $n \mapsto n$ and $n \mapsto 2n$ from $\mathbb{N}$ to $\mathbb{N}$.
3. (B) Prove that a binary cofan of types is a coproduct if and only if both maps are injective with complementary images.
4. (B) For an injective $f : S \to X_1$ and any $g : S \to X_2$, prove that the map from $X_2$ to the pushout is injective.
5. (B) Show that the explicit colimit type of a functor from a discrete category is the sigma type of its values.
6. (C) Show that in the category of groups, the forgetful functor does not preserve binary coproducts, so the results for coproducts in this section do not apply there.

### Reference

<?reference?>
