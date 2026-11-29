---
title: Small, countable and finite categories
kind: api
modules:
  - Mathlib.CategoryTheory.EssentiallySmall
  - Mathlib.CategoryTheory.Countable
  - Mathlib.CategoryTheory.FinCategory.Basic
  - Mathlib.CategoryTheory.FinCategory.AsType
  - Mathlib.CategoryTheory.FintypeCat
explains:
  E2: [CategoryTheory.EssentiallySmall, CategoryTheory.LocallySmall, CategoryTheory.essentiallySmall_iff, CategoryTheory.equivSmallModel, CategoryTheory.FinCategory, CategoryTheory.CountableCategory, FintypeCat.Skeleton.equivalence, FintypeCat.equivEquivIso, FintypeCat]
  E1: auto
lower:
  FintypeCat: "the full subcategory of Type on the finite types, with the explicit skeleton FintypeCat.Skeleton.equivalence"
families: []
requires: [V24.C01, V01, V03]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Small, countable and finite categories

### Overview

A category in Mathlib is a type `C` with an instance `Category.{v, u} C`, and the two universe levels measure its size: `u` for the objects and `v` for the morphisms. Many theorems need a bound on this size. A limit of a diagram indexed by $J$ exists in the category of types `Type w` when $J$ has objects and morphisms in `Type w`, and the adjoint functor theorem of Chapter 5 needs a small set of generators. A bound by a universe level is too rigid, because it changes under an equivalence of categories, while the theorems do not.

This section describes the size conditions that are invariant under equivalence. A category is *locally small* for a universe `w` when each type of morphisms is in bijection with a type in `Type w`, and *essentially small* when it is equivalent to a category with objects and morphisms in `Type w`. The section then describes countable and finite categories, which index the countable and finite limits, and the category `FintypeCat` of finite types. It needs the equivalences and the skeletons of Section 3.

### The library around it

#### Small models

The size of a type is measured by the class `Small.{w} α` of the logic library: it says that $\alpha$ is in bijection with some type in `Type w`, and `Shrink α` is a chosen such type. For categories the module `Mathlib.CategoryTheory.EssentiallySmall` has three classes:

1. `LocallySmall.{w} C` says that each type `X ⟶ Y` is `w`-small, by its field `LocallySmall.hom_small`.
2. `EssentiallySmall.{w} C` says that $C$ is equivalent to a small category `S : Type w` with `SmallCategory S`, by its field `EssentiallySmall.equiv_smallCategory`.
3. `Small.{w} C` applies to the type of objects, as for each type.

The constructor `EssentiallySmall.mk'` takes an equivalence `C ≌ S` with a small category. For an essentially small category, `SmallModel C` is a chosen small category and `equivSmallModel C : C ≌ SmallModel C` is the equivalence. Both classes are invariant under equivalence, by `essentiallySmall_congr` and `locallySmall_congr`, which is the reason for their definition.

The main characterization is `essentiallySmall_iff`: a category $C$ is essentially small for `w` if and only if its skeleton is `w`-small and $C$ is locally small. The proof sketch has two parts. If $C$ is equivalent to a small category $S$, then the skeleton of $C$ is in bijection with the skeleton of $S$, a quotient of a small type, and each hom type of $C$ is in bijection with a hom type of $S$. Conversely, the skeleton is equivalent to $C$, by Section 3. Its objects form a small type, and the construction `ShrinkHoms` replaces its hom types by small copies, through the equivalence `ShrinkHoms.equivalence`. The objects are replaced by `Shrink` through `Shrink.equivalence`. The composite of the two equivalences is a small model.

| Lean name | Statement |
|---|---|
| `essentiallySmall_of_small_of_locallySmall` | small objects and small hom types give an essentially small category |
| `locallySmall_of_essentiallySmall` | an essentially small category is locally small |
| `small_skeleton_of_essentiallySmall` | an essentially small category has a small skeleton |
| `essentiallySmall_iff_of_thin` | for a thin category, only the skeleton matters |
| `locallySmall_of_thin` | a thin category is locally small for each universe |
| `locallySmall_self` | a category with morphisms in `Type v` is locally small for `v` |
| `locallySmall_of_faithful` | a faithful functor to a locally small category reflects local smallness |
| `essentiallySmall_of_fully_faithful` | a fully faithful functor to an essentially small category reflects essential smallness |
| `essentiallySmall_fullSubcategory_mem` | the full subcategory on a small set of objects of a locally small category is essentially small |
| `Discrete.essentiallySmallOfSmall` | the discrete category on a small type is essentially small |

The category of all groups is locally small for its own universe, but it is not essentially small: its skeleton has one object for each isomorphism class of groups, and these form a proper class. A preorder on a type in `Type u` is essentially small for `u`, by `essentiallySmall_iff_of_thin`.

#### Countable categories

A category is countable when it has countably many objects and countably many morphisms between any two objects. The class `CountableCategory J` has the two fields `CountableCategory.countableObj` and `CountableCategory.countableHom`. A countable category is essentially small for every universe, and the library makes the small model explicit: `CountableCategory.ObjAsType J` replaces the objects by a type in `Type`, with the equivalence `CountableCategory.objAsTypeEquiv`, and `CountableCategory.HomAsType J` also replaces the morphisms, with the equivalence `CountableCategory.homAsTypeEquiv`. The instances `countableCategoryDiscreteOfCountable` and `countableCategoryOpposite` give the discrete category on a countable type and the opposite of a countable category. Countable categories index the countable limits, and the category of a countable directed set gives the shape of a sequential limit.

#### Finite categories

A finite category is a small category with a finite type of objects and a finite type of morphisms between any two objects. The class `FinCategory J` has two fields of data, `FinCategory.fintypeObj` and `FinCategory.fintypeHom`, which give `Fintype` instances. The finite limits of Chapter 4 are the limits indexed by a finite category. The library gives instances for the common shapes:

- `finCategoryDiscreteOfFintype`: the discrete category on a finite type, which indexes finite products;
- `finCategoryOpposite`: the opposite of a finite category;
- `finCategoryUlift`: a finite category moved to a higher universe.

The module `Mathlib.CategoryTheory.FinCategory.AsType` gives the small model in `Type` for a finite category $\alpha$. The type `FinCategory.ObjAsType α` replaces the objects by `Fin n`, where $n$ is the number of objects, with the equivalence `FinCategory.objAsTypeEquiv`. The type `FinCategory.AsType α` also replaces each hom type by `Fin m`, and `FinCategory.equivAsType` is the equivalence with $\alpha$. The instance `FinCategory.asTypeFinCategory` makes it a finite category in the lowest universe. A theorem about all finite limits can so be reduced to finite categories in `Type`.

#### The category of finite types

**Definition (Category of finite types).** The category of finite sets has the finite sets as objects and all maps between them as morphisms. It is a full subcategory of the category of sets, and it is the target of the fibre functors of Galois theory.

The category `FintypeCat` has the finite types as objects and all functions between them as morphisms. It is the full subcategory of `Type u` on the finite types, and the functor `FintypeCat.incl` is the inclusion, full and faithful by the instances `FintypeCat.instFullIncl` and `FintypeCat.instFaithfulIncl`. An object is built by `FintypeCat.of X` from a type with `Finite X`, and a morphism from a function by `FintypeCat.homMk`. Two morphisms are equal when they agree on elements, by `FintypeCat.hom_ext`. An isomorphism of finite types is a bijection: `FintypeCat.equivEquivIso` identifies `A ≃ B` with `A ≅ B`.

The skeleton of `FintypeCat` is explicit. The type `FintypeCat.Skeleton` has one object for each natural number $n$, made by `FintypeCat.Skeleton.mk n`, and `FintypeCat.Skeleton.len` reads the number back. The functor `FintypeCat.Skeleton.incl` sends $n$ to `Fin n`. It is fully faithful and essentially surjective, because each finite type is in bijection with `Fin n` for its cardinality $n$. So it is an equivalence, `FintypeCat.Skeleton.equivalence`, and `FintypeCat.isSkeleton` says that `FintypeCat.Skeleton` is a skeleton of `FintypeCat`. In particular `FintypeCat` is essentially small for the lowest universe. The functor `FintypeCat.uSwitch` and the equivalence `FintypeCat.uSwitchEquivalence` move finite types between universes. The instances `FintypeCat.instFiniteHom` and `FintypeCat.instFiniteAut` say that each type of morphisms and each automorphism group is finite. This category is the target of the fibre functor of a Galois category in Volume 25.

#### Common errors

1. `EssentiallySmall.{w} C` and `Small.{w} C` are different. The first one is a property of the category and is invariant under equivalence. The second one is a property of the type of objects. The category of all groups in `Type u` has its objects in `Type (u + 1)`, so it is not `u`-small, and its skeleton is not `u`-small either.
2. `FinCategory J` is data, not a proposition, because its fields are `Fintype` instances. Two different instances can exist on the same category, and a proof that needs a specific one must name it.
3. `FintypeCat` is an abbreviation for a full subcategory of `Type u`. A lemma about `Type u` does not apply to an object `X : FintypeCat` until the proof moves to `X.obj` or applies `FintypeCat.incl`.

### Exercises

1. (A) Show that the discrete category on `Fin 3` is a finite category, and describe its small model.
2. (A) Prove that the category of a finite partial order is a finite category.
3. (B) Show that a category equivalent to a countable category is essentially small for the lowest universe.
4. (B) Prove that the category of finite-dimensional vector spaces over a field $k$ is essentially small for the universe of $k$.
5. (B) Show that the automorphism group of `Fin n` in `FintypeCat` is isomorphic to the symmetric group on $n$ letters.
6. (C) Prove that the category of all groups in `Type u` is not essentially small for `u`.

### Reference

<?reference?>
