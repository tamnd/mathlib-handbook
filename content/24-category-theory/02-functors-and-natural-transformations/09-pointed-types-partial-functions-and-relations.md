---
title: Pointed types, partial functions and relations
kind: api
modules:
  - Mathlib.CategoryTheory.Category.Pointed
  - Mathlib.CategoryTheory.Category.Bipointed
  - Mathlib.CategoryTheory.Category.TwoP
  - Mathlib.CategoryTheory.Category.PartialFun
  - Mathlib.CategoryTheory.Category.RelCat
explains:
  E2: [Pointed, typeToPointed, Bipointed, Bipointed.swapEquiv, TwoP, PartialFun, partialFunEquivPointed, CategoryTheory.RelCat, CategoryTheory.RelCat.opEquivalence, CategoryTheory.RelCat.rel_iso_iff]
  E1: auto
families: []
requires: [V24.C01]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Pointed types, partial functions and relations

### Overview

This section is the API of five small categories built from types. Their objects are types with some extra points, and their morphisms are functions that keep the points, partial functions or relations. They give clear examples of the notions of this chapter: functors that add or forget points, an equivalence of categories between two categories that look different, and a category that is equivalent to its own opposite.

The five categories are:

| Lean name | Objects | Morphisms |
|---|---|---|
| `Pointed` | types with a point | functions that keep the point |
| `Bipointed` | types with two points, maybe equal | functions that keep both points |
| `TwoP` | types with two distinct points | functions that keep both points |
| `PartialFun` | types | partial functions |
| `RelCat` | types | relations |

Some of these names are at the top level, and others are in the namespace `CategoryTheory`: `Pointed`, `Bipointed`, `TwoP` and `PartialFun` are top-level names, and `RelCat` is `CategoryTheory.RelCat`.

### The library around it

#### Pointed types

An object `X : Pointed` is a type `X.X` with a point `X.point`, and `Pointed.of x` makes a pointed type from an element. A morphism `f : X ⟶ Y` is a structure `Pointed.Hom` with a function `f.toFun` and the condition `f.map_point`, which says that the point goes to the point. The lemma `Pointed.Hom.ext` says that two morphisms are equal when their functions are equal, and `Pointed.Iso.mk` builds an isomorphism from an equivalence of types that keeps the point. The instance `Pointed.hasForget` makes `Pointed` a concrete category.

The functor `typeToPointed : Type u ⥤ Pointed` sends a type $\alpha$ to `Option α`, with the new point `none`. It is the free pointed type: a function from $\alpha$ to a pointed type $Y$ extends in a unique way to a point-preserving map from `Option α`. The adjunction is `typeToPointedForgetAdjunction`, with the forgetful functor `forget Pointed` as right adjoint; adjunctions are the subject of Chapter 5.

#### Bipointed and two-pointed types

An object of `Bipointed` is a type with an ordered pair of points, `X.toProd`, and a morphism keeps the first and the second point, `Bipointed.Hom.map_fst` and `Bipointed.Hom.map_snd`. The two points can be equal. The functor `Bipointed.swap` swaps the two points, and since swapping twice is the identity, it is an equivalence of `Bipointed` with itself, `Bipointed.swapEquiv`. The functors `bipointedToPointedFst` and `bipointedToPointedSnd` forget one of the two points, and `pointedToBipointed` uses the point twice. The functor `pointedToBipointedFst` adds a new second point `none` to `Option X`, and it is left adjoint to `bipointedToPointedFst`, `pointedToBipointedFstBipointedToPointedFstAdjunction`.

An object of `TwoP` is a type with a `TwoPointing`, a pair of distinct points. The category `TwoP` is a full subcategory of `Bipointed`, through the functor `forget₂ TwoP Bipointed`. As for bipointed types there is a swap, `TwoP.swapEquiv`, and a functor `pointedToTwoPFst` that adds a second point. The new point `none` is different from each element `some x`, so the two points are distinct, and the result is a two-pointed type. The adjunction `pointedToTwoPFstForgetCompBipointedToPointedFstAdjunction` makes it left adjoint to the functor that forgets the second point.

#### Partial functions

The category `PartialFun` has types as objects and partial functions `α →. β` as morphisms. The functor `typeToPartialFun` sees each total function as a partial function, and it is faithful.

**Proposition.** The category `PartialFun` is equivalent to the category `Pointed`.

*Proof sketch.* The functor `pointedToPartialFun` sends a pointed type $X$ to the subtype of elements different from the point, and a point-preserving map $f$ to the partial function that is defined at $x$ when $f(x)$ is not the point. In the other direction, `partialFunToPointed` sends a type $\alpha$ to `Option α` with the point `none`, and a partial function $g$ to the total map that sends `some a` to `some (g a)` when $g$ is defined at $a$ and to `none` otherwise. Removing a point from `Option α` gives a type isomorphic to $\alpha$, and adding a point to the complement of the point of $X$ gives a type isomorphic to $X$. These isomorphisms are natural. $\square$

The equivalence is `partialFunEquivPointed`. The functor `partialFunToPointed` is noncomputable, because it must decide if a partial function is defined at a point. The isomorphism `typeToPartialFunIsoPartialFunToPointed` says that the composite of `typeToPartialFun` and `partialFunToPointed` is the free functor `typeToPointed`.

#### Relations

The category `RelCat` has types as objects and relations as morphisms. A morphism $X \to Y$ is a structure with a relation `r.rel : SetRel X Y`, built by `RelCat.Hom.ofRel`, and the composite of $r$ and $s$ relates $x$ to $z$ when some $y$ has $x \mathrel{r} y$ and $y \mathrel{s} z$, `RelCat.Hom.rel_comp`. The functor `RelCat.graphFunctor : Type u ⥤ RelCat` sends a function to its graph. It is faithful and essentially surjective, but not full.

**Proposition.** A relation $r : X \to Y$ is an isomorphism in `RelCat` exactly when it is the graph of a bijection.

*Proof.* The graph of a bijection has the graph of the inverse bijection as inverse. Conversely, let $r$ have an inverse $s$, so that $r$ followed by $s$ is the identity relation of $X$ and $s$ followed by $r$ is the identity relation of $Y$. Let $x \in X$. The first identity gives an element $y_0$ with $x \mathrel{r} y_0$ and $y_0 \mathrel{s} x$. If $x \mathrel{r} y$, then $y_0 \mathrel{s} x \mathrel{r} y$, so the second identity gives $y = y_0$. So $r$ is the graph of a function $f$. By the same argument $s$ is the graph of a function $g$, and the two identities say that $g \circ f$ and $f \circ g$ are identities. $\square$

This is `RelCat.rel_iso_iff`. The converse of a relation goes in the other direction, and this gives the functor `RelCat.opFunctor : RelCat ⥤ RelCatᵒᵖ`. Taking the converse twice gives the same relation, so `RelCat.opEquivalence` is an equivalence of `RelCat` with its opposite. So `RelCat` is self-dual. A relation and its converse carry the same information, so each statement about relations has a dual statement with the converse relations.

#### Common errors

1. A morphism of `Pointed` is not a function. Use `f.toFun` for the function and `Pointed.Hom.ext` to prove that two morphisms are equal.
2. `Bipointed` and `TwoP` are different categories. In `Bipointed` the two points can be equal, and only `TwoP` asks that they are distinct.
3. `RelCat.graphFunctor` is not full: a relation between two types need not be the graph of a function. Only the isomorphisms of `RelCat` are graphs, by `RelCat.rel_iso_iff`.

### Exercises

1. (A) Show that the one-point type is a zero object of `Pointed`: it is initial and terminal.
2. (A) Show that `Bipointed.swap` composed with itself is the identity functor, and use this to give `Bipointed.swapEquiv`.
3. (B) Describe the product and the coproduct of two pointed types, and show that the coproduct is the wedge sum, the disjoint union with the two points identified.
4. (B) Compute the composite of two partial functions in `PartialFun` and check that `pointedToPartialFun` keeps composition.
5. (B) Show that the empty type is a zero object of `RelCat`, and that the disjoint union of two types is both a product and a coproduct in `RelCat`.
6. (C) Show that `RelCat.graphFunctor` is faithful and essentially surjective, and give a relation that is not the graph of a function.

### Reference

<?reference?>
