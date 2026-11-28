---
title: Kan extensions
kind: api
modules:
  - Mathlib.CategoryTheory.Functor.KanExtension.Basic
  - Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
  - Mathlib.CategoryTheory.Functor.KanExtension.Preserves
explains:
  E2: [CategoryTheory.Functor.LeftExtension, CategoryTheory.Functor.IsLeftKanExtension, CategoryTheory.Functor.leftKanExtension, CategoryTheory.Functor.homEquivOfIsLeftKanExtension, CategoryTheory.Functor.IsRightKanExtension, CategoryTheory.Functor.LeftExtension.IsPointwiseLeftKanExtensionAt, CategoryTheory.Functor.HasPointwiseLeftKanExtensionAt, CategoryTheory.Functor.pointwiseLeftKanExtension, CategoryTheory.Functor.PreservesLeftKanExtension, CategoryTheory.Functor.leftKanExtensionCompIsoOfPreserves]
  E1: auto
families: []
requires: [V24.C02, V24.C04, V24.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Kan extensions

### Overview

Let $L : C \to D$ and $F : C \to H$ be two functors. A left Kan extension of $F$ along $L$ is a functor $F' : D \to H$ with a natural transformation $\alpha : F \to L \gg F'$ that is universal: each natural transformation $F \to L \gg G$ factors in a unique way as $\alpha$ followed by $L$ whiskered with a transformation $F' \to G$. So $F'$ is the best approximation of $F$ from the left by a functor that is defined on $D$. A right Kan extension is the dual notion, with a transformation $L \gg F' \to F$.

Many constructions of the earlier chapters are Kan extensions. A colimit of $F : C \to H$ is a left Kan extension of $F$ along the functor from $C$ to the terminal category. A left adjoint $G$ of a functor $R$ is a right Kan extension of the identity functor along $R$, and the right adjoint $R$ is a left Kan extension of the identity functor along $G$. The left adjoint of the restriction of presheaves along a functor is the left Kan extension along its opposite. The pointwise formula computes a left Kan extension at each object $Y$ of $D$ as a colimit over the comma category of the objects of $C$ over $Y$. This formula connects Kan extensions with the limits of Chapter 4 and the comma categories of Chapter 5.

This section describes the definitions of the library, the uniqueness of a Kan extension, the pointwise Kan extensions, and the functors that preserve Kan extensions. The later sections of this chapter build the functors `lan` and `ran` as adjoints of the restriction, study dense functors, Guitart exact squares and derived functors.

### The library around it

#### Extensions as a comma category

The library defines the category of left extensions of $F$ along $L$ as a comma category. The abbreviation `Functor.LeftExtension L F` is `StructuredArrow F ((whiskeringLeft C D H).obj L)`. An object is a functor $F' : D \to H$, the field `right`, with a natural transformation $F \to L \gg F'$, the field `hom`. A morphism of extensions is a natural transformation $F' \to F''$ that is compatible with the two transformations. The constructor `Functor.LeftExtension.mk F' α` builds an object from the pair. The dual category `Functor.RightExtension L F` is a `CostructuredArrow` and has objects $(F', \beta)$ with $\beta : L \gg F' \to F$.

A left Kan extension is an initial object of this category. The class `Functor.IsLeftKanExtension F' α` says that the extension `LeftExtension.mk F' α` is universal, which is the property `StructuredArrow.IsUniversal` of Chapter 5. The class takes the functor and the transformation as data. So the statement is about a given pair and not about an abstract object. The class `Functor.IsRightKanExtension F' β` is the dual. The abbreviation `Functor.HasLeftKanExtension L F` is `HasInitial (LeftExtension L F)`, and `Functor.HasLeftKanExtension.mk` proves it from one pair with the class.

When the extension exists, `L.leftKanExtension F` is a chosen left Kan extension and `L.leftKanExtensionUnit F : F ⟶ L ⋙ L.leftKanExtension F` is its unit. An instance gives the class `IsLeftKanExtension` for this pair. The right forms are `Functor.rightKanExtension` and `Functor.rightKanExtensionCounit`.

#### The universal property

Let $(F', \alpha)$ be a left Kan extension of $F$ along $L$. For each functor $G : D \to H$, the map that sends $\gamma : F' \to G$ to $\alpha$ followed by $L$ whiskered with $\gamma$ is a bijection. The library states this as the equivalence of types

`Functor.homEquivOfIsLeftKanExtension F' α G : (F' ⟶ G) ≃ (F ⟶ L ⋙ G)`.

The inverse is `Functor.descOfIsLeftKanExtension F' α G β`, and `Functor.descOfIsLeftKanExtension_fac` says that it factors $\beta$. The lemma `Functor.hom_ext_of_isLeftKanExtension` gives the uniqueness: two transformations out of $F'$ are equal when they agree after $\alpha$. Most proofs about a given Kan extension use only these three results.

Uniqueness follows. Two left Kan extensions of the same functor are isomorphic, by `Functor.leftKanExtensionUnique`, and the isomorphism is compatible with the units. The lemma `Functor.isLeftKanExtension_iff_isIso` turns this around: if $(F', \alpha)$ is a left Kan extension and $\varphi : F' \to F''$ is compatible with $\alpha$ and $\alpha'$, then $(F'', \alpha')$ is a left Kan extension if and only if $\varphi$ is an isomorphism. The lemma `Functor.isLeftKanExtension_of_iso` transports the class along an isomorphism of functors. The instances `Functor.isLeftKanExtensionId` and `Functor.isLeftKanExtensionAlongEquivalence` give the extensions along the identity functor and along an equivalence.

The colimit of a Kan extension is the colimit of the original functor. If $(F', \alpha)$ is a left Kan extension of $F$ along $L$, then `Functor.colimitIsoOfIsLeftKanExtension` gives an isomorphism from the colimit of $F'$ to the colimit of $F$. The cocone `Functor.coconeOfIsLeftKanExtension` sends a cocone over $F'$ to a cocone over $F$, and `Functor.isColimitCoconeOfIsLeftKanExtension` says that it sends colimits to colimits.

#### Pointwise Kan extensions

Let $Y$ be an object of $D$. The comma category `CostructuredArrow L Y` has as objects the pairs of an object $X$ of $C$ and a morphism $L(X) \to Y$. An extension $E = (F', \alpha)$ gives a cocone `E.coconeAt Y` over the functor `CostructuredArrow.proj L Y ⋙ F`. Its vertex is $F'(Y)$, and the leg at $(X, g)$ is the component of $\alpha$ at $X$ followed by $F'(g)$.

The extension is a pointwise left Kan extension at $Y$ when this cocone is a colimit. The library writes this as `Functor.LeftExtension.IsPointwiseLeftKanExtensionAt E Y`, which is the type `IsColimit (E.coconeAt Y)`. The extension is pointwise when the property holds at each $Y$, which is `Functor.LeftExtension.IsPointwiseLeftKanExtension`. A pointwise left Kan extension is a left Kan extension, by `Functor.LeftExtension.IsPointwiseLeftKanExtension.isLeftKanExtension`. The converse is false in general.

The existence of the colimits gives the extension. The abbreviation `Functor.HasPointwiseLeftKanExtensionAt L F Y` is `HasColimit (CostructuredArrow.proj L Y ⋙ F)`, and `Functor.HasPointwiseLeftKanExtension L F` asks for it at each $Y$. Then `Functor.pointwiseLeftKanExtension L F` is the functor $Y \mapsto \mathrm{colim}(\mathrm{CostructuredArrow}\ L\ Y \to C \to H)$. Its unit is `Functor.pointwiseLeftKanExtensionUnit`, and `Functor.pointwiseLeftKanExtensionIsPointwiseLeftKanExtension` proves that it is pointwise. An instance derives `HasLeftKanExtension` from `HasPointwiseLeftKanExtension`. So a functor from a small category into a cocomplete category has a left Kan extension along each functor.

When the pointwise extension exists, each left Kan extension is pointwise: `Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension` states this. The isomorphism `Functor.LeftExtension.IsPointwiseLeftKanExtensionAt.isoColimit` computes the value at $Y$ as the colimit. For a fully faithful $L$, the comma category over $L(X)$ has a terminal object, so the pointwise extension satisfies $F'(L(X)) \cong F(X)$ and the unit is an isomorphism.

#### Preservation of Kan extensions

Let $G : H \to B$ be a functor. The class `Functor.PreservesLeftKanExtension G F L` says that $G$ sends each left Kan extension $(F', \alpha)$ of $F$ along $L$ to a left Kan extension $(F' \gg G, \alpha G)$ of $F \gg G$. The constructor `Functor.PreservesLeftKanExtension.mk'` checks the condition on one Kan extension. The instance `Functor.hasLeftKanExtension_of_preserves` gives the extension of $F \gg G$, and

`Functor.leftKanExtensionCompIsoOfPreserves G F L : L.leftKanExtension F ⋙ G ≅ L.leftKanExtension (F ⋙ G)`

compares the two chosen extensions. The class `Functor.PreservesPointwiseLeftKanExtensionAt G F L Y` is the pointwise form, and the instance `Functor.preservesPointwiseLeftKanExtensionAtOfPreservesColimit` derives it from the preservation of the colimit over `CostructuredArrow L Y`. So a functor that preserves colimits preserves pointwise left Kan extensions. The dual classes are `Functor.PreservesRightKanExtension` and `Functor.PreservesPointwiseRightKanExtensionAt`.

| Lean name | Statement |
|---|---|
| `Functor.leftKanExtensionUnique` | two left Kan extensions of $F$ along $L$ are isomorphic |
| `Functor.isLeftKanExtension_iff_isIso` | a comparison of extensions gives a Kan extension if and only if it is an isomorphism |
| `Functor.colimitIsoOfIsLeftKanExtension` | the colimit of a left Kan extension of $F$ is the colimit of $F$ |
| `Functor.pointwiseLeftKanExtension` | the left Kan extension given by colimits over comma categories |
| `Functor.lanCompIsoOfPreserves` | the functor `lan` commutes with a functor that preserves the extensions |

#### Common errors

1. The transformation of a left Kan extension goes from $F$ to $L \gg F'$, and the one of a right Kan extension goes from $L \gg F'$ to $F$. The class `IsLeftKanExtension F' α` needs `α : F ⟶ L ⋙ F'`, and the composite `F' ⋙ L` has the wrong order.
2. `IsLeftKanExtension` does not imply `Functor.LeftExtension.IsPointwiseLeftKanExtension`. Use `isPointwiseLeftKanExtensionOfIsLeftKanExtension`, which needs `HasPointwiseLeftKanExtension L F` as a hypothesis.
3. The pointwise colimit at $Y$ is over `CostructuredArrow L Y`, the objects of $C$ with a morphism $L(X) \to Y$. The right Kan extension uses `StructuredArrow Y L` and a limit. Exchanging the two comma categories gives a type error in `Functor.LeftExtension.coconeAt`.

### Exercises

1. (A) Show that a colimit of $F : C \to H$ is the same as a left Kan extension of $F$ along the functor from $C$ to the terminal category.
2. (A) Let $(F', \alpha)$ and $(F'', \alpha')$ be two left Kan extensions of $F$ along $L$. Prove from the universal property that $F'$ and $F''$ are isomorphic.
3. (B) Let $L$ be fully faithful and let $F'$ be the pointwise left Kan extension of $F$ along $L$. Show that the unit $F \to L \gg F'$ is an isomorphism.
4. (B) Let $G \dashv R$ be an adjunction with $G : D \to C$. Show that $R$ with the unit $1_D \to G \gg R$ is a left Kan extension of the identity functor of $D$ along $G$.
5. (B) Let $C$ be the discrete category on a set $S$, let $D$ be the discrete category on a set $T$, and let $L$ come from a map $f : S \to T$. Compute the pointwise left Kan extension of $F : C \to \mathrm{Type}$ along $L$.
6. (C) Show that a functor $G$ that preserves colimits sends a pointwise left Kan extension to a pointwise left Kan extension, and give an example of a functor that does not preserve a left Kan extension.

### Reference

<?reference?>
