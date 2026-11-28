---
title: Derived functors as Kan extensions
kind: api
modules:
  - Mathlib.CategoryTheory.Functor.Derived.RightDerived
  - Mathlib.CategoryTheory.Functor.Derived.LeftDerived
  - Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
  - Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
  - Mathlib.CategoryTheory.Functor.Derived.LeftDerivedTwo
  - Mathlib.CategoryTheory.Functor.Derived.Adjunction
  - Mathlib.CategoryTheory.Functor.Derived.RightDerivedComposition
  - Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
  - Mathlib.CategoryTheory.Functor.Derived.RightDerivedCompositionCommShift
  - Mathlib.CategoryTheory.Functor.Derived.RightDerivedTriangulated
  - Mathlib.CategoryTheory.Functor.Derived.LeftDerivedTriangulated
explains:
  E2: [CategoryTheory.Functor.IsRightDerivedFunctor, CategoryTheory.Functor.HasRightDerivedFunctor, CategoryTheory.Functor.totalRightDerived, CategoryTheory.Functor.rightDerivedDesc, CategoryTheory.Functor.isRightDerivedFunctor_iff_isLeftKanExtension, CategoryTheory.Functor.IsLeftDerivedFunctor, CategoryTheory.Functor.HasPointwiseRightDerivedFunctorAt, CategoryTheory.Functor.leftDerived₂, CategoryTheory.Adjunction.derived, CategoryTheory.Functor.natTransOfIsRightDerivedFunctorComp]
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

## Derived functors as Kan extensions

### Overview

Let $W$ be a class of morphisms of a category $C$, and let $L : C \to D$ be a localization functor for $W$: it sends the morphisms of $W$ to isomorphisms, and it is universal with this property. The homotopy category of a model category and the derived category of an abelian category are localizations of this kind. A functor $F : C \to H$ that does not send the morphisms of $W$ to isomorphisms does not factor through $L$. The best approximation of $F$ by a functor on $D$ is a Kan extension of $F$ along $L$. The library defines a right derived functor of $F$ as a left Kan extension along $L$, and a left derived functor as a right Kan extension.

This section describes this abstract theory of derived functors. It covers the universal property, the existence of derived functors from pointwise Kan extensions, derived functors in two variables, the adjunction between derived functors, the comparison for a composition, and the compatibility with shifts and triangulations. Localization functors are the subject of Volume 25, and this section uses only their universal property and the class `Functor.IsLocalization`. The derived functors of homological algebra, built from resolutions, are the subject of Volume 26. They have the names `Functor.rightDerived` and `Functor.leftDerived` and are different declarations.

### The library around it

#### Right and left derived functors

Let `F : C ⥤ H`, `L : C ⥤ D` with `[L.IsLocalization W]`, `RF : D ⥤ H` and `α : F ⟶ L ⋙ RF`. The class `Functor.IsRightDerivedFunctor RF α W` says that $(RF, \alpha)$ is a left Kan extension of $F$ along $L$. The lemma `Functor.isRightDerivedFunctor_iff_isLeftKanExtension` states this. The class mentions $W$ and not only $L$ because the property does not depend on the choice of the localization functor: `Functor.isRightDerivedFunctor_iff_of_iso` passes it along an isomorphism of localization functors.

The universal property is that of Section 1 in new names. For $G : D \to H$ and $\beta : F \to L \gg G$, `Functor.rightDerivedDesc RF α W G β : RF ⟶ G` is the unique transformation that factors $\beta$. The lemma `Functor.rightDerived_fac` gives the factorization and `Functor.rightDerived_ext` the uniqueness. A transformation $\tau : F \to F'$ between two functors with right derived functors gives `Functor.rightDerivedNatTrans`, which respects identities and composition, and `Functor.rightDerivedNatIso` is the form for isomorphisms. The lemma `Functor.isRightDerivedFunctor_iff_isIso_rightDerivedDesc` says that a second pair $(G, \beta)$ is a right derived functor if and only if the comparison is an isomorphism.

The class `Functor.HasRightDerivedFunctor F W` asks that $F$ has a left Kan extension along the localization functor `W.Q`. Then `F.totalRightDerived L W : D ⥤ H` is a chosen right derived functor, with the unit `Functor.totalRightDerivedUnit`, for any localization functor $L$. The left forms are dual: `Functor.IsLeftDerivedFunctor LF α W` with `α : L ⋙ LF ⟶ F` is a right Kan extension, with `Functor.leftDerivedLift`, `Functor.HasLeftDerivedFunctor`, `Functor.totalLeftDerived` and `Functor.totalLeftDerivedCounit`.

An instance says that a left adjoint $G : H \to H'$ preserves right derived functors: $RF \gg G$ is a right derived functor of $F \gg G$. This is the result `Adjunction.preservesLeftKanExtension` of Section 2 for derived functors.

#### Pointwise derived functors

The class `Functor.HasPointwiseRightDerivedFunctorAt F W X` asks that the pointwise left Kan extension of $F$ along `W.Q` exists at the image of $X$. The lemma `Functor.hasPointwiseRightDerivedFunctorAt_iff` replaces `W.Q` by any localization functor. The abbreviation `Functor.HasPointwiseRightDerivedFunctor F W` asks for it at each object of $C$. A localization functor is essentially surjective, so this is enough. The lemma `Functor.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor` gives the derived functor, and `Functor.isPointwiseLeftKanExtensionOfHasPointwiseRightDerivedFunctor` says that each right derived functor is then pointwise.

When $F$ sends the morphisms of $W$ to isomorphisms, $F$ is its own derived functor. The lemma `Functor.hasPointwiseRightDerivedFunctor_of_inverts` gives the pointwise derived functor, and `Functor.isRightDerivedFunctor_of_inverts` says that a functor $F'$ with an isomorphism $L \gg F' \cong F$ is a right derived functor. The lemma `Functor.isIso_of_isRightDerivedFunctor_of_inverts` says that the unit is then an isomorphism. The modules for left derived functors have the dual names, such as `Functor.HasPointwiseLeftDerivedFunctorAt` and `Functor.hasLeftDerivedFunctor_of_hasPointwiseLeftDerivedFunctor`.

#### Derived functors in two variables

Let `F : C₁ ⥤ C₂ ⥤ H` be a bifunctor, with localizations $L_1$ for $W_1$ and $L_2$ for $W_2$. The library reduces the two-variable case to the one-variable case with the uncurrying of Chapter 2. The property `Functor.HasLeftDerivedFunctor₂ F W₁ W₂` is `HasLeftDerivedFunctor` for the uncurried functor on $C_1 \times C_2$ and the class `W₁.prod W₂`. The property `Functor.IsLeftDerivedFunctor₂` is defined in the same way. The functor `Functor.leftDerived₂ F L₁ L₂ W₁ W₂ : D₁ ⥤ D₂ ⥤ H` is the curried form of the total left derived functor, with the counit `Functor.leftDerivedCounit₂`. The universal property is `Functor.leftDerived₂Lift` with `Functor.leftDerived₂_fac` and `Functor.leftDerived₂_ext`. These definitions need that $W_1$ and $W_2$ contain the identities. The derived tensor product of complexes is an example.

#### The derived adjunction

Let `adj : G ⊣ F` with `G : C₁ ⥤ C₂`, and let $G'$ be a left derived functor of $G \gg L_2$ and $F'$ a right derived functor of $F \gg L_1$. The derived functors need not be adjoint in general. The definition `Adjunction.derived` gives the adjunction $G' \dashv F'$ under the condition that the derived functors are absolute in a weak sense: $G' \gg F'$ must be a left derived functor of $G \gg L_2 \gg F'$, and $F' \gg G'$ a right derived functor of $F \gg L_1 \gg G'$. The unit and the counit are `Adjunction.derivedη` and `Adjunction.derivedε`. They come from the universal properties of the two derived functors. This statement contains the adjunction of derived functors of a Quillen adjunction.

#### Composition, shifts and triangulated functors

Let $F_{12} : C_1 \to C_2$ and $F_{23} : C_2 \to C_3$, with localizations $L_1, L_2, L_3$, and let $RF_{12}$, $RF_{23}$ and $RF_{13}$ be functors with transformations, where $RF_{13}$ is a right derived functor of the composite. The transformation `Functor.natTransOfIsRightDerivedFunctorComp : RF₁₃ ⟶ RF₁₂ ⋙ RF₂₃` compares the derived functor of the composite with the composite of the derived functors. It comes from `rightDerivedDesc`. It is not an isomorphism in general, and the conditions for an isomorphism are part of the theory of derived functors in Volume 25.

The module `Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift` treats shifts. If $F$ and $L$ commute with the shift functors of a monoid $A$, and $\alpha$ is compatible with the shifts, then `Functor.IsRightDerivedFunctor.commShift` makes the right derived functor commute with the shifts. The comparison for a composition is then compatible with the shifts, by an instance in `Mathlib.CategoryTheory.Functor.Derived.RightDerivedCompositionCommShift`. For pretriangulated categories, `Functor.isTriangulated_of_leftExtension` says that a functor $F'$ with $\alpha : F \to L \gg F'$ compatible with the shifts is triangulated when each morphism of $D$ comes from a distinguished triangle of $C$ on which $\alpha$ is an isomorphism. The lemma `Functor.isTriangulated_of_rightExtension` is the form for left derived functors. Volume 25 defines shifts and triangulated categories.

| Lean name | Statement |
|---|---|
| `Functor.rightDerivedNatTrans` | a morphism of functors gives a morphism of their right derived functors |
| `Functor.totalLeftDerived` | a chosen left derived functor |
| `Functor.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor` | pointwise derived functors give the derived functor |
| `Functor.isRightDerivedFunctor_of_inverts` | a functor that inverts $W$ is its own derived functor |
| `Adjunction.derivedη` | the unit of the derived adjunction |

#### Common errors

1. A right derived functor is a left Kan extension, and a left derived functor is a right Kan extension. The class `IsRightDerivedFunctor RF α W` needs `α : F ⟶ L ⋙ RF`, as for `IsLeftKanExtension`.
2. `Functor.rightDerived` and `Functor.leftDerived` are the derived functors of additive functors between abelian categories, defined by resolutions. The derived functors of this section are `totalRightDerived` and `totalLeftDerived`.
3. `HasRightDerivedFunctor F W` is stated with the localization `W.Q`. To use another localization functor $L$, rewrite with `Functor.hasRightDerivedFunctor_iff`, which needs the instance `L.IsLocalization W`.

### Exercises

1. (A) Let $F$ send each morphism of $W$ to an isomorphism. Show that the functor $D \to H$ that $F$ induces is a right derived functor of $F$ with an invertible unit.
2. (A) Show that two right derived functors of the same functor $F$ are isomorphic, by an isomorphism that is compatible with the units.
3. (B) Let $W$ be the class of all isomorphisms of $C$, and let $L$ be the identity functor. Compute the right and the left derived functors of a functor $F : C \to H$.
4. (B) Let $G : H \to H'$ be a left adjoint. Prove that $RF \gg G$ is a right derived functor of $F \gg G$ when $RF$ is a right derived functor of $F$.
5. (B) Let $L$ and $L'$ be two localization functors for $W$ with an equivalence $E$ such that $L \gg E \cong L'$. Show that a right derived functor of $F$ along $L$ gives a right derived functor of $F$ along $L'$.
6. (C) State the condition of `Adjunction.derived` for the localization of a category at its isomorphisms, and show that the derived adjunction is the original adjunction in that case.

### Reference

<?reference?>
