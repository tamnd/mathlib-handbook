---
title: Two-squares and Guitart exact squares
kind: api
modules:
  - Mathlib.CategoryTheory.Functor.TwoSquare
  - Mathlib.CategoryTheory.GuitartExact.Basic
  - Mathlib.CategoryTheory.GuitartExact.HorizontalComposition
  - Mathlib.CategoryTheory.GuitartExact.KanExtension
  - Mathlib.CategoryTheory.GuitartExact.Opposite
  - Mathlib.CategoryTheory.GuitartExact.Over
  - Mathlib.CategoryTheory.GuitartExact.Prod
  - Mathlib.CategoryTheory.GuitartExact.Quotient
  - Mathlib.CategoryTheory.GuitartExact.VerticalComposition
explains:
  E2: [CategoryTheory.TwoSquare, CategoryTheory.TwoSquare.hComp, CategoryTheory.TwoSquare.vComp, CategoryTheory.TwoSquare.GuitartExact, CategoryTheory.TwoSquare.costructuredArrowRightwards, CategoryTheory.TwoSquare.guitartExact_iff_final, CategoryTheory.TwoSquare.guitartExact_iff_initial, CategoryTheory.TwoSquare.lanBaseChange, CategoryTheory.TwoSquare.guitartExact_op_iff, CategoryTheory.TwoSquare.overPost]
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

## Two-squares and Guitart exact squares

### Overview

Consider four functors $T : C_1 \to C_2$, $L : C_1 \to C_3$, $R : C_2 \to C_4$ and $B : C_3 \to C_4$ that form a square, with $T$ on top, $L$ on the left, $R$ on the right and $B$ at the bottom. The square often does not commute, but it carries a natural transformation $w : T \gg R \to L \gg B$. Such a square with its transformation is a two-square. The mates of Chapter 5 already use two-squares: an adjunction turns a square of one form into a square of the other form. This section describes the library type for two-squares, their horizontal and vertical composition, and the exact squares of Guitart.

A two-square is Guitart exact when it is compatible with Kan extensions in the strongest sense. For each functor $F : C_2 \to D$, the square gives a comparison morphism from $\mathrm{Lan}_L(T \gg F)$ to $B \gg \mathrm{Lan}_R F$, and the square is exact when these comparisons are isomorphisms, in a pointwise sense. An equivalent condition is combinatorial: certain categories of factorizations must be connected. The library takes this criterion as the definition and proves the consequences for pointwise Kan extensions. Exact squares are a tool to compute Kan extensions and derived functors: a comma square and a square of equivalences are exact, and exactness is stable under composition and opposites.

### The library around it

#### Two-squares

Let `T : C₁ ⥤ C₂`, `L : C₁ ⥤ C₃`, `R : C₂ ⥤ C₄` and `B : C₃ ⥤ C₄`. The abbreviation `TwoSquare T L R B` is the type `T ⋙ R ⟶ L ⋙ B` of natural transformations. The letters name the top, left, right and bottom sides of the square. The constructor `TwoSquare.mk` makes the type explicit. The squares `TwoSquare.hId L` and `TwoSquare.vId T` have identity functors on two opposite sides, with the scoped notations `𝟙ₕ` and `𝟙ᵥ`.

Two squares compose side by side and one above the other. If `w : TwoSquare T L R B` and `w' : TwoSquare T' R R' B'` share the side `R`, then `TwoSquare.hComp w w'`, written `w ≫ₕ w'`, is a square with top `T ⋙ T'`, left `L`, right `R'` and bottom `B ⋙ B'`. If `w' : TwoSquare B L' R'' B''` sits below `w`, then `TwoSquare.vComp w w'`, written `w ≫ᵥ w'`, has left side `L ⋙ L'` and right side `R ⋙ R''`. The lemma `TwoSquare.hCompVCompHComp` is the interchange law for a grid of four squares. The definitions `TwoSquare.whiskerTop`, `TwoSquare.whiskerBottom`, `TwoSquare.whiskerHorizontal` and `TwoSquare.whiskerVertical` change the sides by natural transformations. The forms `TwoSquare.hComp'` and `TwoSquare.vComp'` take isomorphisms that identify the composite sides with given functors.

#### Exactness

For `g : R.obj X₂ ⟶ B.obj X₃`, the category `w.StructuredArrowRightwards g` has as objects the factorizations of $g$ through the square: an object $X_1$ of $C_1$, a morphism $a : X_2 \to T(X_1)$ and a morphism $b : L(X_1) \to X_3$, such that $R(a)$, then $w$ at $X_1$, then $B(b)$ is $g$. The class `TwoSquare.GuitartExact w` asks that each of these categories is connected. The lemma `TwoSquare.guitartExact_iff_isConnected_downwards` gives the same condition with the categories `w.CostructuredArrowDownwards g`.

Two other forms of the condition use final and initial functors from Chapter 5. For an object $X_3$, the functor

`w.costructuredArrowRightwards X₃ : CostructuredArrow L X₃ ⥤ CostructuredArrow R (B.obj X₃)`

sends an object $X_1$ with a morphism $f : L(X_1) \to X_3$ to the object $T(X_1)$ with the morphism $R(T(X_1)) \to B(L(X_1)) \to B(X_3)$, the component of $w$ at $X_1$ followed by $B(f)$. The lemma `TwoSquare.guitartExact_iff_final` says that $w$ is exact if and only if this functor is final for each $X_3$. The comma categories of this functor at $(X_2, g)$ are the categories `StructuredArrowRightwards g`, so the lemma is the definition of finality of Chapter 5 in this case. Dually, `TwoSquare.guitartExact_iff_initial` uses the functors `w.structuredArrowDownwards X₂ : StructuredArrow X₂ T ⥤ StructuredArrow (R.obj X₂) B`. Instances give finality and initiality from the class.

#### Exactness and Kan extensions

The module `Mathlib.CategoryTheory.GuitartExact.KanExtension` is the reason for the definition. A left extension $E$ of $F$ along $R$ gives a left extension `E.compTwoSquare w` of $T \gg F$ along $L$, by restriction along $B$ and composition with $w$. The cocone of this extension at $X_3$ is the cocone of $E$ at $B(X_3)$ restricted along `costructuredArrowRightwards X₃`. A final functor does not change colimits, so the two cocones are colimits together. This gives:

1. `Functor.LeftExtension.isPointwiseLeftKanExtensionAtCompTwoSquareEquiv`: when the functor is final at $X_3$, $E$ is pointwise at $B(X_3)$ if and only if `E.compTwoSquare w` is pointwise at $X_3$.
2. `Functor.LeftExtension.isPointwiseLeftKanExtensionEquivOfGuitartExact`: for an exact $w$ and an essentially surjective $B$, the extension $E$ is pointwise if and only if `E.compTwoSquare w` is pointwise.
3. `TwoSquare.hasPointwiseLeftKanExtensionAt_iff`: the pointwise extension of $T \gg F$ along $L$ exists at $X_3$ if and only if the pointwise extension of $F$ along $R$ exists at $B(X_3)$.

For the functors `lan` of the previous section, `TwoSquare.lanBaseChange w` is a natural transformation from `(whiskeringLeft C₁ C₂ D).obj T ⋙ L.lan` to `R.lan ⋙ (whiskeringLeft C₃ C₄ D).obj B`. Its component at $F$ is the comparison $\mathrm{Lan}_L(T \gg F) \to B \gg \mathrm{Lan}_R F$. An instance says that it is an isomorphism when $w$ is exact and the pointwise extensions exist. The dual is `TwoSquare.ranBaseChange`, with the right forms of the results above.

#### Stability of exact squares

Exactness is stable under the operations on squares.

| Lean name | Statement |
|---|---|
| `TwoSquare.GuitartExact.hComp` | the horizontal composite of exact squares is exact |
| `TwoSquare.GuitartExact.vComp` | the vertical composite of exact squares is exact |
| `TwoSquare.GuitartExact.hComp_iff_of_essSurj` | if $w$ is exact and its bottom side is essentially surjective, then $w \gg_h w'$ is exact if and only if $w'$ is exact |
| `TwoSquare.GuitartExact.whiskerHorizontal_iff` | exactness does not change when the top and bottom sides are replaced by isomorphic functors |
| `TwoSquare.guitartExact_of_isEquivalence_of_isIso` | a square with two parallel equivalences and an invertible transformation is exact |
| `TwoSquare.guitartExact_op_iff` | $w$ is exact if and only if its opposite `w.op` is exact |
| `TwoSquare.GuitartExact.prod` | the product of two exact squares is exact |

The opposite `w.op` is a square between the opposite categories, with the sides in a new order and the transformation reversed. The library proves many results for one direction and deduces the other one with `TwoSquare.guitartExact_op_iff`. The identity squares `𝟙ₕ` and `𝟙ᵥ` are exact by the instances `TwoSquare.guitartExact_id` and `TwoSquare.guitartExact_id'`. For the product, `TwoSquare.prod w w'` is the square of the product functors, and the category of factorizations of a pair of morphisms is the product of the two categories of factorizations, by `TwoSquare.StructuredArrowRightwards.prodEquivalence`. A product of connected categories is connected.

#### Examples

Let $F : C \to D$ and let $X$ be an object of $C$. The square `TwoSquare.overPost F X` has the functor `Over.post F : Over X ⥤ Over (F.obj X)` on top, the forgetful functors on the sides and $F$ at the bottom, with the identity transformation. An instance says that it is exact when $C$ has the binary products with $X$ and $F$ preserves them.

The module `Mathlib.CategoryTheory.GuitartExact.Quotient` treats squares in which $L$ and $B$ are quotient functors, as for homotopy categories. The lemmas `TwoSquare.GuitartExact.quotient_of_nonempty_rightHomotopy` and `TwoSquare.GuitartExact.quotient_of_nonempty_leftHomotopy` derive exactness from the condition that two morphisms with the same image in the quotient are related by a homotopy. These squares appear in the study of derived functors in Volume 25.

#### Common errors

1. The transformation of `TwoSquare T L R B` goes from `T ⋙ R` to `L ⋙ B`. The order of the arguments is top, left, right, bottom, and not the order of the paths through the square.
2. In `w ≫ₕ w'` the right side of `w` must be the left side of `w'` as the same functor. When the two sides are only isomorphic, use `TwoSquare.hComp'` or first whisker the square.
3. `TwoSquare.lanBaseChange` is an isomorphism only under the class `GuitartExact w` and the existence of the pointwise left Kan extensions. Exactness alone does not give the extensions.

### Exercises

1. (A) Show that a commutative square of functors with an identity transformation in which $T$ and $B$ are identity functors and $L = R$ is Guitart exact.
2. (A) Write the categories `StructuredArrowRightwards g` for a square of functors between discrete categories, and deduce when such a square is exact.
3. (B) Prove that a square with two parallel equivalences and an invertible transformation is exact, from the definition by connected categories.
4. (B) Let $w$ be exact. Show that the comparison $\mathrm{Lan}_L(T \gg F) \to B \gg \mathrm{Lan}_R F$ is an isomorphism at each object when the pointwise extensions exist.
5. (B) Show that the comma square of two functors $L : C_3 \to C_4$ and $R : C_2 \to C_4$, with the comma category in the top left corner, is exact.
6. (C) Prove that the product of two exact squares is exact. Use that a product of two connected categories is connected.

### Reference

<?reference?>
