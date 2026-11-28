---
title: Finite limits and exact functors
kind: api
modules:
  - Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
  - Mathlib.CategoryTheory.Limits.Preserves.Finite
  - Mathlib.CategoryTheory.Limits.Preserves.Creates.Finite
  - Mathlib.CategoryTheory.Limits.Preserves.Creates.Pullbacks
  - Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
  - Mathlib.CategoryTheory.Limits.ExactFunctor
  - Mathlib.CategoryTheory.Limits.Preserves.Filtered
  - Mathlib.CategoryTheory.Limits.HasExactLimitsOfShape
explains:
  E2: [CategoryTheory.Limits.HasFiniteLimits, CategoryTheory.Limits.HasFiniteWidePullbacks, CategoryTheory.Limits.PreservesFiniteLimits, CategoryTheory.Limits.CreatesFiniteLimits, CategoryTheory.Limits.PreservesPullback.iso, CategoryTheory.LeftExactFunctor, CategoryTheory.Limits.PreservesFilteredColimits, CategoryTheory.HasExactColimitsOfShape]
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

## Finite limits and exact functors

### Overview

A finite limit is a limit of a diagram on a finite category: a category with finitely many objects, finitely many morphisms, and decidable equality of morphisms. This is the class `FinCategory`. Finite limits are the limits that most constructions need: a terminal object, binary products, equalizers and pullbacks. A functor that preserves them is *left exact*, and a functor that preserves finite colimits is *right exact*.

This section explains the classes `HasFiniteLimits` and `HasFiniteWidePullbacks`, the classes of functors `PreservesFiniteLimits`, `ReflectsFiniteLimits` and `CreatesFiniteLimits`, the categories of left exact and right exact functors `C ⥤ₗ D` and `C ⥤ᵣ D`, and the API for pullbacks that a functor preserves. It ends with filtered colimits that a functor preserves, and with the class `HasExactColimitsOfShape`, which says that a colimit functor is left exact.

### The library around it

#### Finite limits

The class `HasFiniteLimits C` has one field, `HasFiniteLimits.out`: for each `J : Type` with `SmallCategory J` and `FinCategory J`, the category $C$ has limits of shape $J$. The shapes are in `Type`, the lowest universe, so that the class does not depend on a universe parameter. The theorem `hasFiniteLimits_of_hasFiniteLimits_of_size` gives the limits for finite shapes in any universe. The instance `hasFiniteLimits_of_hasLimits` gives finite limits from all small limits, and `hasLimitsOfShape_of_hasFiniteLimits` makes type class search find the limits of each finite shape.

The module also proves that the shapes of the earlier sections are finite. The instances `fintypeWalkingPair` and `fintypeWalkingParallelPair` and the instances for `WidePullbackShape J` with finite $J$ make products of two objects, equalizers and finite wide pullbacks finite limits. The class `HasFiniteWidePullbacks C` asks for wide pullbacks over each finite type, and a category with finite limits has them. The dual is `hasFiniteWidePushouts_of_has_finite_limits`, which, despite its name, takes finite colimits as input.

The converse direction, from simple shapes to all finite limits, is in Section 2: `hasFiniteLimits_of_hasTerminal_and_pullbacks`. Sections 8 and 10 give the pieces, binary products and equalizers from a terminal object and pullbacks.

#### Left exact functors

The class `PreservesFiniteLimits F` has the field `PreservesFiniteLimits.preservesFiniteLimits`: for each finite shape $J$ in `Type`, the functor $F$ preserves limits of shape $J$. The classes `PreservesFiniteProducts`, `ReflectsFiniteLimits` and `ReflectsFiniteProducts` have the same form, and the colimit forms are `PreservesFiniteColimits` and `PreservesFiniteCoproducts`. The main facts are:

| Lean name | Statement |
|---|---|
| `PreservesLimitsOfSize.preservesFiniteLimits` | a functor that preserves all small limits is left exact |
| `preservesFiniteLimits_of_preservesFiniteLimitsOfSize` | left exactness from the shapes in another universe |
| `preservesFiniteLimits_of_natIso` | left exactness passes along a natural isomorphism |
| `preservesFiniteLimits_of_reflects_of_preserves` | if $F G$ is left exact and $G$ reflects and preserves finite limits, then $F$ is left exact |
| `PreservesFiniteProducts.preserves` | the field of the product class, for each `Fin n` |

A composite of left exact functors is left exact, by the instance `comp_preservesFiniteLimits`. A right adjoint preserves all limits, so it is left exact by these instances.

The module `Mathlib.CategoryTheory.Limits.Preserves.Creates.Finite` gives the classes `CreatesFiniteLimits` and `CreatesFiniteProducts`. Creation is data, so these classes live in `Type`. The theorem `hasFiniteLimits_of_hasLimitsLimits_of_createsFiniteLimits` says that a functor $F : C \to D$ that creates finite limits, with $D$ finitely complete, makes $C$ finitely complete. For one pullback, `HasPullback.of_createsLimit` in `Mathlib.CategoryTheory.Limits.Preserves.Creates.Pullbacks` gives the pullback in $C$ from a pullback in $D$.

#### Preserved pullbacks

Let $G : C \to D$ and let $f : X \to Z$ and $g : Y \to Z$. A pullback cone $c$ of $f$ and $g$ gives the cone `PullbackCone.map` of $G f$ and $G g$. The equivalence `isLimitMapConePullbackConeEquiv` translates a limit of the image cone `G.mapCone c` into a limit of this pullback cone. The forms that apply in practice are `isLimitPullbackConeMapOfIsLimit`, from a limit in $C$ and preservation, and `isLimitOfIsLimitPullbackConeMap`, from a limit in $D$ and reflection.

When both pullbacks exist, the comparison map $G(X \times_Z Y) \to G(X) \times_{G(Z)} G(Y)$ is `pullbackComparison`. Preservation makes it an isomorphism, the instance `instIsIsoPullbackComparison`, and `PreservesPullback.iso G f g` is the isomorphism. The lemmas `PreservesPullback.iso_hom_fst` and `PreservesPullback.iso_hom_snd` compute its composite with the projections. The converse, `PreservesPullback.of_iso_comparison`, gives preservation when the comparison map is an isomorphism. The symmetry `preservesPullback_symmetry` exchanges $f$ and $g$. The pushout forms are `PreservesPushout.iso` and `isColimitMapCoconePushoutCoconeEquiv`.

The module also tests the limit property with the Yoneda embedding. A pullback cone is a limit if and only if, for each object $W$, its image under the functor $\mathrm{Hom}(W, -)$ is a pullback of sets: `PullbackCone.isLimitCoyonedaEquiv`. The dual for pushouts is `PushoutCocone.isColimitYonedaEquiv`.

#### Categories of exact functors

The category `LeftExactFunctor C D`, with the notation `C ⥤ₗ D`, is the full subcategory of `C ⥤ D` of left exact functors. The categories `RightExactFunctor C D`, written `C ⥤ᵣ D`, and `ExactFunctor C D`, written `C ⥤ₑ D`, are defined the same way, and an exact functor preserves both finite limits and finite colimits. The functor `LeftExactFunctor.of F` puts a left exact functor in the category, `LeftExactFunctor.forget` forgets the condition, and it is fully faithful, `LeftExactFunctor.fullyFaithful`. The functor `LeftExactFunctor.ofExact` includes the exact functors in the left exact ones. Composition gives the functors `LeftExactFunctor.whiskeringLeft` and `LeftExactFunctor.whiskeringRight`, which act by precomposition and postcomposition with a fixed left exact functor.

#### Filtered colimits

The module `Mathlib.CategoryTheory.Limits.Preserves.Filtered` has the classes `PreservesFilteredColimitsOfSize F`, for filtered colimits with index categories in given universes, and the abbreviation `PreservesFilteredColimits F` for the small case. The duals are `PreservesCofilteredLimitsOfSize` and `PreservesCofilteredLimits`, and the reflection classes are `ReflectsFilteredColimitsOfSize` and `ReflectsCofilteredLimitsOfSize`. A functor that preserves all colimits preserves filtered colimits, the instance `PreservesColimits.preservesFilteredColimits`. The theorem `preservesFilteredColimitsOfSize_shrink` moves the class to smaller universes. Filtered colimits that a forgetful functor preserves are the theme of the section on filtered colimits.

#### Exact colimits

Let $C$ have colimits of shape $J$. The class `HasExactColimitsOfShape J C` says that the functor `colim : (J ⥤ C) ⥤ C` preserves finite limits. Its field gives the instance `HasExactColimitsOfShape.preservesFiniteLimits`. For example, filtered colimits in the category of types commute with finite limits, so the functor `colim` on diagrams of types of a filtered shape preserves finite limits. The dual class `HasExactLimitsOfShape J C` says that `lim` preserves finite colimits.

The class passes along equivalences of the shape, `HasExactColimitsOfShape.of_domain_equivalence`, and of the category, `HasExactColimitsOfShape.of_codomain_equivalence`. It passes back along a functor $F : C \to D$ that preserves the colimits and preserves and reflects finite limits, `HasExactColimitsOfShape.domain_of_functor`. It passes to a reflective subcategory whose reflector preserves finite limits, by `Adjunction.hasExactColimitsOfShape`. The condition with all filtered shapes is the axiom AB5 of a Grothendieck abelian category.

#### Common errors

1. `HasFiniteLimits C` quantifies over shapes in `Type`, not in the universe of $C$. A finite shape in a higher universe needs `hasFiniteLimits_of_hasFiniteLimits_of_size` or an equivalence with a shape in `Type`.
2. `CreatesFiniteLimits F` is data and not a proposition. It cannot be found from a `Prop` hypothesis, and `inferInstance` fails without a definition in scope.
3. `PreservesPullback.iso G f g` is stated with the chosen pullbacks. For a pullback cone that is a limit but not the chosen one, use `isLimitPullbackConeMapOfIsLimit`.

### Exercises

1. (A) Show that the forgetful functor from groups to sets preserves finite limits, from the fact that it is a right adjoint.
2. (A) Prove that a category with finite limits has finite wide pullbacks, from the instances of this section.
3. (B) Show that a functor that preserves a terminal object and pullbacks preserves finite limits.
4. (B) Prove that $G$ preserves the pullback of $f$ and $g$ if and only if the comparison map `pullbackComparison` is an isomorphism.
5. (B) Show that the functor $X \mapsto X \times A$ on the category of types does not preserve the terminal object for $A$ with two elements, so it is not left exact.
6. (C) For a filtered category $J$, prove from the commutation of filtered colimits with finite limits that `colim` on diagrams of types of shape $J$ preserves finite limits.

### Reference

<?reference?>
