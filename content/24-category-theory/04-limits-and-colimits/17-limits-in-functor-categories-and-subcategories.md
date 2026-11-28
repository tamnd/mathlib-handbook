---
title: Limits in functor categories, subcategories and small categories
kind: api
modules:
  - Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
  - Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
  - Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
  - Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
  - Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Terminal
  - Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
  - Mathlib.CategoryTheory.Limits.FullSubcategory
  - Mathlib.CategoryTheory.Limits.Pi
  - Mathlib.CategoryTheory.Limits.Shapes.Equivalence
  - Mathlib.CategoryTheory.Limits.Unit
  - Mathlib.CategoryTheory.Limits.Skeleton
  - Mathlib.CategoryTheory.Limits.EssentiallySmall
  - Mathlib.CategoryTheory.Limits.SmallComplete
  - Mathlib.CategoryTheory.Limits.Preserves.Ulift
explains:
  E2: [CategoryTheory.NatTrans.mono_iff_mono_app, CategoryTheory.Limits.pullbackObjIso, CategoryTheory.Limits.piObjIso, CategoryTheory.Functor.isTerminal, CategoryTheory.limitCompWhiskeringRightIsoLimitComp, CategoryTheory.preservesFiniteLimits_of_evaluation, CategoryTheory.Limits.createsLimitsOfShapeFullSubcategoryInclusion, CategoryTheory.pi.coneOfConeEvalIsLimit, CategoryTheory.Limits.hasLimitsOfShape_of_essentiallySmall, CategoryTheory.instIsThin]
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

## Limits in functor categories, subcategories and small categories

### Overview

Section 4 proves that limits in a functor category `K ⥤ C` are computed at each object of $K$. This section collects what follows from that fact. It gives the explicit isomorphisms for products, pullbacks and terminal objects, the tests for monomorphisms and epimorphisms of natural transformations, the finite limits of a functor category, and the preservation of limits by precomposition and postcomposition. The other categories in this section are built from a given category: a full subcategory closed under a limit, a product of a family of categories, an equivalent category, a skeleton and the category with one object. The section ends with two results about size: limits over an essentially small shape, and the fact that a small category with all small products is a preorder.

### The library around it

#### Explicit limits in a functor category

For a family $f$ of functors $D \to C$ and an object $d$, the isomorphism `piObjIso f d` identifies $(\prod_s f_s)(d)$ with $\prod_s f_s(d)$, and `sigmaObjIso f d` does the same for coproducts. For natural transformations $f : F \to H$ and $g : G \to H$, the isomorphism `pullbackObjIso f g d` identifies the value of the pullback at $d$ with the pullback of $f_d$ and $g_d$. The lemmas `pullbackObjIso_hom_comp_fst` and `pullbackObjIso_hom_comp_snd` compute it with the projections, and `pushoutObjIso` is the dual.

When $C$ does not have all pullbacks, a pullback can still be built from pullbacks at each object. The cone `PullbackCone.combine f g c hc` uses a chosen limit cone $c_X$ of $f_X$ and $g_X$ for each $X$, and `PullbackCone.combineIsLimit` proves that it is a limit. A functor whose values are all terminal is terminal, `Functor.isTerminal`, and the dual is `Functor.isInitial`.

The instances `instHasProductsFunctor`, `instHasCoproductsFunctor`, `instHasFiniteLimitsFunctor` and `instHasFiniteColimitsFunctor` give the classes of `K ⥤ C` from those of $C$. The evaluation functors preserve finite limits and finite colimits, the instances `instPreservesFiniteLimitsFunctorObjEvaluationOfHasFiniteLimits` and `instPreservesFiniteColimitsFunctorObjEvaluationOfHasFiniteColimits`.

#### Monomorphisms of natural transformations

**Proposition.** Let $C$ have pullbacks. A natural transformation $f : F \to G$ between functors $K \to C$ is a monomorphism if and only if each component $f_k$ is a monomorphism.

*Proof sketch.* A map $f$ is a monomorphism if and only if the square with two identities on $F$ is a pullback of $f$ along itself. Pullbacks in `K ⥤ C` are computed at each object, by `pullbackObjIso`. So the square is a pullback if and only if it is one at each $k$, that is, if and only if each $f_k$ is a monomorphism. $\square$

The Lean statement is `NatTrans.mono_iff_mono_app`, and the dual is `NatTrans.epi_iff_epi_app` with pushouts. The direction from the components to $f$ holds with no hypothesis on $C$, by `NatTrans.mono_of_mono_app`. The other direction uses the pullbacks: the instances `instMonoAppOfFunctor` and `instEpiAppOfFunctor` give a mono or an epi at each $k$ from a mono or an epi $f$. The hypothesis cannot be removed in general: there are functor categories with a monomorphism whose components are not all monomorphisms. The module also proves that postcomposition with a functor that preserves monomorphisms preserves monomorphisms of natural transformations.

#### Preservation by whiskering

Let $F : D \to E$. Postcomposition with $F$ is the functor `(whiskeringRight C D E).obj F` from `C ⥤ D` to `C ⥤ E`. It preserves the limits that $F$ preserves, the instances `whiskeringRight_preservesLimitsOfShape` and `whiskeringRightPreservesLimits`, and the isomorphism `limitCompWhiskeringRightIsoLimitComp F G` computes the limit of the postcomposed diagram. The colimit form is `colimitCompWhiskeringRightIsoColimitComp`. Precomposition with a functor $C \to E$, the functor `(whiskeringLeft C E D).obj F`, preserves all limits and all colimits that exist in $D$, by `whiskeringLeft_preservesLimits` and `whiskeringLeft_preservesColimitsOfShape`, because limits in both functor categories are computed at each object.

The test at each object also applies to functors into a functor category. A functor $F : C \to (D \to E)$ preserves finite limits if each composite with an evaluation functor does, `preservesFiniteLimits_of_evaluation`, and the dual is `preservesFiniteColimits_of_evaluation`. The functor `colim` on `J ⥤ K ⥤ C` preserves the limits that `colim` on `K ⥤ C` preserves, the instance `instPreservesLimitsOfShapeFunctorColim`. Products with a fixed functor preserve colimits when products in $D$ do, `FunctorCategory.prod_preservesColimits`. For small $C$ and $D$, a functor $F$ preserves limits of shape $J$ when the left Kan extension along $F^{\mathrm{op}}$ does, `preservesLimit_of_lan_preservesLimit`.

#### Full subcategories closed under limits

Let `P : ObjectProperty C` be closed under limits of shape $J$, the class `P.IsClosedUnderLimitsOfShape J`. Then the inclusion `P.ι` creates these limits, the instance `createsLimitsOfShapeFullSubcategoryInclusion`, and the full subcategory has them when $C$ has them, `hasLimitsOfShape_of_closedUnderLimits`. For one diagram, `createsLimitFullSubcategoryInclusionOfClosed` gives the creation. The converse is `ObjectProperty.isClosedUnderLimitsOfShape_of_preservesLimitsOfShape_ι`: if the full subcategory has the limits, the inclusion preserves them and $P$ is closed under isomorphisms, then $P$ is closed under the limits. The essential image of a fully faithful functor that preserves the limits is closed under them, by the instance `instIsClosedUnderLimitsOfShapeEssImageOfHasLimitsOfShapeOfPreservesLimitsOfShapeOfFullOfFaithful`. The dual names have `Colimit` in place of `Limit`.

#### Products of categories, equivalences and small cases

For a family of categories $C_i$, a limit in $\prod_i C_i$ is computed in each factor. The cone `pi.coneOfConeCompEval` assembles cones over the components $F \circ \mathrm{ev}_i$, and `pi.coneOfConeEvalIsLimit` proves that it is a limit when each component cone is one. So `pi.hasLimit_of_hasLimit_comp_eval` gives the limit, and the colimit forms are `pi.coconeOfCoconeEvalIsColimit` and `pi.hasColimit_of_hasColimit_comp_eval`.

An equivalence preserves terminal and initial objects: `Equivalence.hasTerminal_iff` and `Equivalence.hasInitial_iff`, with `hasTerminal_of_equivalence` for a functor that is an equivalence. The category `Discrete PUnit` with one object has all limits and colimits, the instances `instHasLimitsOfSizeDiscretePUnit` and `instHasColimitsOfSizeDiscretePUnit`, and each cone over a diagram in it is a limit, `punitConeIsLimit`.

A skeleton of $C$ is equivalent to $C$, so it has the same limits, the instances `hasLimitsOfShape_skeleton` and `hasColimitsOfShape_skeleton`. The thin skeleton of a preorder category has them too, `hasLimitsOfSize_thinSkeleton`.

In the category of types, the functor `uliftFunctor` to a larger universe preserves and creates all limits and colimits, the instances `Types.instPreservesLimitsOfSizeUliftFunctor` and `Types.instCreatesColimitsOfSizeUliftFunctor`. The equivalence `Types.sectionsEquiv K` identifies the sections of $K$ with the sections of its composite with `uliftFunctor`.

#### Size

An essentially small shape is equivalent to a small one, so a category with all small limits has limits of each essentially small shape, `hasLimitsOfShape_of_essentiallySmall`. A small index type gives products in the same way, `hasProductsOfShape_of_small`. The colimit forms are `hasColimitsOfShape_of_essentiallySmall` and `hasCoproductsOfShape_of_small`.

**Theorem.** A small category with all small products is thin: it has at most one map between two objects.

*Proof sketch.* Suppose that there are two different maps $f, g : X \to Y$. Let $M$ be the set of all maps of the category, a small set. Take the product $P = \prod_{m \in M} Y$. Maps $X \to P$ are families of maps $X \to Y$ indexed by $M$, so there are at least $2^{|M|}$ of them, by a choice of $f$ or $g$ at each index. This is more than $|M|$, but each map $X \to P$ is a map of the category. This is a contradiction. $\square$

The Lean statement is the instance `instIsThin` in `Mathlib.CategoryTheory.Limits.SmallComplete`. The theorem explains why the complete categories of interest are large and only locally small.

#### Common errors

1. `NatTrans.mono_iff_mono_app` needs `HasPullbacks C`. Without it, only the direction from the components to the transformation is available, as `NatTrans.mono_of_mono_app`.
2. `pullbackObjIso f g d` is about the chosen pullback in `K ⥤ C`. For a pullback square that is not the chosen one, use `PullbackCone.combineIsLimit` or the evaluation functors.
3. `createsLimitsOfShapeFullSubcategoryInclusion` needs the class `P.IsClosedUnderLimitsOfShape J`, which is about the limits in $C$. A full subcategory can have limits that are not limits in $C$.

### Exercises

1. (A) Show that a natural transformation of functors to types is a monomorphism if and only if each component is injective.
2. (A) Compute the terminal object of the category of presheaves on $C$.
3. (B) Prove that precomposition with a functor $C \to E$ preserves limits, from the computation of limits at each object.
4. (B) Show that the full subcategory of abelian groups in the category of groups is closed under limits.
5. (B) Prove that the product of a family of categories with terminal objects has a terminal object.
6. (C) Prove that a small category with all small products is thin.

### Reference

<?reference?>
