---
title: Limits in the opposite category
kind: api
modules:
  - Mathlib.CategoryTheory.Limits.Opposites
  - Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
  - Mathlib.CategoryTheory.Limits.Shapes.Opposites.Equalizers
  - Mathlib.CategoryTheory.Limits.Shapes.Opposites.Pullbacks
  - Mathlib.CategoryTheory.Limits.Shapes.Opposites.Kernels
  - Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
  - Mathlib.CategoryTheory.Limits.Preserves.Opposites
  - Mathlib.CategoryTheory.Limits.Preserves.Creates.Opposites
explains:
  E2: [CategoryTheory.Limits.hasLimit_op_iff_hasColimit, CategoryTheory.Limits.colimitOpIsoOpLimit, CategoryTheory.Limits.hasLimitsOfShape_opposite_iff, CategoryTheory.Limits.opCoproductIsoProduct, CategoryTheory.Limits.Fork.isLimitEquivIsColimitOp, CategoryTheory.Limits.pullbackIsoUnopPushout, CategoryTheory.Limits.preservesLimit_op, CategoryTheory.Limits.createsLimitOp]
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

## Limits in the opposite category

### Overview

A colimit in $C$ is a limit in $C^{\mathrm{op}}$. Section 3 states this for one cone with `isLimitEquivIsColimitOp`. This section gives the library that turns the principle into usable statements. It has four parts: the existence classes, the isomorphisms of chosen limits, the special shapes, and the preservation and creation of limits by the functors `F.op`, `F.leftOp`, `F.rightOp` and `F.unop`.

There are four kinds of diagrams to consider, because a diagram can be a functor $J \to C$, $J \to C^{\mathrm{op}}$, $J^{\mathrm{op}} \to C$ or $J^{\mathrm{op}} \to C^{\mathrm{op}}$. The library has one declaration for each kind, and the names follow the operation on the functor: `op` for $F^{\mathrm{op}} : J^{\mathrm{op}} \to C^{\mathrm{op}}$, `leftOp` for $F : J \to C^{\mathrm{op}}$ turned into $J^{\mathrm{op}} \to C$, `rightOp` for $F : J^{\mathrm{op}} \to C$ turned into $J \to C^{\mathrm{op}}$, and `unop` for $F : J^{\mathrm{op}} \to C^{\mathrm{op}}$ turned into $J \to C$. Once this rule is known, most names can be guessed.

### The library around it

#### Cones and cocones

A cone $c$ over $F : J \to C$ gives a cocone `c.op` over $F^{\mathrm{op}}$, and a cocone gives a cone in the same way. The module `Mathlib.CategoryTheory.Limits.Opposites` proves that each such passage keeps the universal property, in both directions. For a functor $F : J \to C^{\mathrm{op}}$ the four statements are

| Lean name | Statement |
|---|---|
| `isLimitConeLeftOpOfCocone` | a colimit cocone of $F$ gives a limit cone of `F.leftOp` |
| `isColimitCoconeLeftOpOfCone` | a limit cone of $F$ gives a colimit cocone of `F.leftOp` |
| `isLimitConeOfCoconeLeftOp` | a colimit cocone of `F.leftOp` gives a limit cone of $F$ |
| `isColimitCoconeOfConeLeftOp` | a limit cone of `F.leftOp` gives a colimit cocone of $F$ |

and the same pattern exists with `RightOp` and `Unop` in place of `LeftOp`. The cones themselves, `coneLeftOpOfCocone` and `coconeLeftOpOfCone`, are in the module of cones.

#### Existence of limits

**Proposition.** Let $F : J \to C$. Then $F^{\mathrm{op}}$ has a limit if and only if $F$ has a colimit. So $C^{\mathrm{op}}$ has limits of shape $J$ if and only if $C$ has colimits of shape $J^{\mathrm{op}}$.

*Proof.* A cone over $F^{\mathrm{op}}$ with point $X^{\mathrm{op}}$ is a family of maps $X^{\mathrm{op}} \to F(j)^{\mathrm{op}}$ in $C^{\mathrm{op}}$, that is, a family of maps $F(j) \to X$ in $C$, and its naturality is the naturality of a cocone over $F$. This bijection reverses maps of cones and cocones, so a terminal cone is an initial cocone. For the second claim, a diagram $G : J \to C^{\mathrm{op}}$ is $(G^{\mathrm{leftOp}})^{\mathrm{op}}$ up to isomorphism, with $G^{\mathrm{leftOp}} : J^{\mathrm{op}} \to C$. $\square$

The first claim is `hasLimit_op_iff_hasColimit`, with the variants `hasLimit_leftOp_iff_hasColimit` and `hasLimit_rightOp_iff_hasColimit`. The second is `hasLimitsOfShape_opposite_iff`, and `hasLimitsOfSize_opposite_iff`, `hasFiniteLimits_opposite_iff` and `hasFiniteWidePullbacks_opposite_iff` are the forms for all limits, finite limits and finite wide pullbacks. The instances `hasLimits_op_of_hasColimits` and `hasColimits_op_of_hasLimits` make type class search use these facts. The module `Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered` adds that cofiltered limits in $C$ give filtered colimits in $C^{\mathrm{op}}$, `has_filtered_colimits_op_of_has_cofiltered_limits`, and the reverse statement.

The chosen limits correspond by isomorphisms. The isomorphism `colimitOpIsoOpLimit F` identifies `colimit F.op` with `op (limit F)`, and `colimitLeftOpIsoUnopLimit`, `colimitRightOpIsoOpLimit` and `colimitUnopIsoOpLimit` are the other three kinds. These isomorphisms have simp lemmas that compute their composite with the legs of the cones.

#### Products, equalizers and pullbacks

The module `Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products` treats products. A fan $c$ gives a cofan `Fan.op c` in the opposite category, and `Fan.IsLimit.op` keeps the limit property. The isomorphism `opCoproductIsoProduct Z` identifies `op (∐ Z)` with the product of the `op (Z i)`, and `opProductIsoCoproduct` is the dual. For binary products, `opProdIsoCoprod A B` identifies `op (A ⨯ B)` with `op A ⨿ op B`. The instances `hasProducts_opposite`, `hasCoproducts_opposite`, `hasFiniteProducts_opposite` and `hasFiniteCoproducts_opposite` transfer the existence classes, and `hasProducts_of_opposite` goes back.

The module `Mathlib.CategoryTheory.Limits.Shapes.Opposites.Equalizers` has the forks. `Fork.op c` is the cofork of $f^{\mathrm{op}}$ and $g^{\mathrm{op}}$, and `Fork.isLimitEquivIsColimitOp c` is an equivalence of the two limit properties. The isomorphisms `parallelPairOpIso` and `opParallelPairIso` compare the diagrams, and the instances `hasEqualizers_opposite` and `hasCoequalizers_opposite` transfer existence. The equivalence `Cofork.isColimitCoforkPushoutEquivIsColimitForkOpPullback` relates a cofork of a kernel pair in $C$ to a fork in $C^{\mathrm{op}}$. It is the input of the dual statements about effective epimorphisms.

The module `Mathlib.CategoryTheory.Limits.Shapes.Opposites.Pullbacks` has the squares. The cospan of $f^{\mathrm{op}}$ and $g^{\mathrm{op}}$ is the opposite of the span of $f$ and $g$, by `spanOp` and `opCospan`. A pullback cone gives a pushout cocone, `PullbackCone.op`, with the equivalence `PullbackCone.isLimitEquivIsColimitOp`. The chosen limits correspond by `pullbackIsoUnopPushout f g`, which identifies `pullback f g` with `unop (pushout f.op g.op)`, and by `pushoutIsoUnopPullback`. The lemma `op_pullbackMap` computes the opposite of a map between pullbacks.

In a category with zero morphisms, the module `Mathlib.CategoryTheory.Limits.Shapes.Opposites.Kernels` turns a kernel of $f$ into a cokernel of $f^{\mathrm{op}}$: `KernelFork.IsLimit.ofιOp` and `KernelFork.IsLimit.ofιUnop`, with the duals `CokernelCofork.IsColimit.ofπOp` and `CokernelCofork.IsColimit.ofπUnop`.

#### Preservation and creation

Let $F : C \to D$. The functor `F.op` goes from $C^{\mathrm{op}}$ to $D^{\mathrm{op}}$, and a limit of a diagram $K : J \to C^{\mathrm{op}}$ is a colimit of `K.leftOp` in $C$. So `F.op` preserves the limit of $K$ when $F$ preserves the colimit of `K.leftOp`. This is `preservesLimit_op`. The module `Mathlib.CategoryTheory.Limits.Preserves.Opposites` has the same statement for each of the four kinds of functor and for each class: `preservesLimitsOfShape_op`, `preservesLimits_op`, `preservesColimit_leftOp`, `preservesColimits_rightOp` and so on. The names with `of_`, such as `preservesColimit_of_op`, go in the reverse direction: from the opposite functor back to $F$. The same module has the forms for finite limits and for finite products.

The module `Mathlib.CategoryTheory.Limits.Preserves.Creates.Opposites` gives the same statements for creation of limits. The definition `createsLimitOp` builds a `CreatesLimit K F.op` from a `CreatesColimit K.leftOp F`, and `createsLimitsOfShapeOp`, `createsLimitsOp` and the variants with `LeftOp`, `RightOp` and `Unop` follow the same pattern. These are definitions, not instances, because creation is data.

#### Common errors

1. `limit F.op` and `op (colimit F)` are isomorphic but not equal. A proof that needs one in place of the other must use `limitOpIsoOpColimit` or `colimitOpIsoOpLimit` and the simp lemmas for their legs.
2. The names with `of_` go from the opposite statement to the original statement. `preservesLimit_op` and `preservesLimit_of_op` have different hypotheses and conclusions, so check the direction before an `apply`.
3. A diagram $K : J \to C^{\mathrm{op}}$ is not `F.op` for some $F$. Use `K.leftOp`, which is a diagram $J^{\mathrm{op}} \to C$, and the `LeftOp` form of the lemma.

### Exercises

1. (A) Show that an object $T$ is terminal in $C$ if and only if `op T` is initial in $C^{\mathrm{op}}$.
2. (A) Use `opCoproductIsoProduct` to describe products in the opposite of the category of types.
3. (B) Prove `hasLimit_op_iff_hasColimit` from the definitions of cones and cocones.
4. (B) Show that $C^{\mathrm{op}}$ has finite limits when $C$ has finite colimits, with the classes of this section.
5. (B) Prove that if $F$ preserves pushouts, then `F.op` preserves pullbacks.
6. (C) Show that the category of finite sets is not equivalent to its opposite: each map to its initial object is an isomorphism, but this fails for the initial object of the opposite.

### Reference

<?reference?>
