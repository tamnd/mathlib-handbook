---
title: Limits in preorders and transfinite compositions
kind: api
modules:
  - Mathlib.CategoryTheory.Limits.Preorder
  - Mathlib.CategoryTheory.Limits.Lattice
  - Mathlib.CategoryTheory.Limits.Preserves.Lattice
  - Mathlib.CategoryTheory.Limits.Shapes.Preorder.Basic
  - Mathlib.CategoryTheory.Limits.Shapes.Preorder.Fin
  - Mathlib.CategoryTheory.Limits.Shapes.Preorder.PrincipalSeg
  - Mathlib.CategoryTheory.Limits.Shapes.Preorder.WellOrderContinuous
  - Mathlib.CategoryTheory.Limits.Shapes.Preorder.HasIterationOfShape
  - Mathlib.CategoryTheory.Limits.Shapes.Preorder.TransfiniteCompositionOfShape
  - Mathlib.CategoryTheory.Limits.Preserves.Shapes.Preorder
  - Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
explains:
  E2: [Preorder.hasLimit_iff_hasGLB, Preorder.isLimitOfIsGLB, CategoryTheory.Limits.CompleteLattice.limit_eq_iInf, CategoryTheory.Limits.CompleteLattice.pullback_eq_inf, CategoryTheory.Functor.IsWellOrderContinuous, CategoryTheory.Limits.HasIterationOfShape, CategoryTheory.TransfiniteCompositionOfShape, CategoryTheory.Limits.PreservesWellOrderContinuousOfShape, CategoryTheory.Functor.IsEventuallyConstantTo, CategoryTheory.Functor.IsEventuallyConstantTo.isLimitCone]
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

## Limits in preorders and transfinite compositions

### Overview

A preorder is a category with at most one map between two objects: there is a map $x \to y$ when $x \le y$. In this category a limit of a diagram is a greatest lower bound of its values, and a colimit is a least upper bound. So products are infima, coproducts are suprema, and a complete lattice has all limits and all colimits. This section gives the Mathlib statements of these facts.

Diagrams indexed by a preorder are the second topic. A functor from a well-ordered type $J$ is a sequence of objects and maps indexed by $J$. It is continuous when the value at each limit element is the colimit of the earlier values. A transfinite composition of a map $f : X \to Y$ is such a continuous sequence that starts at $X$ and has colimit $Y$. These notions are the base of the small object argument in Volume 25. The section ends with diagrams that are eventually constant, whose limit or colimit is one of their values.

### The library around it

#### Limits in a preorder

Let $C$ be a preorder, seen as a category, and let `F : J ⥤ C`. A cone over $F$ with point $x$ is the same as a lower bound $x$ of the values $F(j)$, because the maps of a preorder carry no data. A map of cones is an inequality between the points.

**Proposition.** A cone over $F$ is a limit if and only if its point is a greatest lower bound of the set of the values of $F$. So $F$ has a limit if and only if this set has a greatest lower bound.

*Proof sketch.* A cone with point $x$ is a limit when each lower bound $y$ has a unique map $y \to x$. Uniqueness is automatic in a preorder, so the condition is $y \le x$ for each lower bound $y$. This is the definition of a greatest lower bound. $\square$

The Lean statements are `Preorder.isLimitOfIsGLB`, `Preorder.isGLB_of_isLimit` and `Preorder.hasLimit_iff_hasGLB`. The cone `Preorder.coneOfLowerBound F h` has a given lower bound as its point, and `Preorder.limitConeOfIsGLB` packages the limit cone. The colimit names use least upper bounds: `Preorder.isColimitOfIsLUB`, `Preorder.isLUB_of_isColimit` and `Preorder.hasColimit_iff_hasLUB`.

The special shapes follow. In a meet semilattice, `Preorder.isLimitBinaryFan X Y` proves that $X \sqcap Y$ with its two inequalities is a product, so the instance `Preorder.instHasBinaryProducts` holds. For an infimum of a family, `Preorder.isLimitIInf` gives the limit fan. A top element is terminal, `Preorder.isTerminalTop`, and `Preorder.instHasTerminalOfOrderTop` is the instance. The converse constructions go from the category to the order. A terminal object is a top element, `IsTerminal.orderTop`, and a partial order with binary products is a meet semilattice, `Preorder.semilatticeInfOfHasBinaryProducts`. The duals use joins, bottoms and initial objects, for example `Preorder.isColimitBinaryCofan` and `Preorder.semilatticeSupOfHasBinaryCoproducts`.

#### Complete lattices

A complete lattice has all limits and all colimits, by the instances `CompleteLattice.hasLimits_of_completeLattice` and `CompleteLattice.hasColimits_of_completeLattice`. The chosen limit is the infimum of the values, `CompleteLattice.limit_eq_iInf`, and the chosen colimit is the supremum, `CompleteLattice.colimit_eq_iSup`. For finite shapes it is enough to have a semilattice with a top or bottom element, the instances `CompleteLattice.hasFiniteLimits_of_semilatticeInf_orderTop` and `CompleteLattice.hasFiniteColimits_of_semilatticeSup_orderBot`. The special cases are computed:

| Lean name | Statement |
|---|---|
| `CompleteLattice.prod_eq_inf` | the product of $x$ and $y$ is $x \sqcap y$ |
| `CompleteLattice.coprod_eq_sup` | the coproduct of $x$ and $y$ is $x \sqcup y$ |
| `CompleteLattice.pullback_eq_inf` | the pullback of $x \to z$ and $y \to z$ is $x \sqcap y$ |
| `CompleteLattice.pushout_eq_sup` | the pushout of $z \to x$ and $z \to y$ is $x \sqcup y$ |
| `CompleteLattice.finite_product_eq_finset_inf` | a finite product is a finite infimum |
| `CompleteLattice.finite_coproduct_eq_finset_sup` | a finite coproduct is a finite supremum |

The pullback does not depend on $z$, because the maps carry no data. A monotone map is a functor, and the module `Mathlib.CategoryTheory.Limits.Preserves.Lattice` gives its preservation instances. A map of class `InfTopHomClass` preserves finite limits, the instance `CompleteLattice.instPreservesFiniteLimitsToFunctorOfClass`, and a map of class `sInfHomClass` between complete lattices preserves all limits, `CompleteLattice.preservesLimits_toFunctor`. The duals are for maps that preserve joins.

#### Shapes with a bottom or a top element

The instance `Preorder.instHasLimitsOfShape` says that each category $C$ has limits of shape $J$ when the preorder $J$ has a bottom element. The value at the bottom element is the limit, because the bottom is an initial object of $J$. Dually, `Preorder.instHasColimitsOfShape` gives colimits over a $J$ with a top element. For `Fin (n + 1)` these objects are `Fin.isInitialZero` and `Fin.isTerminalLast n`.

#### Well order continuous functors

Let $J$ be a well-ordered type, and let `F : J ⥤ C`. For an element $m$ of $J$, the inclusion of the set of the elements below $m$ is a principal segment, and `PrincipalSeg.cocone` is the cocone with point $F(m)$ over the restriction of $F$ to this set. The class `F.IsWellOrderContinuous` says that this cocone is a colimit for each limit element $m$, that is, for each $m$ that is not a successor and not the bottom. The map is `Functor.isColimitOfIsWellOrderContinuous F m hm`. Each functor from `ℕ` or from `Fin n` is continuous, the instances `Functor.instIsWellOrderContinuousNat` and `Functor.instIsWellOrderContinuousFin`, because these orders have no limit elements.

The class `HasIterationOfShape J C` holds the colimits that a construction by transfinite induction on $J$ needs: colimits of shape $J$ and colimits over the set below each limit element. It holds when $C$ has all colimits of the size of $J$, the instance `instHasIterationOfShapeOfHasColimitsOfSize`, and it passes to functor categories, `instHasIterationOfShapeFunctor`, and to initial segments of $J$, `hasIterationOfShape_of_initialSeg`.

A functor $G : C \to D$ is in the class `PreservesWellOrderContinuousOfShape J G` when it preserves the colimits over the set below each limit element. Then the composite of a continuous $F$ with $G$ is continuous, the instance `instIsWellOrderContinuousCompOfPreservesWellOrderContinuousOfShape`.

#### Transfinite compositions

**Definition.** Let $J$ be a well-ordered type with a bottom element. A map $f : X \to Y$ is a transfinite composition of shape $J$ when there is a continuous functor $F : J \to C$, an isomorphism $F(\bot) \cong X$, and a colimit cocone over $F$ with point $Y$, such that the leg at $\bot$ is $f$ after the isomorphism.

The structure is `TransfiniteCompositionOfShape J f`, with the fields `F`, `isoBot`, `incl`, `isColimit` and the equation `fac`. For a finite sequence of composable maps, `TransfiniteCompositionOfShape.ofComposableArrows G` presents the composite as a transfinite composition of shape `Fin (n + 1)`. An order isomorphism of shapes transports the structure, `TransfiniteCompositionOfShape.ofOrderIso`, and so does an isomorphism of arrows, `ofArrowIso`. The restriction to the elements up to $j$ is `TransfiniteCompositionOfShape.iic`, and the restriction to the elements from $j$ is `ici`. A functor that preserves the colimits involved sends a transfinite composition to one, `TransfiniteCompositionOfShape.map`. A class of maps closed under transfinite compositions uses this structure, through `MorphismProperty.TransfiniteCompositionOfShape`.

#### Eventually constant diagrams

Let $J$ be cofiltered, let `F : J ⥤ C`, and let $j$ be an object of $J$. The property `F.IsEventuallyConstantTo j` says that `F.map f` is an isomorphism for each map $f : i \to j$.

**Proposition.** If `F.IsEventuallyConstantTo j`, then $F(j)$ is a limit of $F$.

*Proof sketch.* For each object $k$, choose $i$ with maps $i \to j$ and $i \to k$. The leg to $F(k)$ is the inverse of $F(i \to j)$ followed by $F(i \to k)$. It does not depend on the choice of $i$, because two choices have a common object above them, and all the maps to $j$ are isomorphisms. A cone with point $X$ factors through its leg to $F(j)$, and this factorization is unique since the leg at $j$ is the identity. $\square$

The cone is `IsEventuallyConstantTo.cone`, its limit property is `IsEventuallyConstantTo.isLimitCone`, and `IsEventuallyConstantTo.isIso_π_of_isLimit` says that the leg of each limit cone at $j$ is an isomorphism. The class `IsCofiltered.IsEventuallyConstant F` says that such a $j$ exists, and then the instance `IsCofiltered.instHasLimitOfIsEventuallyConstant` gives the limit. The dual names are `IsEventuallyConstantFrom`, `isColimitCocone` and `IsFiltered.instHasColimitOfIsEventuallyConstant`.

#### Common errors

1. `Preorder.instHasLimitsOfShape` needs a bottom element of the shape $J$, not a top element. The limit is the value at the initial object $\bot$, and a top element gives colimits instead.
2. A limit element in `IsWellOrderContinuous` is an element $m$ with `Order.IsSuccLimit m`. The bottom element is not a limit element, so the class says nothing about $F(\bot)$.
3. `CompleteLattice.limit_eq_iInf` is an equality of objects of the lattice, not an isomorphism. In a partial order, isomorphic objects are equal.

### Exercises

1. (A) Show that the coproduct of $x$ and $y$ in a lattice is $x \sqcup y$.
2. (A) Show that in a preorder with a bottom element, the bottom element is initial.
3. (B) Prove that a partial order with binary products is a meet semilattice.
4. (B) Show that each functor from $\mathbb{N}$ is well order continuous, and describe a transfinite composition of shape $\mathbb{N}$.
5. (B) Prove that a diagram on a cofiltered category that is eventually constant to $j$ has $F(j)$ as a limit.
6. (C) Prove that the composite of a well order continuous functor with a functor that preserves the colimits below each limit element is well order continuous.

### Reference

<?reference?>
