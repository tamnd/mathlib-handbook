---
title: Limits in comma and over categories
kind: api
modules:
  - Mathlib.CategoryTheory.Limits.Comma
  - Mathlib.CategoryTheory.Limits.Over
  - Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
  - Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
  - Mathlib.CategoryTheory.Limits.Constructions.Over.Products
  - Mathlib.CategoryTheory.Limits.Preserves.Over
  - Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
  - Mathlib.CategoryTheory.Limits.Shapes.Grothendieck
  - Mathlib.CategoryTheory.Limits.Preserves.Grothendieck
explains:
  E2: [CategoryTheory.Comma.hasLimitsOfShape, CategoryTheory.Comma.coneOfPreservesIsLimit, CategoryTheory.StructuredArrow.createsLimitsOfShape, CategoryTheory.Over.createsColimitsOfSize, CategoryTheory.Over.createsLimitsOfShapeForgetOfIsConnected, CategoryTheory.Over.hasLimits, CategoryTheory.Limits.pullbackConeEquivBinaryFan, CategoryTheory.Over.prodLeftIsoPullback, CategoryTheory.Limits.PreservesFiniteLimits.overPost, CategoryTheory.Limits.colimitFiberwiseColimitIso]
  E1: auto
families: []
requires: [V24.C04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Limits in comma and over categories

### Overview

Section 3 defines the comma category `Comma L R` of two functors $L : A \to T$ and $R : B \to T$, and its special cases: the arrow category, the categories of structured and costructured arrows, and the over and under categories. This section explains how limits and colimits in these categories are computed. The rule is short. A limit in `Comma L R` is computed by the limits in $A$ and in $B$ when $R$ preserves them. Dually, a colimit is computed by the colimits in $A$ and $B$ when $L$ preserves them.

For an over category `Over X`, the forgetful functor to $C$ creates all colimits and all connected limits. Products in `Over X` are pullbacks in $C$, and the terminal object is the identity of $X$. So `Over X` has all limits when $C$ has wide pullbacks. The section ends with colimits over the Grothendieck construction, computed in two steps: first in each fiber, then over the base.

### The library around it

#### Limits in a comma category

Let $F : J \to$ `Comma L R`. Its two projections give diagrams $F_1$ in $A$ and $F_2$ in $B$. An object of the comma category is a triple $(a, b, L(a) \to R(b))$.

**Theorem.** Let $c_1$ be a limit cone over $F_1$ in $A$, and let $c_2$ be a limit cone over $F_2$ in $B$ that $R$ preserves. Then there is a unique map $L(c_1.\mathrm{pt}) \to R(c_2.\mathrm{pt})$ that makes the triple a limit of $F$.

*Proof sketch.* The maps $L(c_1.\mathrm{pt}) \to L(F_1(j)) \to R(F_2(j))$ form a cone over $R \circ F_2$. Its image $R(c_2)$ is a limit, so the cone factors through $R(c_2.\mathrm{pt})$ by a unique map. This map makes the legs of $c_1$ and $c_2$ into maps of the comma category. A cone over $F$ with point $(a, b, h)$ gives cones over $F_1$ and $F_2$, so maps $a \to c_1.\mathrm{pt}$ and $b \to c_2.\mathrm{pt}$. They form a map of the comma category, by the uniqueness in $R(c_2)$. $\square$

The cone is `Comma.coneOfPreserves F c₁ t₂` and its limit property is `Comma.coneOfPreservesIsLimit`. The instances `Comma.hasLimit`, `Comma.hasLimitsOfShape`, `Comma.hasLimitsOfSize` and `Comma.hasFiniteLimits` follow. The projections preserve and jointly reflect such limits: `Comma.fstSndJointlyReflectLimit` gives a limit in the comma category from limits of its two projections. The dual results are `Comma.coconeOfPreserves`, `Comma.coconeOfPreservesIsColimit` and `Comma.hasColimitsOfShape`, with the condition on $L$, and the projections preserve these colimits, the instances `Comma.preservesColimitsOfShape_fst` and `Comma.preservesColimitsOfShape_snd`.

The arrow category `Arrow T` is the comma category of two identity functors. So it has all limits and colimits that $T$ has, the instances `Arrow.hasLimits` and `Arrow.hasColimits`, and they are computed at the source and at the target.

#### Structured and costructured arrows

For `StructuredArrow X G`, the first functor is constant, so a limit only needs a limit in $A$ that $G$ preserves. The projection `StructuredArrow.proj X G` creates limits of shape $J$ when $G$ preserves them, the instance `StructuredArrow.createsLimitsOfShape`, and creates finite limits when $G$ preserves them, `StructuredArrow.createsFiniteLimits`. Dually, `CostructuredArrow.proj G X` creates the colimits that $G$ preserves, `CostructuredArrow.createsColimitsOfShape`.

Monomorphisms in `StructuredArrow X G` are detected on the second component: `StructuredArrow.mono_iff_mono_right` needs pullbacks in $A$ that $G$ preserves. Dually, `CostructuredArrow.epi_iff_epi_left` needs pushouts.

The module `Mathlib.CategoryTheory.Limits.Constructions.Over.Connected` adds connected shapes. For a connected $J$, the projection `CostructuredArrow.proj G X` creates limits of shape $J$, with no condition on $G$, by the instance `CostructuredArrow.instCreatesLimitsOfShapeProjOfIsConnected`. The cone is built by `CostructuredArrow.CreatesConnected.raiseCone`. The reason is that all legs of a cone over a connected diagram give the same map to $X$, as in the proof of `prod_preservesConnectedLimits` in Section 11.

#### Over categories

An over category `Over X` is `CostructuredArrow (𝟭 C) X`. The results above give the following facts:

| Lean name | Statement |
|---|---|
| `Over.createsColimitsOfSize` | `Over.forget X` creates all colimits |
| `Over.instHasColimits` | `Over X` has the colimits that $C$ has |
| `Over.createsLimitsOfShapeForgetOfIsConnected` | `Over.forget X` creates limits of each connected shape |
| `Over.preservesLimitsOfShape_forget_of_isConnected` | `Over.forget X` preserves them |
| `Over.over_hasTerminal` | `Over X` has a terminal object, the identity of $X$ |
| `Over.instHasPullbacks` | `Over X` has pullbacks when $C$ has them |
| `Over.hasFiniteLimits` | `Over X` has finite limits when $C$ has finite wide pullbacks |
| `Over.hasLimits` | `Over X` has all limits when $C$ has wide pullbacks |
| `Over.epi_iff_epi_left` | a map in `Over X` is an epimorphism if and only if its underlying map is one, with pushouts in $C$ |

The cocone `c.toOver` of a cocone $c$ in $C$, with the leg to its point as the structure map, is a colimit when $c$ is a colimit, `Over.isColimitToOver`. The cocone `Over.liftCocone c f` lifts a cocone to the over category of a map $f$ out of its point, and `Over.isColimitLiftCocone` gives its limit property. The forgetful functor `Over.forget X` also preserves cofiltered limits, the instance `instPreservesCofilteredLimitsOfSizeOverForget`, because a cofiltered category is connected. The dual results for `Under X` are `Under.createsLimitsOfSize`, `Under.instHasLimits` and `Under.mono_iff_mono_right`.

#### Products over an object

**Proposition.** Let $f : Y \to X$ and $g : Z \to X$. A pullback cone of $f$ and $g$ in $C$ is the same as a binary fan of $f$ and $g$ in `Over X`, and one is a limit if and only if the other is.

*Proof sketch.* A pullback cone is an object $W$ with maps to $Y$ and $Z$ that agree after $f$ and $g$. The common composite is a map $W \to X$, so $W$ is an object of `Over X`, and the two maps are maps over $X$. A map of cones is a map over $X$. So the categories of cones are equivalent, and the equivalence preserves terminal objects. $\square$

The equivalence of cone categories is `pullbackConeEquivBinaryFan`, and `IsLimit.pullbackConeEquivBinaryFanFunctor` transports the limit property. The dual for pushouts and coproducts in `Under X` is `pushoutCoconeEquivBinaryCofan`. So `Over X` has binary products when $C$ has pullbacks, `Over.ConstructProducts.over_binaryProduct_of_pullback`, and the underlying object of $Y \times Z$ is the pullback, `Over.prodLeftIsoPullback Y Z`. The lemma `Over.isPullback_of_binaryFan_isLimit` gives the pullback square directly from a limit fan. For families, the products in `Over X` are wide pullbacks in $C$, `Over.ConstructProducts.over_products_of_widePullbacks`, and the finite form is `Over.ConstructProducts.over_finiteProducts_of_finiteWidePullbacks`.

#### Functors between over categories

A functor $F : C \to D$ induces `Over.post F : Over X ⥤ Over (F.obj X)`. A limit in `Over X` of a diagram of shape $J$ is a limit in $C$ of a diagram of shape `WithTerminal J`, the diagram with $X$ added as a terminal object. So `Over.post F` preserves limits of shape $J$ when $F$ preserves limits of shape `WithTerminal J`, the instance `PreservesLimitsOfShape.overPost`. A left exact $F$ gives a left exact `Over.post F`, `PreservesFiniteLimits.overPost`. The dual instances are `PreservesColimitsOfShape.underPost` and `PreservesFiniteColimits.underPost`. For a diagram $F : J \to C$ and an object $i$ of $J$, the functor `Over.conePost F i` sends a cone over $F$ to a cone over the induced diagram from `Over i` to `Over (F.obj i)`. For a cofiltered $J$ it sends limit cones to limit cones, `Over.isLimitConePost`.

#### Colimits over a Grothendieck construction

Let $F : C \to$ `Cat` and let $G$ be a diagram on the Grothendieck construction `Grothendieck F`, whose objects are pairs of an object $c$ and an object of $F(c)$. For each $c$, restrict $G$ to the fiber $F(c)$ and take its colimit. The result is a functor `fiberwiseColimit G : C ⥤ H`.

**Theorem.** The colimit of $G$ is the colimit of `fiberwiseColimit G`.

The isomorphism is `colimitFiberwiseColimitIso G`, with `ι_colimitFiberwiseColimitIso_hom` for its legs. So `Grothendieck F` has colimits in $H$ when each fiber and the base have them, the instance `hasColimitsOfShape_grothendieck`. The construction is functorial in $G$: `fiberwiseColim F H` is a functor from diagrams on `Grothendieck F` to diagrams on $C$, and `fiberwiseColimCompColimIso` says that its composite with `colim` is `colim`. The module `Mathlib.CategoryTheory.Limits.Preserves.Grothendieck` uses the two-step form for preservation: if `colim` commutes with limits of shape $J$ for each fiber and for the base, then it commutes with them for `Grothendieck F`, the instance `preservesLimitsOfShape_colim_grothendieck`, with the isomorphism `fiberwiseColimitLimitIso`.

#### Common errors

1. `Comma.hasLimitsOfShape` needs $R$ to preserve the limits, not $L$. For colimits the condition is on $L$. Exchanging the two gives a failed instance search.
2. `Over.hasLimits` needs wide pullbacks in $C$, not only limits of the same shape. Products in `Over X` are wide pullbacks over $X$, not products in $C$.
3. `Over.forget X` does not preserve products. The product of $Y$ and $Z$ in `Over X` is the pullback $Y \times_X Z$, so use `Over.prodLeftIsoPullback` to compute its underlying object.

### Exercises

1. (A) Show that the identity of $X$ is a terminal object of `Over X`.
2. (A) Compute the product of two objects of `Over X` in the category of types, as a set of pairs.
3. (B) Prove that `Over.forget X` creates colimits, by building the structure map from the universal property.
4. (B) Show that `Over.forget X` does not preserve the terminal object unless $X$ is terminal.
5. (B) Prove that `Arrow T` has the limits that $T$ has, and that they are computed at the source and the target.
6. (C) For a connected $J$, prove that `Over.forget X` creates limits of shape $J$.

### Reference

<?reference?>
