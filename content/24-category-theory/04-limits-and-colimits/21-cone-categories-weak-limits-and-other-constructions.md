---
title: Cone categories, weak limits and other constructions
kind: api
modules:
  - Mathlib.CategoryTheory.Limits.ConeCategory
  - Mathlib.CategoryTheory.Limits.WeakLimits.Basic
  - Mathlib.CategoryTheory.Limits.WeakLimits.WeakEqualizers
  - Mathlib.CategoryTheory.Limits.WeakLimits.WeakKernels
  - Mathlib.CategoryTheory.Limits.WeakLimits.WeakPullbacks
  - Mathlib.CategoryTheory.Limits.MorphismProperty
  - Mathlib.CategoryTheory.Limits.ConstructLimitMap
  - Mathlib.CategoryTheory.Limits.Preserves.Yoneda
  - Mathlib.CategoryTheory.Limits.Shapes.SingleObj
explains:
  E2: [CategoryTheory.Limits.Cone.equivCostructuredArrow, CategoryTheory.Limits.Cone.isLimitEquivIsTerminal, CategoryTheory.Limits.IsWeakLimit, CategoryTheory.Limits.IsWeakLimit.retractOfIsLimit, CategoryTheory.Limits.hasWeakPullbacks_of_hasBinaryProducts_of_hasWeakEqualizers, CategoryTheory.Preadditive.hasWeakEqualizers_of_hasWeakKernels, CategoryTheory.MorphismProperty.Over.hasFiniteLimits, CategoryTheory.Limits.exists_eq_isColimitMap_of_preservesColimit_coyoneda, CategoryTheory.yonedaYonedaColimit, CategoryTheory.Limits.SingleObj.Types.limitEquivFixedPoints, CategoryTheory.Limits.SingleObj.Types.colimitEquivQuotient]
  E1: auto
lower:
  CategoryTheory.Limits.SingleObj.Types.limitEquivFixedPoints: "the case of one object of CategoryTheory.Limits.Types.limitEquivSections, where a section is a fixed point of the action"
  CategoryTheory.Limits.SingleObj.Types.colimitEquivQuotient: "the case of one object and a group of CategoryTheory.Limits.Types.colimitEquivColimitType, where the relation is the orbit relation MulAction.orbitRel"
families: []
requires: [V24.C01, V24.C02, V24.C03]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Cone categories, weak limits and other constructions

### Overview

This section collects six short topics about limits. The first is the category of cones itself: it is a category of costructured arrows, and a limit is a terminal object of it. The second is weak limits, cones with the existence part of the universal property but not the uniqueness part. They occur in homotopy categories and in the construction of abelian categories from triangulated ones. The third is limits in subcategories of over categories that a property of maps defines, for example the category of étale maps to a scheme.

The last three topics are shorter. A map between two filtered colimits comes from a map of diagrams, under a condition on the hom functors. The Yoneda embedding commutes with colimits of presheaves in a precise sense. And the limit and colimit of an action of a monoid on a type are the fixed points and the orbits.

### The library around it

#### The category of cones

Let `F : J ⥤ C`. A cone over $F$ is an object $X$ and a natural transformation from the constant functor at $X$ to $F$. This is an object of the category of costructured arrows of `Functor.const J` over $F$, and the maps agree.

**Proposition.** The category `Cone F` is equivalent to `CostructuredArrow (Functor.const J) F`. A cone is a limit if and only if it is a terminal object of `Cone F`.

*Proof sketch.* The equivalence sends a cone to the pair of its point and its natural transformation, and a map of cones to the map of points. A cone $c$ is a limit when each cone has exactly one map of cones to $c$, which is the definition of a terminal object. $\square$

The Lean forms are `Cone.equivCostructuredArrow F` and `Cone.isLimitEquivIsTerminal c`, with the duals `Cocone.equivStructuredArrow F` and `Cocone.isColimitEquivIsInitial c`. A functor of cone categories that preserves terminal objects sends limits to limits, `IsLimit.ofPreservesConeTerminal`, and `IsLimit.ofReflectsConeTerminal` is the reflection.

A cone also gives a diagram of arrows. The functor `Cone.toStructuredArrow c : J ⥤ StructuredArrow c.pt F` sends $j$ to the leg $c.\pi_j$, and `Cone.toUnder c` sends it to an object of `Under c.pt`. For a chosen limit, `limit.toStructuredArrow F` and `limit.toUnder F` are the same constructions. The cocone forms are `Cocone.toCostructuredArrow` and `Cocone.toOver`, with `colimit.toOver F`. The cone `Cone.toStructuredArrowCone` lifts a cone over $F$ to a cone over the diagram of structured arrows.

#### Weak limits

**Definition.** A cone $c$ over $F$ is a weak limit if each cone $s$ over $F$ has at least one map of cones $s \to c$.

The structure `IsWeakLimit c` holds a chosen lift `IsWeakLimit.lift` and the equation `IsWeakLimit.fac`, but no uniqueness. A limit is a weak limit, `IsLimit.isWeakLimit`. The classes `HasWeakLimit F` and `HasWeakLimitsOfShape J C` say that weak limits exist, and the instance `instHasWeakLimitOfHasLimit` gives one from a limit. A chosen weak limit is `weakLimit F`, with the legs `weakLimit.π F j` and the lift `weakLimit.lift`.

**Proposition.** If $F$ has a limit $t$, then $t.\mathrm{pt}$ is a retract of the point of each weak limit $t'$.

*Proof sketch.* The weak property of $t'$ gives a map of cones $t \to t'$. The limit property of $t$ gives a map of cones $t' \to t$. The composite $t \to t' \to t$ is a map of cones from $t$ to itself, so it is the identity, by the uniqueness for the limit $t$. $\square$

The Lean form is `IsWeakLimit.retractOfIsLimit`. A right adjoint between cone categories preserves weak limits, `IsWeakLimit.ofRightAdjoint`. Weak limits are not unique and not functorial, so there is no functor that sends a diagram to a chosen weak limit.

The special shapes have their own names. The weak equalizer of $f, g : X \to Y$ is `weakEqualizer f g` with the map `weakEqualizer.ι f g`, the class `HasWeakEqualizers C` and the lift `weakEqualizer.lift`. The weak kernel is `weakKernel f`, with zero morphisms, and `weakEqualizer_as_weakKernel` says that the weak equalizer of $f$ and $0$ is a weak kernel. The weak pullback is `weakPullback f g` with `weakPullback.fst`, `weakPullback.snd` and `weakPullback.lift`, and `weakPullback.exists_lift` states the weak property.

Two results build weak limits from others. A category with binary products and weak equalizers has weak pullbacks, `hasWeakPullbacks_of_hasBinaryProducts_of_hasWeakEqualizers`, by the same construction as for pullbacks. In a preadditive category, weak equalizers and weak kernels exist together, `Preadditive.hasWeakEqualizers_of_hasWeakKernels` and `Preadditive.hasWeakKernel_of_hasWeakEqualizer`, because the equalizer of $f$ and $g$ is the kernel of $f - g$.

#### Limits in over categories defined by a property of maps

Let `P : MorphismProperty T` and let $X$ be an object of $T$. The category `P.Over ⊤ X` has the objects of `Over X` whose structure map has the property $P$, with all maps over $X$. The module `Mathlib.CategoryTheory.Limits.MorphismProperty` computes its limits.

- If $P$ contains the identities, the identity of $X$ is a terminal object, `MorphismProperty.Over.mkIdTerminal`.
- Let $T$ have pullbacks, let $P$ be stable under base change and composition, and let $P$ satisfy `P.HasOfPostcompProperty P` (the class `MorphismProperty.HasOfPostcompProperty`): if $g \circ f$ and $g$ have the property, then $f$ has it. Then `P.Over ⊤ X` has pullbacks, `MorphismProperty.Over.hasPullbacks`, computed in $T$.
- If $P$ also contains the identities, so that it is in the class `MorphismProperty.IsMultiplicative`, then `P.Over ⊤ X` has finite limits, `MorphismProperty.Over.hasFiniteLimits`, and the forgetful functor to `Over X` preserves them, `MorphismProperty.Over.instPreservesFiniteLimitsTopOverForget`.

For a general comma category, `MorphismProperty.Comma.forgetCreatesLimitsOfShapeOfClosed` gives the creation of limits by the forgetful functor when the objects with the property are closed under the limits. The dual results for `P.Under ⊤ X` use pushouts and `MorphismProperty.Under.mkIdInitial`.

#### Maps between filtered colimits

Let $D : I \to C$ and $D' : I' \to C$ be filtered diagrams with colimit cocones $c$ and $c'$, and let $f : c.\mathrm{pt} \to c'.\mathrm{pt}$. A natural transformation between the diagrams induces such a map, but not every map is of this form for the given diagrams.

**Theorem.** Suppose that for each $i$, the functor $\mathrm{Hom}(D(i), -)$ preserves the colimit of $D'$. Then there are a filtered category $K$, final functors $G : K \to I$ and $G' : K \to I'$, and a natural transformation $g : D \circ G \to D' \circ G'$ that induces $f$.

The Lean form is `exists_eq_isColimitMap_of_preservesColimit_coyoneda`, and the dual for cofiltered limits is `exists_eq_isLimitMap_of_preservesColimit_yoneda`. The condition holds when each $D(i)$ is a compact object and the diagrams are small enough. This result is used for ind-objects and pro-objects, where maps between formal colimits are computed from maps of diagrams.

#### The Yoneda embedding and colimits of presheaves

Let `F : J ⥤ Cᵒᵖ ⥤ Type v` be a diagram of presheaves. For an object $X$ of $C$, the Yoneda lemma gives $\mathrm{Hom}(y X, \operatorname{colim} F) \cong (\operatorname{colim} F)(X)$, and colimits of presheaves are computed at each object. So $\mathrm{Hom}(yX, -)$ preserves the colimit of $F$. The isomorphism of functors of $X$ is `yonedaYonedaColimit F`, and the preservation is the instance `instPreservesColimitFunctorOppositeTypeObjCoyonedaOpYoneda`.

#### Actions as diagrams

A monoid $M$ is a category `SingleObj M` with one object, and a functor `J : SingleObj M ⥤ Type u` is a type with an action of $M$, the instance `SingleObj.instMulActionObjSingleObjStar`. A cone over $J$ with point the one-element type is a fixed point of the action. **Proposition.** Let $X$ be the type of $J$ at the one object.

1. For a monoid $M$, the limit of $J$ is in bijection with the set of fixed points of $M$ in $X$.
2. For a group $G$, the colimit of $J$ is in bijection with the set of orbits of $G$ in $X$.

*Proof.* (1) The limit of a functor to types is its set of sections. A section is one element $x \in X$ with $m \cdot x = x$ for each $m$, so it is a fixed point. (2) The colimit of a functor to types is the quotient of $X$ by the equivalence relation generated by $x \sim m \cdot x$. For a group, the relation that holds when $y = g \cdot x$ for some $g$ is already an equivalence relation, since $G$ has inverses. Its classes are the orbits. $\square$

The Lean forms are `SingleObj.Types.limitEquivFixedPoints J`, an equivalence with `MulAction.fixedPoints`, and `SingleObj.Types.colimitEquivQuotient J`, an equivalence with `MulAction.orbitRel.Quotient`.

#### Common errors

1. `IsWeakLimit.lift` is a choice, so lemmas about limits that use uniqueness do not apply. Two maps to a weak limit with the same composites need not be equal.
2. `MorphismProperty.Over.hasPullbacks` needs three conditions on $P$: stability under base change, stability under composition, and `MorphismProperty.HasOfPostcompProperty`. Without composition, the structure map of a pullback, a composite, need not have the property.
3. `SingleObj.Types.colimitEquivQuotient` needs a group. For a monoid, the colimit is the quotient by the equivalence relation generated by $x \sim m \cdot x$, and this relation is not described by orbits.

### Exercises

1. (A) Show that a limit cone over $F$ is a terminal object of `Cone F`.
2. (A) Compute the limit and the colimit of the action of a group $G$ on itself by left multiplication.
3. (B) Prove that a limit is a retract of each weak limit of the same diagram.
4. (B) In a preadditive category, prove that a weak kernel of $f - g$ is a weak equalizer of $f$ and $g$.
5. (B) Build weak pullbacks from binary products and weak equalizers.
6. (C) Prove that a right adjoint between two categories of cones sends weak limits to weak limits.

### Reference

<?reference?>
