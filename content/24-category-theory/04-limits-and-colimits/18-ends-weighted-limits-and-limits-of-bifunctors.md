---
title: Ends, weighted limits and limits of bifunctors
kind: api
modules:
  - Mathlib.CategoryTheory.Limits.Shapes.End
  - Mathlib.CategoryTheory.Limits.Chosen.End
  - Mathlib.CategoryTheory.Limits.Types.End
  - Mathlib.CategoryTheory.Limits.Fubini
  - Mathlib.CategoryTheory.Limits.Bicones
  - Mathlib.CategoryTheory.Limits.Preserves.Bifunctor
  - Mathlib.CategoryTheory.Limits.Preserves.BifunctorCokernel
  - Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj
  - Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit
  - Mathlib.CategoryTheory.Limits.Weighted.PreservesLimit
explains:
  E2: [CategoryTheory.Limits.end_, CategoryTheory.Limits.coend, CategoryTheory.Limits.ChosenEndsOfShape, CategoryTheory.Limits.Types.coendRel, CategoryTheory.Limits.limitUncurryIsoLimitCompLim, CategoryTheory.Limits.limitFlipCompLimIsoLimitCompLim, CategoryTheory.Limits.PreservesLimit₂, CategoryTheory.Functor.leibnizPushout, CategoryTheory.Limits.WeightedCone, CategoryTheory.Limits.weightedLim]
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

## Ends, weighted limits and limits of bifunctors

### Overview

This section is about limits of diagrams with two variables. An end is a limit of a functor $F : J^{\mathrm{op}} \times J \to C$ that uses only the diagonal values $F(j, j)$. Natural transformations are the main example: the set of natural transformations between two functors is the end of the bifunctor $(i, j) \mapsto \mathrm{Hom}(G(i), H(j))$. A coend is the dual, and Section 8 of Chapter 5 uses coends to compose profunctors.

The other topics are limits over a product $J \times K$, which can be computed one variable at a time, the preservation of limits by a functor of two variables, and the Leibniz constructions of a bifunctor, which are used in homotopy theory. The section ends with weighted limits in the form without enrichment: a limit of $F : J \to C$ in which each object $j$ has a set $W(j)$ of copies.

### The library around it

#### Ends and coends

Let `F : Jᵒᵖ ⥤ J ⥤ C`. A wedge over $F$ is an object $X$ with maps $\pi_j : X \to F(j, j)$ such that for each $f : i \to j$ the two composites $X \to F(i, j)$ agree, one through $F(i, f)$ and one through $F(f, j)$. In Mathlib a wedge is a multifork, `Wedge F := Multifork (multicospanIndexEnd F)`. The multicospan has the objects of $J$ on the left and the arrows of $J$ on the right, `multicospanShapeEnd J`, and its index `multicospanIndexEnd F` sends $j$ to $F(j, j)$ and an arrow $f : i \to j$ to $F(i, j)$. So the end is a multiequalizer, the shape of Section 9.

| Lean name | Role |
|---|---|
| `Wedge.mk` | build a wedge from a point and maps $\pi_j$ |
| `Wedge.condition` | the two composites agree |
| `Wedge.IsLimit.lift` | the map to a limit wedge |
| `HasEnd F` | the multiequalizer exists |
| `end_ F` | the end, written $\int_j F(j, j)$ |
| `end_.π F j` | the projection to $F(j, j)$ |
| `end_.lift` | the map to the end from a family that satisfies the condition |
| `end_.hom_ext` | two maps to the end are equal if they agree after each `end_.π` |
| `end_.map` | the map of ends of a natural transformation |
| `endFunctor` | the end as a functor of $F$ |

The dual names are `Cowedge`, `HasCoend`, `coend`, `coend.ι`, `coend.desc`, `coend.hom_ext`, `coend.map` and `coendFunctor`. The Lean name is `end_`, not `end`, because `end` is a keyword of Lean.

The classes `ChosenEndsOfShape J C` and `ChosenCoendsOfShape J C` hold a chosen end or coend of each functor of shape $J$, with no use of choice from `HasEnd`. They give `chosenEnd`, `chosenEnd.π`, `chosenEnd.lift` and `chosenEndFunctor`, with the same lemmas as above. The abbreviations `ChosenEnds C` and `ChosenCoends C` quantify over the shapes.

#### Ends and coends of types

**Proposition.** For `F : Jᵒᵖ ⥤ J ⥤ Type`, the end of $F$ is the set of families $(x_j)_{j}$ with $x_j \in F(j, j)$ such that $F(i, f)(x_i) = F(f, j)(x_j)$ for each $f : i \to j$.

*Proof sketch.* A wedge with point the one-element set is a family of this form. A wedge with point $X$ is a function from $X$ to these families, since the condition holds at each element. So the families form a limit wedge. $\square$

The Lean definition is `Types.end_ F`, a subtype of the product, with the wedge `Types.wedge F` and its limit property `Types.wedgeIsLimit F`. The coend `Types.coend F` is the quotient of the sigma type $\Sigma_j F(j, j)$ by the relation `Types.coendRel F`. The lemma `Types.coendRel_iff` states the relation: $\langle j, x\rangle$ and $\langle j', x'\rangle$ are related if there are $f : j \to j'$ and $y \in F(j', j)$ with $F(f, j)(y) = x$ and $F(j', f)(y) = x'$. The instances `instChosenEndsType` and `instChosenCoendsType` make these the chosen ends and coends of types, and `Types.chosenEnd_def` and `Types.chosenCoend_def` unfold them.

#### Limits over a product category

**Theorem.** Let `F : J ⥤ K ⥤ C` and let $C$ have limits of shape $K$. Then the limit of the uncurried functor $J \times K \to C$ is the limit over $J$ of the limits over $K$:
$$\lim_{(j, k)} F(j, k) \cong \lim_j \lim_k F(j, k).$$

*Proof sketch.* A cone over the uncurried functor with point $X$ is a family of maps $X \to F(j, k)$, natural in $j$ and in $k$. For a fixed $j$ these maps form a cone over $F(j, -)$, so they factor through $\lim_k F(j, k)$. The factored maps are natural in $j$, so they form a cone over $j \mapsto \lim_k F(j, k)$. These steps are bijective, and they send limit cones to limit cones. $\square$

The isomorphism is `limitUncurryIsoLimitCompLim F`, and for a functor $G$ on $J \times K$ it is `limitIsoLimitCurryCompLim G`. The instance `instHasLimitProd` gives the limit of $G$ from the limit of the curried functor. With limits of both shapes, the order of the two limits does not matter, `limitFlipCompLimIsoLimitCompLim F`, and `limitCurrySwapCompLimIsoLimitCurryCompLim` is the form for $G$. The proof uses the structure `DiagramOfCones F`, a functorial choice of a cone over each $F(j, -)$, and the cone `coneOfConeUncurry`, whose limit property is `coneOfConeUncurryIsLimit`. The colimit names have `colim` in place of `lim`, for example `colimitUncurryIsoColimitCompColim` and `colimitFlipCompColimIsoColimitCompColim`.

#### Bicones

For a category $J$, the category `Bicone J` has the objects of $J$ and two new objects `Bicone.left` and `Bicone.right`, each with one map to each object of $J$. A diagram on `Bicone J` is a diagram on $J$ with two cones over it. The functor `biconeMk F c₁ c₂` builds it from two cones. The instance `biconeFinCategory` makes `Bicone J` finite when $J$ is finite. The construction is used for flat functors.

#### Bifunctors and limits

Let `G : C₁ ⥤ C₂ ⥤ C`, and let $K_1$ and $K_2$ be diagrams of shapes $J_1$ and $J_2$. The class `PreservesLimit₂ K₁ K₂ G` says that the uncurried functor $C_1 \times C_2 \to C$ sends the limit of $K_1 \times K_2$ to a limit. The cone is `Functor.mapCone₂ G c₁ c₂`, with point $G(c_1, c_2)$. The isomorphism `PreservesLimit₂.isoObjConePointsOfIsLimit` identifies $G(\lim K_1, \lim K_2)$ with $\lim_{(j_1, j_2)} G(K_1(j_1), K_2(j_2))$. The instance `PreservesLimit₂.of_preservesLimits_in_each_variable` proves the class when $G$ preserves the limit of $K_1$ in the first variable and the limit of $K_2$ in the second variable. The dual class is `PreservesColimit₂`.

The module `Mathlib.CategoryTheory.Limits.Preserves.BifunctorCokernel` has a related result with zero morphisms. For cokernel coforks $c_1$ of $f_1 : X_1 \to Y_1$ and $c_2$ of $f_2 : X_2 \to Y_2$, the cofork `CokernelCofork.mapBifunctor` has the point $G(c_1, c_2)$ and is a cokernel of the map from $G(X_1, Y_2) \amalg G(Y_1, X_2)$ to $G(Y_1, Y_2)$. The proof is `CokernelCofork.isColimitMapBifunctor`, and it needs the preservation of the cokernels in each variable.

#### Leibniz constructions

Let `F : C₁ ⥤ C₂ ⥤ C₃` and let $f_1 : X_1 \to Y_1$ and $f_2 : X_2 \to Y_2$. The square of the four values $F(X_1, X_2)$, $F(Y_1, X_2)$, $F(X_1, Y_2)$ and $F(Y_1, Y_2)$ commutes. A structure `F.PushoutObjObj f₁ f₂` holds a pushout of the first three values, and its map `ι` goes from the pushout to $F(Y_1, Y_2)$. With pushouts in $C_3$, `PushoutObjObj.ofHasPushout F f₁ f₂` uses the chosen pushout, and its map is the pushout product of $f_1$ and $f_2$. The bifunctor of these maps is `F.leibnizPushout : Arrow C₁ ⥤ Arrow C₂ ⥤ Arrow C₃`. For the product of sets, the pushout product of two inclusions $A \subseteq X$ and $B \subseteq Y$ is the inclusion of $A \times Y \cup X \times B$ in $X \times Y$.

The dual structure for `G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂` is `PullbackObjObj`, with the map `π` and the bifunctor `G.leibnizPullback`. A two-variable adjunction `F ⊣₂ G` gives a two-variable adjunction of the Leibniz bifunctors, `Functor.leibnizAdjunction`. The structures `PushoutObjObj.ofIsInitialLeft` and `PullbackObjObj.ofIsTerminal` handle a map out of an initial object or into a terminal object, where the pushout is the other value.

#### Weighted limits

Let `W : J ⥤ Type w` be a weight and let `F : J ⥤ C`. The category of elements of $W$ has the pairs $(j, x)$ with $x \in W(j)$. The weighted limit of $F$ is the limit of the composite of the projection $(j, x) \mapsto j$ with $F$. So a weighted cone `WeightedCone W F` is a cone over this composite, and `HasWeightedLimit W F` is a `HasLimit`. The object is `W.weightedLimObjObj F`, and `WeightedCone.IsLimit.iso` identifies it with the point of each limit weighted cone. The functor `weightedLim` sends a weight and a diagram to the weighted limit, contravariant in the weight.

The weight `coyoneda.obj (op j)` gives back the value at $j$: the category of elements of $\mathrm{Hom}(j, -)$ has an initial object $(j, \mathrm{id})$, so the limit is $F(j)$. The Lean forms are `WeightedCone.isLimitCoyoneda F j` and the isomorphism `weightedLimObjCoyonedaObjIso j` with evaluation at $j$.

The module `Mathlib.CategoryTheory.Limits.Weighted.PreservesLimit` proves two facts. In the variable $F$, the weighted limit preserves limits when $C$ has them, the instance `Functor.weightedLimObj.preservesLimit`. In the variable $W$, it sends colimits of weights to limits, the instance `Functor.instPreservesLimitsOfShapeOppositeTypeFlipWeightedLimOfHasLimitsOfShape` and its relatives. Together with the case of `coyoneda`, the second fact computes each weighted limit as a limit of values of $F$, because each weight is a colimit of representable functors.

#### Common errors

1. Write `end_ F`, not `end F`. The word `end` closes a section or a namespace in Lean, so the parser does not read it as a name.
2. The end needs a functor `Jᵒᵖ ⥤ J ⥤ C`, with the opposite in the first variable. A functor `J ⥤ Jᵒᵖ ⥤ C` must be flipped first with `Functor.flip`.
3. `limitUncurryIsoLimitCompLim` needs `HasLimitsOfShape K C` for the inner variable. Without it the composite `F ⋙ lim` is not defined.

### Exercises

1. (A) Show that the end of the bifunctor $(i, j) \mapsto \mathrm{Hom}(G(i), H(j))$ in types is the set of natural transformations from $G$ to $H$.
2. (A) Compute the end and the coend of a functor $J^{\mathrm{op}} \times J \to C$ when $J$ is a discrete category.
3. (B) Prove that the limit over $J \times K$ is the limit over $J$ of the limits over $K$.
4. (B) Show that the pushout product of the inclusions $\{0\} \subseteq [0, 1]$ and $\{0, 1\} \subseteq [0, 1]$, for the product of sets, has the image of three sides of the square.
5. (B) Prove that the limit of $F$ weighted by $\mathrm{Hom}(j, -)$ is $F(j)$.
6. (C) Prove that a functor of two variables that preserves limits in each variable sends the limit of $K_1 \times K_2$ to a limit.

### Reference

<?reference?>
