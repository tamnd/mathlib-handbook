---
title: Monoidal actions
kind: api
modules:
  - Mathlib.CategoryTheory.Monoidal.Action.Basic
  - Mathlib.CategoryTheory.Monoidal.Action.End
  - Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
  - Mathlib.CategoryTheory.Monoidal.Action.Opposites
explains:
  E2: [CategoryTheory.MonoidalCategory.MonoidalLeftAction, CategoryTheory.MonoidalCategory.MonoidalRightAction, CategoryTheory.MonoidalCategory.MonoidalLeftActionStruct, CategoryTheory.MonoidalCategory.MonoidalLeftAction.curriedAction, CategoryTheory.MonoidalCategory.MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor, CategoryTheory.MonoidalCategory.MonoidalLeftAction.curriedActionMop, CategoryTheory.MonoidalCategory.endofunctorMonoidalCategory.evaluationRightAction, CategoryTheory.Functor.LaxLeftLinear, CategoryTheory.Functor.LeftLinear, CategoryTheory.MonoidalCategory.MonoidalLeftAction.oppositeLeftAction]
  E1: auto
families: []
requires: [V24.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Monoidal actions

### Overview

A monoid $M$ acts on a set $X$ by a map $M \times X \to X$ that is associative and unital. A monoidal category $C$ acts on a category $D$ by a functor $C \times D \to D$, written $(c, d) \mapsto c \odot d$, together with natural isomorphisms $(c \otimes c') \odot d \cong c \odot (c' \odot d)$ and $\mathbb{1} \odot d \cong d$. These isomorphisms must satisfy the same pentagon and triangle conditions as the associator and the unitors of a monoidal category.

Actions occur in many places. A monoidal category acts on itself by the tensor product. The category $C \to C$ of endofunctors acts on $C$ by evaluation. A ring $R$ gives the monoidal category of $R$-bimodules, which acts on the category of left $R$-modules. A closed monoidal category acts on each category that is tensored over it.

The library has left and right actions as type classes, the equivalence between actions and monoidal functors to endofunctors, the functors that are compatible with an action, and the actions of the opposite and the monoidal opposite. This section gives the definitions and the main constructions of the four modules.

### The library around it

#### Left and right actions

Let $C$ be a monoidal category and $D$ a category. The class `CategoryTheory.MonoidalCategory.MonoidalLeftActionStruct` holds the data of a left action. Its fields are the object map `CategoryTheory.MonoidalCategory.MonoidalLeftActionStruct.actionObj`, written $c \odot_l d$; the two whiskerings `CategoryTheory.MonoidalCategory.MonoidalLeftActionStruct.actionHomLeft` and `CategoryTheory.MonoidalCategory.MonoidalLeftActionStruct.actionHomRight`, for a map in $C$ and a map in $D$; the map on pairs of maps; the associativity isomorphism `CategoryTheory.MonoidalCategory.MonoidalLeftActionStruct.actionAssocIso`; and the unit isomorphism `CategoryTheory.MonoidalCategory.MonoidalLeftActionStruct.actionUnitIso`. The notation is scoped in the namespace `CategoryTheory.MonoidalCategory.MonoidalLeftAction`.

The class `CategoryTheory.MonoidalCategory.MonoidalLeftAction` extends the data with the axioms. They are the same as the axioms of `CategoryTheory.MonoidalCategory`: the two whiskerings give the map on pairs, the functor laws hold, the isomorphisms are natural, and three coherence equations hold. The pentagon equation is `CategoryTheory.MonoidalCategory.MonoidalLeftAction.associator_actionHom`:
$$((c_1 \otimes c_2) \otimes c_3) \odot d \to (c_1 \otimes (c_2 \otimes c_3)) \odot d \to c_1 \odot ((c_2 \otimes c_3) \odot d) \to c_1 \odot (c_2 \odot (c_3 \odot d))$$
is equal to the composite of the two associativity isomorphisms through $(c_1 \otimes c_2) \odot (c_3 \odot d)$. Two more equations relate the left and right unitors of $C$ to the unit isomorphism of the action. Most of the axioms have a default proof by automation, so a new instance often gives only the data.

The class `CategoryTheory.MonoidalCategory.MonoidalRightAction` is the mirror image. The object map is written $d \odot_r c$, and the associativity isomorphism is $d \odot_r (c \otimes c') \cong (d \odot_r c) \odot_r c'$.

**Example.** The instance `CategoryTheory.MonoidalCategory.selfLeftAction` makes $C$ act on itself on the left by $c \odot_l d = c \otimes d$. The associativity isomorphism is the associator and the unit isomorphism is the left unitor. The right action `CategoryTheory.MonoidalCategory.selfRightAction` uses the tensor product on the other side and the right unitor.

From an action, the library builds the curried functor `CategoryTheory.MonoidalCategory.MonoidalLeftAction.curriedAction`, of type `C ⥤ D ⥤ D`, that sends $c$ to the functor $c \odot_l -$. The two partial functors are `CategoryTheory.MonoidalCategory.MonoidalLeftAction.actionLeft` and `CategoryTheory.MonoidalCategory.MonoidalLeftAction.actionRight`. The associativity and unit isomorphisms become the natural isomorphisms `CategoryTheory.MonoidalCategory.MonoidalLeftAction.actionAssocNatIso` and `CategoryTheory.MonoidalCategory.MonoidalLeftAction.actionUnitNatIso`.

#### Actions as monoidal functors

For a monoid $M$ and a set $X$, an action of $M$ on $X$ is the same as a monoid map from $M$ to the monoid of functions $X \to X$. The categorical statement replaces the monoid of functions by the monoidal category of endofunctors of Section 5.

**Theorem.** Let $C$ be a monoidal category and $D$ a category. A right action of $C$ on $D$ makes the curried functor $C \to (D \to D)$ a monoidal functor. Conversely, a monoidal functor $F : C \to (D \to D)$ gives a right action with $d \odot_r c = F(c)(d)$. The two constructions are inverse up to isomorphism.

*Proof sketch.* In the endofunctor category of the library, $G \otimes H$ is the composite $G ⋙ H$, that is, first $G$ and then $H$. For a right action, $(-\odot_r c) ⋙ (-\odot_r c')$ sends $d$ to $(d \odot_r c) \odot_r c'$, and the associativity isomorphism of the action identifies it with $d \odot_r (c \otimes c')$. This is the tensor isomorphism of the functor. The unit isomorphism of the action gives the unit isomorphism of the functor. The axioms of a monoidal functor are the coherence axioms of the action, read one object $d$ at a time. In the other direction, the tensor isomorphisms of $F$ give the associativity isomorphisms of the action. $\square$

The monoidal instance on the curried functor of a right action is `CategoryTheory.MonoidalCategory.MonoidalRightAction.curriedActionMonoidal`. The converse is the definition `CategoryTheory.MonoidalCategory.MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor`, and the isomorphism between the curried functor of this action and $F$ is `CategoryTheory.MonoidalCategory.MonoidalRightAction.curriedActionActionOfMonoidalFunctorToEndofunctorIso`.

A left action goes the other way: $c \odot_l (c' \odot_l d)$ applies $c'$ first. So the monoidal functor of a left action has values in the monoidal opposite of $D \to D$. This functor is `CategoryTheory.MonoidalCategory.MonoidalLeftAction.curriedActionMop`, its monoidal instance is `CategoryTheory.MonoidalCategory.MonoidalLeftAction.curriedActionMopMonoidal`, and the converse is `CategoryTheory.MonoidalCategory.MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop`.

**Example.** The identity functor of $C \to C$ is monoidal, so it gives a right action of $C \to C$ on $C$. This is the scoped instance `CategoryTheory.MonoidalCategory.endofunctorMonoidalCategory.evaluationRightAction`, with $c \odot_r F = F(c)$. Many texts call evaluation a left action. The library calls it a right action because its tensor product of endofunctors is the monoidal opposite of the usual one.

#### Linear functors

Let $C$ act on the left on two categories $D$ and $D'$. A functor $F : D \to D'$ is compatible with the actions when it comes with maps $c \odot_l F(d) \to F(c \odot_l d)$ that respect the associativity and unit isomorphisms. This is the same idea as a lax monoidal functor, and the library uses the same names.

The class `CategoryTheory.Functor.LaxLeftLinear` holds the lineator `CategoryTheory.Functor.LaxLeftLinear.μₗ`, a family of maps $c \odot_l F(d) \to F(c \odot_l d)$. Its axioms are naturality in $c$ and in $d$, an associativity condition with the isomorphisms of both actions, and a unit condition. The class `CategoryTheory.Functor.OplaxLeftLinear` holds maps in the other direction, $F(c \odot_l d) \to c \odot_l F(d)$. The class `CategoryTheory.Functor.LeftLinear` extends both and asks that the two families are inverse. Then `CategoryTheory.Functor.LeftLinear.μₗIso` is the isomorphism $c \odot_l F(d) \cong F(c \odot_l d)$.

The right versions are `CategoryTheory.Functor.LaxRightLinear`, `CategoryTheory.Functor.OplaxRightLinear` and `CategoryTheory.Functor.RightLinear`.

**Example.** Let $C$ act on itself on the left, and let $X$ be an object of $C$. The functor $- \otimes X$ is left linear: the lineator $c \otimes (d \otimes X) \to (c \otimes d) \otimes X$ is the inverse of the associator. The associativity condition is the pentagon equation.

#### Opposites and monoidal opposites

The module `Mathlib.CategoryTheory.Monoidal.Action.Opposites` moves actions between the two sides and to opposite categories. The docstring says that the constructions are not instances, to avoid instance loops; use them as local instances.

1. A right action of $C^{\mathrm{mop}}$ on $D$ is the same as a left action of $C$ on $D$. The left action is `CategoryTheory.MonoidalCategory.MonoidalLeftAction.leftActionOfMonoidalOppositeRightAction`. The mirror construction is `CategoryTheory.MonoidalCategory.MonoidalRightAction.rightActionOfMonoidalOppositeLeftAction`.
2. A right action of $C$ on $D$ gives a left action of $C^{\mathrm{mop}}$ on $D$, by `CategoryTheory.MonoidalCategory.MonoidalLeftAction.monoidalOppositeLeftAction`. A left action of $C$ gives a right action of $C^{\mathrm{mop}}$, by `CategoryTheory.MonoidalCategory.MonoidalRightAction.monoidalOppositeRightAction`.
3. A left action of $C$ on $D$ gives a left action of $C^{\mathrm{op}}$ on $D^{\mathrm{op}}$, by `CategoryTheory.MonoidalCategory.MonoidalLeftAction.oppositeLeftAction`. The object map is the same, and the maps are reversed. The converse is `CategoryTheory.MonoidalCategory.MonoidalLeftAction.leftActionOfOppositeLeftAction`. The right versions are `CategoryTheory.MonoidalCategory.MonoidalRightAction.oppositeRightAction` and `CategoryTheory.MonoidalCategory.MonoidalRightAction.rightActionOfOppositeRightAction`.

In item 2, the order of the tensor product changes and the order of the action changes, so the associativity isomorphism keeps its form. In item 3, the order stays the same and only the direction of the maps changes.

#### Common errors

1. The action of $C \to C$ on $C$ is a right action and a scoped instance. Write `open CategoryTheory.MonoidalCategory.endofunctorMonoidalCategory` to use it, and write $c \odot_r F$, not $F \odot_l c$.
2. The opposite constructions are definitions. Two of them can make a loop if both are local instances in one proof. Add only the one that the proof needs.
3. `CategoryTheory.Functor.LaxLeftLinear` takes the acting category $C$ as an explicit argument, in the form `F.LaxLeftLinear C`. Lean cannot infer $C$ from $F$, because many categories can act on $D$.

### Exercises

1. (A) Write the associativity isomorphism of the self left action and check that the pentagon condition of the action is the pentagon of $C$.
2. (A) For a monoid $M$ viewed as a discrete monoidal category and a set $X$ viewed as a discrete category, show that a left action of $M$ on $X$ is an action of the monoid $M$ on the set $X$.
3. (B) Show that the curried functor of the right action `CategoryTheory.MonoidalCategory.endofunctorMonoidalCategory.evaluationRightAction` is isomorphic to the identity functor of $C \to C$.
4. (B) Let $C$ act on itself on the left. Show that a left linear functor $F : C \to C$ with $F(\mathbb{1}) \cong X$ satisfies $F(c) \cong c \otimes X$ for each $c$.
5. (B) Show that the composite of two lax left linear functors is lax left linear, and write the lineator.
6. (C) Let $C$ be braided. Use the braiding to make the self left action into a right action, and show that it is isomorphic to `CategoryTheory.MonoidalCategory.selfRightAction`.

### Reference

<?reference?>
