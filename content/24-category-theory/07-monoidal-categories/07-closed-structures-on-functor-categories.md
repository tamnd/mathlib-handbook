---
title: Closed structures on functor categories
kind: api
modules:
  - Mathlib.CategoryTheory.Monoidal.Closed.Braided
  - Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
  - Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying
  - Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Basic
  - Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Complete
  - Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
  - Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
explains:
  E2: [CategoryTheory.MonoidalClosed.enrichedCategorySelf, CategoryTheory.MonoidalClosed.enrichedOrdinaryCategorySelf, CategoryTheory.MonoidalClosed.ihomCurryIso, CategoryTheory.MonoidalClosed.FunctorCategory.homEquiv, CategoryTheory.MonoidalClosed.FunctorCategory.monoidalClosed, CategoryTheory.Functor.functorCategoryMonoidalClosed, CategoryTheory.Functor.closedIhom, CategoryTheory.Functor.monoidalClosed, CategoryTheory.FunctorToTypes.rightAdj, CategoryTheory.FunctorToTypes.monoidalClosed]
  E1: auto
families: []
requires: [V24.C03, V24.C04, V24.C05, V24.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Closed structures on functor categories

### Overview

Section 2 defines a closed monoidal category: each functor $A \otimes -$ has a right adjoint $[A, -]$, the internal hom. This section collects the general facts about internal homs and the theorems that make a functor category closed.

Three general facts come first. In a closed monoidal category, $[A, B]$ is a hom object, and composition makes the category enriched over itself. The internal hom is curried: $[X \otimes Y, Z] \cong [Y, [X, Z]]$. In a braided category, $- \otimes A$ is also a left adjoint, and $[-, A]$ sends colimits to limits.

Then come four results on the pointwise monoidal structure of Section 5 on $J \to C$, for a closed monoidal $C$. The functor category is closed when $C$ has the ends that give the internal hom. It is also closed when $C$ has enough limits, by an argument with comonads. It is closed with a simple formula when $J$ is a groupoid. And the functors to types are closed with an explicit internal hom.

### The library around it

#### Three facts on internal homs

Let $C$ be a monoidal closed category. The scoped instance `CategoryTheory.MonoidalClosed.enrichedCategorySelf` makes $C$ a category enriched over $C$ in the sense of Section 3, with the hom object $(\mathrm{ihom}\ X).\mathrm{obj}\ Y$, the identity `CategoryTheory.MonoidalClosed.id` and the composition `CategoryTheory.MonoidalClosed.comp`. The scoped instance `CategoryTheory.MonoidalClosed.enrichedOrdinaryCategorySelf` says that the underlying category of this enrichment is $C$: the maps $\mathbb{1} \to [X, Y]$ correspond to the maps $X \to Y$ by currying. Both are scoped, because a category such as simplicial sets can have another enrichment over itself; write `open CategoryTheory.MonoidalClosed` to use them.

**Proposition (Internal currying).** For objects $x$, $y$, $z$ of $C$ there is an isomorphism $[x \otimes y, z] \cong [y, [x, z]]$, natural in the three objects.

*Proof.* For each object $T$, the adjunctions give bijections
$$\mathrm{Hom}(T, [x \otimes y, z]) \cong \mathrm{Hom}((x \otimes y) \otimes T, z) \cong \mathrm{Hom}(x \otimes (y \otimes T), z) \cong \mathrm{Hom}(y \otimes T, [x, z]) \cong \mathrm{Hom}(T, [y, [x, z]]),$$
where the middle step is the associator. They are natural in $T$, so the Yoneda lemma gives the isomorphism. $\square$

The maps of the isomorphism are `CategoryTheory.MonoidalClosed.ihomCurry` and `CategoryTheory.MonoidalClosed.ihomUncurry`, and the isomorphism is `CategoryTheory.MonoidalClosed.ihomCurryIso`. The library builds the maps directly from `CategoryTheory.MonoidalClosed.curry` and `CategoryTheory.MonoidalClosed.uncurry` and the evaluation, and proves the two inverse laws `CategoryTheory.MonoidalClosed.ihomCurry_ihomUncurry` and `CategoryTheory.MonoidalClosed.ihomUncurry_ihomCurry`.

Now let $C$ also be braided. The braiding gives $A \otimes - \cong - \otimes A$, so $- \otimes A$ is a left adjoint too, by `CategoryTheory.ihom.instIsLeftAdjointTensorRightOfClosed`. The functor $X \mapsto [X, A]$ from $C^{\mathrm{op}}$ to $C$ is `CategoryTheory.MonoidalClosed.internalHom.flip.obj A`. It preserves all limits, so it sends colimits of $C$ to limits, by the instance `CategoryTheory.ihom.instPreservesLimitsOfShapeOppositeObjFunctorFlipInternalHom`. For example $[X \sqcup Y, A] \cong [X, A] \times [Y, A]$.

#### Functor categories by ends

Let $J$ be a category and $C$ a monoidal closed category. The internal hom of two functors $F_1, F_3 : J \to C$ should be the functor whose value at $j$ is the object of natural transformations from $F_1$ to $F_3$ restricted to the objects under $j$:
$$[F_1, F_3](j) = \int_{(k, j \to k)} [F_1(k), F_3(k)].$$
This is the functor `CategoryTheory.Enriched.FunctorCategory.functorEnrichedHom C F₁ F₃` of Section 3, built from the enriched hom of the restrictions along `CategoryTheory.Under.forget j`. It exists when the ends exist, the condition `CategoryTheory.Enriched.FunctorCategory.HasEnrichedHom`.

**Theorem.** If all the ends exist, then for $F_1, F_2, F_3 : J \to C$ there is a bijection between the natural transformations $F_1 \otimes F_2 \to F_3$ and the natural transformations $F_2 \to [F_1, F_3]$, natural in $F_2$ and $F_3$. So `J ⥤ C` is monoidal closed.

The bijection is `CategoryTheory.MonoidalClosed.FunctorCategory.homEquiv`, the adjunction is `CategoryTheory.MonoidalClosed.FunctorCategory.adj`, and the closed structure is the scoped instance `CategoryTheory.MonoidalClosed.FunctorCategory.monoidalClosed`. A natural transformation $F_1 \otimes F_2 \to F_3$ has the components $F_1(k) \otimes F_2(k) \to F_3(k)$; curried, they give $F_2(k) \to [F_1(k), F_3(k)]$, and the naturality in $k$ is the condition for a map into the end.

#### Functor categories by comonadicity

A second construction needs only limits in $C$ and gives no formula. Let $I$ be a category and let $\iota : I_0 \to I$ be the inclusion of the discrete category on the objects of $I$. The restriction functor $\iota^* : (I \to C) \to (I_0 \to C)$ has the right Kan extension as a right adjoint, and it is comonadic when $C$ has equalizers, by the comonadicity theorem of Chapter 6. The category $I_0 \to C$ is a product of copies of $C$, so it is closed by Section 5. The tensor products commute with $\iota^*$.

**Theorem.** If $C$ has the right Kan extensions along $\iota$ and the equalizers, then `I ⥤ C` is monoidal closed.

*Proof.* For each functor $F$, the square formed by $F \otimes -$ on `I ⥤ C`, $\iota^* F \otimes -$ on the discrete functor category, and $\iota^*$ on both sides commutes. The lower functor is a left adjoint, and $\iota^*$ is comonadic. The adjoint lifting theorem for comonadic functors then gives a right adjoint of $F \otimes -$. $\square$

The result is the definition `CategoryTheory.Functor.functorCategoryMonoidalClosed`, and the closed structure on one functor is `CategoryTheory.Functor.functorCategoryClosed`. The docstring says that the construction is abstract and has no good definitional properties. The limits of the condition exist when $C$ has all limits of the size of $I$.

#### Functors from a groupoid

When $D$ is a groupoid, the internal hom of the pointwise structure is pointwise:
$$[F, G](X) = [F(X), G(X)],$$
and a map $f : X \to Y$ acts by $[F(f^{-1}), G(f)]$. The inverse makes the contravariant variable covariant. The functor is `CategoryTheory.Functor.closedIhom F`, with the unit `CategoryTheory.Functor.closedUnit` and the counit `CategoryTheory.Functor.closedCounit`, built from the coevaluation and the evaluation of $C$. The instance `CategoryTheory.Functor.monoidalClosed` makes `D ⥤ C` closed. For a group $G$ viewed as a category with one object, this is the internal hom of representations: $G$ acts on $[V, W]$ by $g \cdot \phi = g \circ \phi \circ g^{-1}$.

#### Functors to types

Let $C$ be a category. The category of functors from $C$ to types is monoidal with the pointwise product, and it is closed with an explicit internal hom.

**Theorem.** For functors $F, G, H : C \to \mathbf{Type}$, the natural transformations $F \times G \to H$ correspond to the natural transformations $G \to H^F$, where $H^F(c)$ is the set of natural families of maps $F(d) \times \mathrm{Hom}(c, d) \to H(d)$.

*Proof.* An element of $H^F(c)$ is a natural transformation $F \times \mathrm{Hom}(c, -) \to H$. Given $\alpha : F \times G \to H$ and $y \in G(c)$, the family $(x, f) \mapsto \alpha_d(x, G(f)(y))$ is an element of $H^F(c)$. Conversely, given $\beta : G \to H^F$, set $\alpha_d(x, y) = \beta_d(y)_d(x, \mathrm{id}_d)$. These two maps are inverse by the Yoneda lemma. $\square$

The functor $H^F$ is `F.functorHom H` of the module `Mathlib.CategoryTheory.Functor.FunctorHom`. The right adjoint of $F \times -$ is `CategoryTheory.FunctorToTypes.rightAdj F`, the bijection is `CategoryTheory.FunctorToTypes.functorHomEquiv`, and the instance is `CategoryTheory.FunctorToTypes.monoidalClosed`. The universe of the values must be `max w v u`, large enough for the natural transformations. Applied to $C^{\mathrm{op}}$, this gives the exponential of presheaves.

#### Common errors

1. The closed structures `CategoryTheory.MonoidalClosed.FunctorCategory.monoidalClosed` and `CategoryTheory.MonoidalClosed.enrichedCategorySelf` are scoped instances, and `CategoryTheory.Functor.functorCategoryMonoidalClosed` is a definition. Open the namespace or use `attribute [local instance]`; otherwise Lean does not find a closed structure.
2. Two closed structures on the same functor category, for example the groupoid instance and the scoped end construction, have isomorphic but not equal internal homs. Do not open both in one proof.
3. `CategoryTheory.FunctorToTypes.monoidalClosed` is stated for `C ⥤ Type (max w v u)`. A functor with values in `Type v` for small $C$ needs a universe lift first.

### Exercises

1. (A) Show that in a braided closed monoidal category, $[X \sqcup Y, A] \cong [X, A] \times [Y, A]$ when the coproduct and the product exist.
2. (A) For a group $G$ and two $G$-sets $V$ and $W$, describe the $G$-set $[V, W]$ of the groupoid construction.
3. (B) Give the unit and the counit of the adjunction for internal currying in the category of types and check one triangle identity.
4. (B) For $C$ the category with one object and one morphism, show that the internal hom of `CategoryTheory.FunctorToTypes.monoidalClosed` is the set of functions.
5. (B) Show that for the discrete category $I_0$, the end formula gives $[F, G](i) = [F(i), G(i)]$.
6. (C) Use the functor-to-types theorem on $C^{\mathrm{op}}$ to compute the exponential $\mathbf{y}(b)^{\mathbf{y}(a)}$ of two representable presheaves when $C$ has binary products.

### Reference

<?reference?>
