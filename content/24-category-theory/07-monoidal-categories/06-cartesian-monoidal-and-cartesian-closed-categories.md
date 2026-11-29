---
title: Cartesian monoidal and cartesian closed categories
kind: api
modules:
  - Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
  - Mathlib.CategoryTheory.Monoidal.OfHasFiniteProducts
  - Mathlib.CategoryTheory.Monoidal.Cartesian.Cat
  - Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
  - Mathlib.CategoryTheory.Monoidal.Cartesian.InfSemilattice
  - Mathlib.CategoryTheory.Monoidal.Cartesian.Over
  - Mathlib.CategoryTheory.Monoidal.Closed.Cartesian
  - Mathlib.CategoryTheory.Monoidal.Closed.Functor
  - Mathlib.CategoryTheory.Monoidal.Closed.Ideal
  - Mathlib.CategoryTheory.Monoidal.Closed.Zero
explains:
  E2: [CategoryTheory.CartesianMonoidalCategory, CategoryTheory.SemiCartesianMonoidalCategory, CategoryTheory.CartesianMonoidalCategory.lift, CategoryTheory.CartesianMonoidalCategory.ofHasFiniteProducts, CategoryTheory.Functor.Monoidal.nonempty_monoidal_iff_preservesFiniteProducts, CategoryTheory.Over.cartesianMonoidalCategory, CategoryTheory.strict_initial, CategoryTheory.MonoidalClosedFunctor, CategoryTheory.ExponentialIdeal, CategoryTheory.equivPUnit]
  E1: auto
lower:
  CategoryTheory.Over.cartesianMonoidalCategory: "an instance of the general structure CartesianMonoidalCategory for the slice Over X, whose content is that pullbacks are the products of the slice"
families: []
requires: [V24.C04, V24.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Cartesian monoidal and cartesian closed categories

### Overview

A category with finite products is monoidal, with the binary product as tensor product and the terminal object as unit. Such a monoidal category is called *cartesian*. Sets, topological spaces, categories, presheaves and the slices of a category with pullbacks are cartesian monoidal. The tensor product of a cartesian monoidal category has projections and a diagonal, so a monoid object, a group object or a comonoid object in it behaves like its counterpart in sets.

The structure is determined up to unique isomorphism by the category, but in practice the products should have good definitional properties. So the library uses a class that holds a *chosen* product of each pair of objects. A cartesian monoidal category is *cartesian closed* when each functor $A \times -$ has a right adjoint $B \mapsto B^A$, the exponential. This section gives the class, the main instances, the functors that preserve the structure, and three results on cartesian closed categories: initial objects are strict, a reflective subcategory closed under exponentials is cartesian closed, and a cartesian closed category with a zero object is trivial.

### The library around it

#### The class of cartesian monoidal categories

The class `CategoryTheory.SemiCartesianMonoidalCategory C` extends `CategoryTheory.MonoidalCategory C` with a proof that the unit is terminal and two projections $X \otimes Y \to X$ and $X \otimes Y \to Y$. The projections must be the maps that the unitors and the maps to the terminal object give. The class `CategoryTheory.CartesianMonoidalCategory C` adds the condition `CategoryTheory.CartesianMonoidalCategory.tensorProductIsBinaryProduct`: the two projections make $X \otimes Y$ a binary product. Because the class extends the monoidal structure, the tensor product of a cartesian monoidal category is definitionally the chosen product.

The basic operations follow the universal property. The unique map to the unit is `CategoryTheory.SemiCartesianMonoidalCategory.toUnit`, and the projections are `CategoryTheory.SemiCartesianMonoidalCategory.fst` and `CategoryTheory.SemiCartesianMonoidalCategory.snd`. For $f : T \to X$ and $g : T \to Y$, the pairing $\langle f, g \rangle : T \to X \otimes Y$ is `CategoryTheory.CartesianMonoidalCategory.lift`, with the equations `CategoryTheory.CartesianMonoidalCategory.lift_fst` and `CategoryTheory.CartesianMonoidalCategory.lift_snd`. Two maps into a product are equal when their projections are equal, by `CategoryTheory.CartesianMonoidalCategory.hom_ext`. The library computes the whiskerings, the associator, the unitors and the braiding in terms of the pairing and the projections; for example `CategoryTheory.CartesianMonoidalCategory.braiding_hom_fst`.

A cartesian monoidal category is symmetric, with the swap $\langle \pi_2, \pi_1 \rangle$ as braiding. The instance `CategoryTheory.CartesianMonoidalCategory.toSymmetricCategory` has low priority, and the library proves that the braided structure is unique, so two braided structures on the same cartesian monoidal category are equal. The tensor products $X \otimes -$ and $- \otimes X$ preserve monomorphisms.

#### Constructions

There are three ways to build an instance.
- `CategoryTheory.CartesianMonoidalCategory.ofChosenFiniteProducts` takes an explicit limit cone for the empty diagram and for each pair of objects.
- `CategoryTheory.CartesianMonoidalCategory.ofHasFiniteProducts` uses the products that `CategoryTheory.Limits.HasFiniteProducts` chooses. It is an abbreviation, not an instance, because the chosen products have poor definitional behaviour.
- `CategoryTheory.CartesianMonoidalCategory.fullSubcategory` gives the structure on a full subcategory that is closed under the terminal object and the binary products.

The dual construction `CategoryTheory.monoidalOfHasFiniteCoproducts` makes a category with finite coproducts monoidal, with the coproduct as tensor product and the initial object as unit. The definition `CategoryTheory.symmetricOfHasFiniteCoproducts` gives the symmetry. These are definitions and not instances, because a category can carry several monoidal structures.

The instances in the library include:
- types, with the cartesian product (Section 1);
- `CategoryTheory.Cat.instCartesianMonoidalCategory`, with the product of categories as tensor product and the category with one object as unit; the proof is `CategoryTheory.Cat.isLimitProdCone`;
- `CategoryTheory.Functor.cartesianMonoidalCategory` on `J ⥤ C` for a cartesian monoidal $C$, with the products computed at each object, which agrees with the pointwise structure of Section 5;
- `CategoryTheory.SemilatticeInf.cartesianMonoidalCategory` on a meet-semilattice with a top element, with $a \otimes b = a \sqcap b$ and unit $\top$; it is a definition;
- `CategoryTheory.Over.cartesianMonoidalCategory X` on the slice over $X$ of a category with pullbacks, with the pullback $Y \times_X Z$ as tensor product and the identity of $X$ as unit; it is an abbreviation.

**Proposition.** Let $C$ have pullbacks and let $X$ be an object. In the slice $C/X$, the object $\mathrm{id}_X$ is terminal, and the product of $p : Y \to X$ and $q : Z \to X$ is the pullback $Y \times_X Z$ with its map to $X$.

*Proof.* A map over $X$ from $w : W \to X$ to $\mathrm{id}_X$ is a map $u : W \to X$ with $u = w$, so there is exactly one. A pair of maps over $X$ from $w$ to $p$ and to $q$ is a pair $a : W \to Y$, $b : W \to Z$ with $p a = w = q b$. By the universal property of the pullback, such pairs correspond to maps $W \to Y \times_X Z$, and these maps are automatically over $X$. $\square$

::: mathlib
`CategoryTheory.Over.cartesianMonoidalCategory` · `Mathlib.CategoryTheory.Monoidal.Cartesian.Over`

An abbreviation, not a global instance, built with `CategoryTheory.CartesianMonoidalCategory.ofChosenFiniteProducts` from `Over.mk (𝟙 X)` and the chosen pullbacks `Limits.pullback`. So `(R ⊗ S).left` is `Limits.pullback R.hom S.hom` by definition.

<?decl CategoryTheory.Over.cartesianMonoidalCategory?>
:::

On the slice, the pullback functor `CategoryTheory.Over.pullback f` along a map $f$ is braided monoidal, by `CategoryTheory.Over.instBraidedPullback`. So the pullback of a monoid object over $X$ is a monoid object, by `CategoryTheory.Over.monObjMkPullbackSnd`, and the same holds for group objects.

In the presheaf category, the tensor product of two representable functors is representable by the product of the representing objects, by `CategoryTheory.Functor.Monoidal.RepresentableBy.tensorObj`. A functor that preserves finite products commutes with the pointwise tensor product, by `CategoryTheory.Functor.Monoidal.tensorObjComp`.

#### Functors that preserve products

Let $C$ and $D$ be cartesian monoidal and let $F : C \to D$ be a functor. The canonical maps $F(X \otimes Y) \to F X \otimes F Y$ and $F(\mathbb{1}) \to \mathbb{1}$ are `CategoryTheory.CartesianMonoidalCategory.prodComparison` and `CategoryTheory.CartesianMonoidalCategory.terminalComparison`. They make each functor oplax monoidal, by `CategoryTheory.Functor.OplaxMonoidal.ofChosenFiniteProducts`, and this oplax structure is the only one. When $F$ preserves finite products, the maps are isomorphisms, `CategoryTheory.CartesianMonoidalCategory.prodComparisonIso`, and their inverses make $F$ monoidal, by `CategoryTheory.Functor.Monoidal.ofChosenFiniteProducts`. The braided form is `CategoryTheory.Functor.Braided.ofChosenFiniteProducts`.

**Theorem.** A functor between cartesian monoidal categories has a monoidal structure if and only if it preserves finite products, and the monoidal structure is unique when it exists.

This is `CategoryTheory.Functor.Monoidal.nonempty_monoidal_iff_preservesFiniteProducts`, with the uniqueness as a subsingleton instance. Every natural transformation between two monoidal functors of this kind is monoidal, by `CategoryTheory.NatTrans.IsMonoidal.of_cartesianMonoidalCategory`. The three definitions above are not instances, because they would give a second monoidal structure on the identity functor and on composites.

#### Cartesian closed categories

A cartesian closed category is a cartesian monoidal category with an instance of `CategoryTheory.MonoidalClosed` (Section 2). The library has no separate class. The scoped notation `A ⟹ B` in the namespace CategoryTheory.CartesianClosed stands for `(ihom A).obj B`, the exponential $B^A$. A map $f : A \to Y$ gives a global element $\mathbb{1} \to (A ⟹ Y)$, `CategoryTheory.internalizeHom f`.

**Theorem (Initial objects are strict).** Let $I$ be initial in a cartesian monoidal category and let $A$ be an exponentiable object. Then every map $f : A \to I$ is an isomorphism.

*Proof.* The functor $A \times -$ is a left adjoint, so it preserves the initial object, and $A \times I \cong I$ by the projection $\pi_2$. This is `CategoryTheory.zeroMul`. The map $f$ is the composite of $\langle \mathrm{id}_A, f \rangle : A \to A \times I$ and $\pi_2$. The first map is a split monomorphism and the second is an isomorphism, so $f$ is a monomorphism. The unique map $I \to A$ is a section of $f$, because two maps out of $I$ are equal. A monomorphism with a section is an isomorphism. $\square$

The result is `CategoryTheory.strict_initial`. It follows that every map out of an initial object is a monomorphism, `CategoryTheory.initial_mono`, and that $I^B \cong \mathbb{1}$, `CategoryTheory.powZero`. If the category also has a zero object, then the terminal object is initial, so every object $X \cong X \times \mathbb{1} \cong X \times 0 \cong 0$ is a zero object. The definition `CategoryTheory.uniqueHomsetOfZero` gives a unique element in each hom set, and `CategoryTheory.equivPUnit` gives the equivalence with the category with one object and one morphism. So no abelian category except the trivial one is cartesian closed.

The definition `CategoryTheory.cartesianClosedOfEquiv` moves a cartesian closed structure along an equivalence of categories.

#### Cartesian closed functors and exponential ideals

Let $F : C \to D$ preserve binary products between cartesian closed categories. The comparison $F(B^A) \to F(B)^{F(A)}$ is the mate of the inverse of the product comparison; it is `CategoryTheory.expComparison F A`. The class `CategoryTheory.MonoidalClosedFunctor F` says that it is an isomorphism for each $A$. If $F$ has a left adjoint $L$, the *Frobenius morphism* $L(F A \times B) \to A \times L B$ is `CategoryTheory.frobeniusMorphism`. The two maps are mates, so one is an isomorphism if and only if the other is, by `CategoryTheory.frobeniusMorphism_iso_of_expComparison_iso` and `CategoryTheory.expComparison_iso_of_frobeniusMorphism_iso`. A fully faithful right adjoint whose left adjoint preserves binary products is cartesian closed, by `CategoryTheory.cartesianClosedFunctorOfLeftAdjointPreservesBinaryProducts`.

Let $i : D \to C$ be the inclusion of a full subcategory of a cartesian closed category. The class `CategoryTheory.ExponentialIdeal i` says that $A ⟹ B$ is in $D$ for all $A$ in $C$ and $B$ in $D$, in analogy with an ideal of a ring. The identity and the inclusion of the subterminal objects are exponential ideals.

**Theorem.** Let $D$ be a reflective subcategory of a cartesian closed category $C$, with reflector $L$. Then $D$ is an exponential ideal if and only if $L$ preserves binary products. In this case $D$ is cartesian closed.

The two directions are `CategoryTheory.exponentialIdeal_of_preservesBinaryProducts` and `CategoryTheory.preservesBinaryProducts_of_exponentialIdeal`. The cartesian structure on $D$ is `CategoryTheory.CartesianMonoidalCategory.ofReflective`, and the closed structure is `CategoryTheory.cartesianClosedOfReflective`. Sheaves on a site are an example: they form a reflective subcategory of presheaves whose reflector preserves finite limits (Volume 25).

#### Common errors

1. `CategoryTheory.CartesianMonoidalCategory.ofHasFiniteProducts` and `CategoryTheory.Over.cartesianMonoidalCategory` are not global instances. Activate them with `attribute [local instance]`; otherwise the tensor product on the category is not found or comes from another instance.
2. `CategoryTheory.Functor.Monoidal.ofChosenFiniteProducts` is a definition. Use it only for a functor that is not the identity or a composite, or the two monoidal structures on that functor do not agree by definition.
3. The notation `A ⟹ B` is scoped. Open the namespace CategoryTheory.CartesianClosed before the notation is used.

### Exercises

1. (A) Show that in a cartesian monoidal category the diagonal $\langle \mathrm{id}, \mathrm{id} \rangle : X \to X \otimes X$ is natural in $X$.
2. (A) In the meet-semilattice structure, describe the associator and explain why all the coherence diagrams commute.
3. (B) Show that $X \otimes -$ preserves monomorphisms in a cartesian monoidal category.
4. (B) Prove that in a cartesian closed category with an initial object $0$, the object $0 \times A$ is initial for each $A$.
5. (B) Show that a cartesian closed category with a zero object has exactly one morphism between any two objects.
6. (C) Prove that the subterminal objects of a cartesian closed category form an exponential ideal.

### Reference

<?reference?>
