---
title: Opposite, transported and sub-monoidal categories
kind: api
modules:
  - Mathlib.CategoryTheory.Monoidal.Opposite
  - Mathlib.CategoryTheory.Monoidal.Braided.Opposite
  - Mathlib.CategoryTheory.Monoidal.Transport
  - Mathlib.CategoryTheory.Monoidal.Braided.Transport
  - Mathlib.CategoryTheory.Monoidal.Closed.Transport
  - Mathlib.CategoryTheory.Monoidal.Subcategory
  - Mathlib.CategoryTheory.Monoidal.Widesubcategory
  - Mathlib.CategoryTheory.Monoidal.Skeleton
  - Mathlib.CategoryTheory.Monoidal.Braided.Reflection
  - Mathlib.CategoryTheory.Monoidal.Discrete
explains:
  E2: [CategoryTheory.MonoidalOpposite, CategoryTheory.monoidalCategoryOp, CategoryTheory.Monoidal.transport, CategoryTheory.Monoidal.induced, CategoryTheory.ObjectProperty.IsMonoidal, CategoryTheory.ObjectProperty.fullMonoidalSubcategory, CategoryTheory.MorphismProperty.IsMonoidalStable, CategoryTheory.Skeleton.instMonoid, CategoryTheory.Monoidal.Reflective.isIso_tfae, CategoryTheory.Discrete.monoidal, CategoryTheory.Skeleton.instCommMonoid]
  E1: auto
lower:
  CategoryTheory.Skeleton.instMonoid: "the monoid of isomorphism classes of a monoidal category, a decategorification with a proof of three lines from the associator and the unitors"
  CategoryTheory.Skeleton.instCommMonoid: "the braided form of Skeleton.instMonoid, where the braiding gives commutativity"
families: []
requires: [V24.C01, V24.C02, V24.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Opposite, transported and sub-monoidal categories

### Overview

Sections 1 and 2 define monoidal, braided and closed monoidal categories. This section gives the ways to get a new monoidal category from a given one. A monoidal category $C$ has two opposites: the opposite category $C^{\mathrm{op}}$, with the same tensor product, and the *monoidal opposite* $C^{\mathrm{mop}}$, with the tensor product in the reverse order. A monoidal structure moves along an equivalence of categories, and along a faithful functor that is compatible with given tensor products. A full subcategory that contains the unit and is closed under the tensor product is monoidal, and so is a wide subcategory whose morphisms contain the structure isomorphisms.

Two constructions go from categories back to monoids. The discrete category on a monoid is monoidal, and the set of isomorphism classes of a monoidal category is a monoid. Last, Day's reflection theorem gives a condition for a reflective subcategory of a symmetric closed monoidal category to be closed.

### The library around it

#### The two opposites

The instance `CategoryTheory.monoidalCategoryOp` makes $C^{\mathrm{op}}$ monoidal, with $X \otimes Y = \mathrm{op}(\mathrm{unop}\,X \otimes \mathrm{unop}\,Y)$. The associator and the unitors are the inverses of those of $C$, read in $C^{\mathrm{op}}$. The instances `CategoryTheory.monoidalOpOp` and `CategoryTheory.monoidalUnopUnop` handle double opposites.

The type `CategoryTheory.MonoidalOpposite C`, written `Cᴹᵒᵖ`, is a copy of $C$ with the constructor `CategoryTheory.MonoidalOpposite.mop` and the inverse `CategoryTheory.MonoidalOpposite.unmop`. It has the same morphisms, and `Quiver.Hom.mop` and `Quiver.Hom.unmop` move morphisms between the copies. The instance `CategoryTheory.monoidalCategoryMop` reverses the tensor product:
$$\mathrm{mop}(X \otimes Y) = \mathrm{mop}\,Y \otimes \mathrm{mop}\,X,$$
by `CategoryTheory.mop_tensorObj`.

**Proposition.** The monoidal opposite of the monoidal opposite of $C$ is monoidally equivalent to $C$.

*Proof.* The tensor product of $C^{\mathrm{mop}}$ reverses the order of the factors, and the tensor product of $C^{\mathrm{mop}\,\mathrm{mop}}$ reverses it again, so it is the tensor product of $C$. The equivalence of categories $C \simeq C^{\mathrm{mop}\,\mathrm{mop}}$ is the identity on underlying objects, and the tensor products and structure isomorphisms agree on the nose. $\square$

The equivalence is `CategoryTheory.MonoidalOpposite.mopMopEquivalence C`, and its functors are monoidal by `CategoryTheory.MonoidalOpposite.mopMopEquivalenceFunctorMonoidal` and `CategoryTheory.MonoidalOpposite.mopMopEquivalenceInverseMonoidal`. The isomorphisms `CategoryTheory.MonoidalOpposite.tensorLeftIso` and `CategoryTheory.MonoidalOpposite.tensorRightIso` say that left tensoring in $C^{\mathrm{mop}}$ is right tensoring in $C$, and the other way.

A braiding on $C$ gives braidings on both opposites, by `CategoryTheory.instBraidedCategoryOpposite` and `CategoryTheory.MonoidalOpposite.instBraiding`. In a braided category, the braiding makes the functor `CategoryTheory.mopFunctor C` from $C$ to $C^{\mathrm{mop}}$ a braided monoidal functor, by `CategoryTheory.MonoidalOpposite.instMonoidalMopFunctor` and `CategoryTheory.MonoidalOpposite.instBraidedMopFunctor`.

#### Transport and induced structures

The function `CategoryTheory.Monoidal.induced F fData` builds a monoidal structure on $D$ from a faithful functor $F : D \to C$ into a monoidal category, given a tensor product, a unit and structure morphisms on $D$, together with the data `CategoryTheory.Monoidal.InducingFunctorData F`. This data has isomorphisms $F(X) \otimes F(Y) \cong F(X \otimes Y)$ and $\mathbb{1} \cong F(\mathbb{1})$, and the condition that $F$ sends the structure morphisms of $D$ to those of $C$ up to these isomorphisms. The pentagon and the triangle of $D$ then follow from those of $C$, because $F$ is faithful. This is the same method as `Function.Injective.monoid` for monoids.

**Theorem.** Let $e : C \simeq D$ be an equivalence of categories and let $C$ be monoidal. Then $D$ has a monoidal structure for which $e$ is a monoidal equivalence.

*Proof.* Put $X \otimes_D Y = e(e^{-1}X \otimes e^{-1}Y)$ and $\mathbb{1}_D = e(\mathbb{1})$. The associator of $D$ is $e$ applied to the associator of $C$, conjugated by the counit of $e$. The inverse $e^{-1}$ is faithful, and $e^{-1}(X \otimes_D Y) \cong e^{-1}X \otimes e^{-1}Y$ by the unit of $e$. So the induced construction applies to $F = e^{-1}$. $\square$

The structure is `CategoryTheory.Monoidal.transport e`, its data is `CategoryTheory.Monoidal.transportStruct e`, and the type synonym `CategoryTheory.Monoidal.Transported e` carries it as an instance. The equivalence `CategoryTheory.Monoidal.equivalenceTransported e` between $C$ and the transported category has monoidal functors, by `CategoryTheory.Monoidal.instMonoidalTransportedFunctorEquivalenceTransported` and `CategoryTheory.Monoidal.instMonoidalTransportedInverseEquivalenceTransported`. A braiding and a symmetry move in the same way, by `CategoryTheory.Monoidal.Transported.instBraidedCategory` and `CategoryTheory.Monoidal.Transported.instSymmetricCategory`, and a closed structure moves by `CategoryTheory.MonoidalClosed.instTransported`.

#### Full and wide monoidal subcategories

A property $P$ of the objects of $C$ is *monoidal* if it holds for the unit and for $X \otimes Y$ whenever it holds for $X$ and $Y$. The class `CategoryTheory.ObjectProperty.IsMonoidal P` extends `CategoryTheory.ObjectProperty.ContainsUnit P` and `CategoryTheory.ObjectProperty.TensorLE P P P`. Then the full subcategory on $P$ is monoidal, by `CategoryTheory.ObjectProperty.fullMonoidalSubcategory`, and the inclusion is a monoidal functor, by `CategoryTheory.ObjectProperty.monoidalι`. The structure morphisms are those of $C$, which is possible because the subcategory is full. The braided and symmetric forms are `CategoryTheory.ObjectProperty.fullBraidedSubcategory` and `CategoryTheory.ObjectProperty.fullSymmetricSubcategory`. If $P$ is also closed under internal homs, the class `CategoryTheory.ObjectProperty.IsMonoidalClosed P`, the subcategory is closed, by `CategoryTheory.ObjectProperty.fullMonoidalClosedSubcategory`.

For a wide subcategory of Chapter 1, the objects are all there, and the condition is on the morphisms. A property $P$ of morphisms is *monoidal stable* if it is closed under the tensor product of morphisms and contains the associators, the unitors and their inverses. The class is `CategoryTheory.MorphismProperty.IsMonoidalStable P`, built from `CategoryTheory.MorphismProperty.IsStableUnderAssociator` and `CategoryTheory.MorphismProperty.IsStableUnderUnitor`. Then `CategoryTheory.WideSubcategory.instMonoidalCategory` makes the wide subcategory monoidal. With `CategoryTheory.MorphismProperty.IsStableUnderBraiding`, it is braided, and symmetric when $C$ is.

#### Monoids and monoidal categories

The discrete category of a monoid $M$, with the objects of $M$ and only identity morphisms, is monoidal with $m \otimes n = mn$, by `CategoryTheory.Discrete.monoidal M`. Each monoid homomorphism $f : M \to N$ gives a monoidal functor `CategoryTheory.Discrete.monoidalFunctor f`, and `CategoryTheory.Discrete.monoidalFunctorComp` compares the functor of a composite with the composite of the functors. The additive forms are `CategoryTheory.Discrete.addMonoidal` and `CategoryTheory.Discrete.addMonoidalFunctor`.

In the other direction, the isomorphism classes of objects of a monoidal category form a monoid.

**Proposition.** Let $C$ be monoidal, and let $[X]$ be the isomorphism class of $X$. The rule $[X] \cdot [Y] = [X \otimes Y]$ makes the classes a monoid with unit $[\mathbb{1}]$. If $C$ is braided, the monoid is commutative.

*Proof.* The rule is well defined, because the tensor product of two isomorphisms is an isomorphism. The associator gives $[(X \otimes Y) \otimes Z] = [X \otimes (Y \otimes Z)]$, and the unitors give $[\mathbb{1} \otimes X] = [X] = [X \otimes \mathbb{1}]$. A braiding gives $[X \otimes Y] = [Y \otimes X]$. $\square$

::: mathlib
`CategoryTheory.Skeleton.instMonoid` · `Mathlib.CategoryTheory.Monoidal.Skeleton`

The skeleton `CategoryTheory.Skeleton C` first gets the monoidal structure transported along the equivalence with $C$. The monoid laws then hold as equalities, because isomorphic objects of a skeleton are equal.

<?decl CategoryTheory.Skeleton.instMonoid?>
:::

::: mathlib
`CategoryTheory.Skeleton.instCommMonoid` · `Mathlib.CategoryTheory.Monoidal.Skeleton`

The instance needs `[BraidedCategory C]`. The commutativity $[X] [Y] = [Y] [X]$ comes from the braiding isomorphism $X \otimes Y \cong Y \otimes X$, by `CategoryTheory.commMonoidOfSkeletalBraided`.

<?decl CategoryTheory.Skeleton.instCommMonoid?>
:::

The library states this on the skeleton of Chapter 2. The instance is `CategoryTheory.Skeleton.instMonoid`, with `CategoryTheory.Skeleton.toSkeleton_tensorObj` for the product of two classes, and `CategoryTheory.Skeleton.instCommMonoid` for the braided case. A monoidal functor gives a monoid homomorphism of the skeletons, `CategoryTheory.Skeleton.monoidHom`. For a skeletal category, the objects themselves form the monoid, by `CategoryTheory.monoidOfSkeletalMonoidal`.

#### Day's reflection theorem

Let $D$ be symmetric monoidal closed, and let $R : C \to D$ be a full and faithful right adjoint, with left adjoint $L$ and unit $\eta$, as in the reflective subcategories of Chapter 5. Day's reflection theorem says that the following four conditions are equivalent:
1. $\eta$ is an isomorphism at each internal hom $[d, R c]$, so these internal homs are in the subcategory;
2. the map $[R L d, R c] \to [d, R c]$ given by precomposition with $\eta_d$ is an isomorphism;
3. $L(\eta_d \otimes d')$ is an isomorphism for all $d, d'$;
4. $L(\eta_d \otimes \eta_{d'})$ is an isomorphism for all $d, d'$.

The statement is `CategoryTheory.Monoidal.Reflective.isIso_tfae`. If $C$ is monoidal and $L$ is a monoidal functor, condition 4 holds, because $L(\eta_d \otimes \eta_{d'})$ is $L(\eta_d) \otimes L(\eta_{d'})$ up to the structure isomorphisms of $L$, and $L(\eta)$ is an isomorphism for a reflective subcategory. So condition 1 holds, and $C$ is monoidal closed with internal hom $L([R c, R c'])$. This is `CategoryTheory.Monoidal.Reflective.monoidalClosed`.

#### Common errors

1. The opposite category $C^{\mathrm{op}}$ keeps the order of the factors, and the monoidal opposite `Cᴹᵒᵖ` reverses it. A statement about the reversed tensor product needs `Cᴹᵒᵖ`.
2. `CategoryTheory.Monoidal.transport e` is a definition, not an instance. Use the synonym `CategoryTheory.Monoidal.Transported e` to get the instance, so that it does not clash with another monoidal structure on $D$.
3. `CategoryTheory.Monoidal.Reflective.monoidalClosed` is a definition, not a global instance. Install it locally where it is needed.

### Exercises

1. (A) Show that for a symmetric monoidal category $C$, the functor `CategoryTheory.mopFunctor C` is a monoidal equivalence from $C$ to $C^{\mathrm{mop}}$.
2. (A) Prove that the objects of a monoidal category that are isomorphic to the unit form a full monoidal subcategory.
3. (B) Show that the skeleton of the category of finite sets with the cartesian product is the monoid of natural numbers under multiplication.
4. (B) Show that the finite dimensional vector spaces form a full monoidal subcategory of the vector spaces with the tensor product.
5. (B) Prove that the isomorphisms of a monoidal category form a monoidal stable property of morphisms.
6. (C) Use Day's reflection theorem to show that the sheaves on a site form a cartesian closed reflective subcategory of the presheaves, given that sheafification preserves finite products.

### Reference

<?reference?>
