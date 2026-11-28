---
title: Day convolution and multifunctor constructions
kind: api
modules:
  - Mathlib.CategoryTheory.Monoidal.DayConvolution
  - Mathlib.CategoryTheory.Monoidal.DayConvolution.Braided
  - Mathlib.CategoryTheory.Monoidal.DayConvolution.Closed
  - Mathlib.CategoryTheory.Monoidal.DayConvolution.DayFunctor
  - Mathlib.CategoryTheory.Monoidal.ExternalProduct.Basic
  - Mathlib.CategoryTheory.Monoidal.ExternalProduct.KanExtension
  - Mathlib.CategoryTheory.Monoidal.Multifunctor
  - Mathlib.CategoryTheory.Monoidal.Braided.Multifunctor
explains:
  E2: [CategoryTheory.MonoidalCategory.externalProduct, CategoryTheory.MonoidalCategory.DayConvolution, CategoryTheory.MonoidalCategory.DayConvolutionUnit, CategoryTheory.MonoidalCategory.LawfulDayConvolutionMonoidalCategoryStruct, CategoryTheory.MonoidalCategory.monoidalOfHasDayConvolutions, CategoryTheory.MonoidalCategory.DayFunctor, CategoryTheory.MonoidalCategory.DayConvolution.braiding, CategoryTheory.MonoidalCategory.DayConvolutionInternalHom, CategoryTheory.MonoidalCategory.ofBifunctor, CategoryTheory.BraidedCategory.ofBifunctor]
  E1: auto
families: []
requires: [V24.C04, V24.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Day convolution and multifunctor constructions

### Overview

Section 5 puts the pointwise monoidal structure on a functor category: $(F \otimes G)(c) = F(c) \otimes G(c)$. When the source category $C$ is also monoidal, there is a second monoidal structure that uses the tensor product of $C$. This is Day convolution:
$$(F \circledast G)(c) = \int^{x, y} \mathrm{Hom}(x \otimes y, c) \cdot (F(x) \otimes G(y)),$$
the left Kan extension of $(x, y) \mapsto F(x) \otimes G(y)$ along the tensor product $C \times C \to C$.

**Example.** Let $C$ be a monoid $M$ viewed as a discrete monoidal category and let $V$ be the category of abelian groups. A functor $M \to V$ is a family of abelian groups $(A_m)$ indexed by $M$. Day convolution gives $(A \circledast B)_m = \bigoplus_{xy = m} A_x \otimes B_y$, the tensor product of $M$-graded abelian groups.

The first six modules build Day convolution from Kan extensions, define the type synonym on which it is the monoidal structure, and give the braiding and the internal hom. The last two modules give constructors of monoidal and braided categories from natural transformations of multifunctors. These constructors express the pentagon and the hexagon as one equation of natural transformations each.

### The library around it

#### External products

Let $C$ be a monoidal category and let $K_1 : J_1 \to C$ and $K_2 : J_2 \to C$ be functors. The external product `CategoryTheory.MonoidalCategory.externalProduct K₁ K₂` is the functor $J_1 \times J_2 \to C$ with $(j_1, j_2) \mapsto K_1(j_1) \otimes K_2(j_2)$. The notation $K_1 \boxtimes K_2$ is scoped in the namespace CategoryTheory.MonoidalCategory.ExternalProduct. The functor of both arguments is `CategoryTheory.MonoidalCategory.externalProductBifunctor`. When $C$ is braided, `CategoryTheory.MonoidalCategory.externalProductSwap` compares $K_1 \boxtimes K_2$ with $K_2 \boxtimes K_1$ composed with the swap of $J_2 \times J_1$.

The module `Mathlib.CategoryTheory.Monoidal.ExternalProduct.KanExtension` proves that external products keep pointwise left Kan extensions.

**Proposition.** Let $H' : D' \to V$ be a pointwise left Kan extension of $H : D \to V$ along $L : D \to D'$, and let $K : E \to V$ be a functor. If each functor $- \otimes K(e)$ preserves the colimits of the shapes that compute $H'$, then $H' \boxtimes K$ is a pointwise left Kan extension of $H \boxtimes K$ along $L \times \mathrm{id}_E$.

*Proof sketch.* At a point $(d', e)$, the value of the left Kan extension is the colimit of $H \boxtimes K$ over the comma category of $L \times \mathrm{id}_E$. The part with $e$ is terminal, so this colimit is the colimit of $H(d) \otimes K(e)$ over the comma category of $L$ at $d'$. The functor $- \otimes K(e)$ preserves the colimit, so the value is $H'(d') \otimes K(e)$. $\square$

The result is `CategoryTheory.MonoidalCategory.ExternalProduct.isPointwiseLeftKanExtensionExtensionUnitLeft`, and the mirror result is `CategoryTheory.MonoidalCategory.ExternalProduct.isPointwiseLeftKanExtensionExtensionUnitRight`. This is the tool that the library uses for the associator of Day convolution.

#### Day convolution of two functors

Let $C$ and $V$ be monoidal categories and let $F, G : C \to V$. The class `CategoryTheory.MonoidalCategory.DayConvolution F G` holds a functor $F \circledast G : C \to V$, called `CategoryTheory.MonoidalCategory.DayConvolution.convolution`, and a natural transformation `CategoryTheory.MonoidalCategory.DayConvolution.unit` from $F \boxtimes G$ to the composite of the tensor product of $C$ with $F \circledast G$. The field `CategoryTheory.MonoidalCategory.DayConvolution.isPointwiseLeftKanExtensionUnit` says that this transformation makes $F \circledast G$ a pointwise left Kan extension.

So the components of the unit are maps $F(x) \otimes G(y) \to (F \circledast G)(x \otimes y)$, and a natural transformation $F \circledast G \to H$ is the same as a family of maps $F(x) \otimes G(y) \to H(x \otimes y)$, natural in $x$ and $y$. This universal property is `CategoryTheory.MonoidalCategory.DayConvolution.corepresentableBy`. Two Day convolutions of the same functors are isomorphic, by `CategoryTheory.MonoidalCategory.DayConvolution.uniqueUpToIso`.

The class `CategoryTheory.MonoidalCategory.DayConvolutionUnit U` says that $U : C \to V$ is the left Kan extension of the object $\mathbb{1}_V$ along the object $\mathbb{1}_C$, with the map $\mathbb{1}_V \to U(\mathbb{1}_C)$ given by `CategoryTheory.MonoidalCategory.DayConvolutionUnit.can`. For $V$ with coproducts this is $U(c) = \coprod_{\mathrm{Hom}(\mathbb{1}, c)} \mathbb{1}_V$.

**Theorem.** If the Day convolutions exist and the tensor product of $V$ preserves the colimits that define them, then the associator `CategoryTheory.MonoidalCategory.DayConvolution.associator` and the unitors make $C \to V$ a monoidal category for $\circledast$.

*Proof sketch.* Both $(F \circledast G) \circledast H$ and $F \circledast (G \circledast H)$ are left Kan extensions of $(x, y, z) \mapsto F(x) \otimes G(y) \otimes H(z)$ along the triple tensor product. The proposition on external products gives this for each side, and the associator of $C$ identifies the two triple tensor products. Two left Kan extensions of the same functor are isomorphic. The pentagon and the triangle follow from the uniqueness of maps out of a Kan extension. $\square$

#### Lawful structures and the type synonym

The category $C \to V$ already has the pointwise structure as an instance, so the library does not put the Day structure on it. Instead, the class `CategoryTheory.MonoidalCategory.LawfulDayConvolutionMonoidalCategoryStruct C V D` says that a category $D$ with a fully faithful functor $\iota : D \to (C \to V)$ has a tensor product that $\iota$ sends to Day convolution. The definition `CategoryTheory.MonoidalCategory.monoidalOfLawfulDayConvolutionMonoidalCategoryStruct` gives a monoidal category from it, and `CategoryTheory.MonoidalCategory.monoidalOfHasDayConvolutions` builds it from a functor $\iota$ whose image is closed under Day convolution and contains a unit.

The type synonym `CategoryTheory.MonoidalCategory.DayFunctor C V`, written `C ⊛⥤ V`, is a copy of $C \to V$ with this structure. The equivalence with the functor category is `CategoryTheory.MonoidalCategory.DayFunctor.equiv`. The universal property of the tensor product is in two parts: the unit `CategoryTheory.MonoidalCategory.DayFunctor.η` and the map `CategoryTheory.MonoidalCategory.DayFunctor.tensorDesc` that a family of maps $F(x) \otimes G(y) \to H(x \otimes y)$ gives. The maps out of the unit object are built by `CategoryTheory.MonoidalCategory.DayFunctor.unitDesc`.

The monoidal instance on `C ⊛⥤ V` needs that the left Kan extensions exist and that the functors $v \otimes -$ and $- \otimes v$ of $V$ preserve the colimits over the comma categories of the tensor product and of the unit. These hold when $C$ is small and $V$ is cocomplete and closed.

#### Braiding and internal hom

If $C$ and $V$ are braided, `CategoryTheory.MonoidalCategory.DayConvolution.braiding` is an isomorphism $F \circledast G \cong G \circledast F$. It is built from the components $F(x) \otimes G(y) \to G(y) \otimes F(x) \to (G \circledast F)(y \otimes x) \to (G \circledast F)(x \otimes y)$, which use the braiding of $V$ and of $C$. The lemmas `CategoryTheory.MonoidalCategory.DayConvolution.hexagon_forward` and `CategoryTheory.MonoidalCategory.DayConvolution.hexagon_reverse` are the hexagons, and `CategoryTheory.MonoidalCategory.DayConvolution.symmetry` says that the braiding is symmetric when $C$ and $V$ are symmetric.

If $V$ is closed, the internal hom of $F$ and $G$ is the end
$$[F, G](c) = \int_j [F(j), G(j \otimes c)].$$
The structure `CategoryTheory.MonoidalCategory.DayConvolutionInternalHom F G H` says that $H$ has the projections `CategoryTheory.MonoidalCategory.DayConvolutionInternalHom.π` that make $H(c)$ this end. From it the module builds the evaluation `CategoryTheory.MonoidalCategory.DayConvolutionInternalHom.ev_app` and the coevaluation `CategoryTheory.MonoidalCategory.DayConvolutionInternalHom.coev_app`, and proves the two triangle identities `CategoryTheory.MonoidalCategory.DayConvolutionInternalHom.left_triangle_components` and `CategoryTheory.MonoidalCategory.DayConvolutionInternalHom.right_triangle_components`. The module docstring says that the transport to a closed instance is a future step.

#### Monoidal structures from multifunctors

The usual constructor of a monoidal category asks for the pentagon at each quadruple of objects. The definition `CategoryTheory.MonoidalCategory.ofBifunctor` takes a bifunctor `tensor : C ⥤ C ⥤ C`, a unit object, an associator as a natural isomorphism of trifunctors, two unitors as natural isomorphisms of functors, and the pentagon and the triangle as equations of natural transformations. The pentagon is the equation `CategoryTheory.MonoidalCategory.ofBifunctor.Pentagon.firstMap tensor associator = CategoryTheory.MonoidalCategory.ofBifunctor.Pentagon.secondMap tensor associator` of maps between quadrifunctors. This form is convenient when the tensor product is a composite of known functors, because the naturality conditions come with the functors.

The same idea gives the constructors `CategoryTheory.Functor.LaxMonoidal.ofBifunctor`, `CategoryTheory.Functor.OplaxMonoidal.ofBifunctor` and `CategoryTheory.Functor.Monoidal.ofBifunctor`. For a lax monoidal functor, the tensorator is a natural transformation $F(-) \otimes F(-) \to F(- \otimes -)$ of bifunctors, and the associativity is an equation of trifunctor maps. In the module `Mathlib.CategoryTheory.Monoidal.Braided.Multifunctor`, `CategoryTheory.BraidedCategory.ofBifunctor` takes a braiding as a natural isomorphism between `CategoryTheory.MonoidalCategory.curriedTensor C` and its flip, with the two hexagons as equations of trifunctor maps. `CategoryTheory.SymmetricCategory.ofCurried` adds the symmetry.

#### Common errors

1. The tensor product on `C ⥤ V` is pointwise. To use Day convolution, work in `C ⊛⥤ V` and move functors with `CategoryTheory.MonoidalCategory.DayFunctor.equiv`, or use the class `CategoryTheory.MonoidalCategory.DayConvolution` on chosen pairs of functors.
2. The notations $\boxtimes$ and $\circledast$ are scoped. Open the namespaces CategoryTheory.MonoidalCategory.ExternalProduct and CategoryTheory.MonoidalCategory.DayConvolution before using them.
3. `CategoryTheory.MonoidalCategory.DayConvolutionInternalHom` is data for one triple of functors, not a closed structure. Do not look for a closed instance on `C ⊛⥤ V`.

### Exercises

1. (A) For $C$ the discrete monoidal category on a monoid $M$ and $V$ the category of sets, compute $F \circledast G$.
2. (A) Let $V$ be the category of sets. Show that the Day convolution of the corepresentable functors $\mathrm{Hom}(a, -)$ and $\mathrm{Hom}(b, -)$ is $\mathrm{Hom}(a \otimes b, -)$, using the coend formula.
3. (B) Show that the Day convolution unit for $V$ the category of sets is the functor $\mathrm{Hom}(\mathbb{1}, -)$.
4. (B) For $C$ the discrete category on $\mathbb{N}$ with addition and $V$ the category of abelian groups, show that $\circledast$ is the tensor product of graded abelian groups.
5. (B) Rebuild the monoidal structure of the category of types with `CategoryTheory.MonoidalCategory.ofBifunctor`, and state the pentagon equation as an equation of quadrifunctor maps.
6. (C) Compute the end formula for $[F, G](c)$ in Exercise 1 and check the bijection between maps $F \circledast H \to G$ and maps $H \to [F, G]$.

### Reference

<?reference?>
