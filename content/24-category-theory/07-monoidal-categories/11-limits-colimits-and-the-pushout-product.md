---
title: Limits, colimits and the pushout-product
kind: api
modules:
  - Mathlib.CategoryTheory.Monoidal.Limits.Basic
  - Mathlib.CategoryTheory.Monoidal.Limits.Cokernels
  - Mathlib.CategoryTheory.Monoidal.Limits.Colimits
  - Mathlib.CategoryTheory.Monoidal.Limits.HasLimits
  - Mathlib.CategoryTheory.Monoidal.Limits.Preserves
  - Mathlib.CategoryTheory.Monoidal.Limits.Shapes.Pullback
  - Mathlib.CategoryTheory.Monoidal.PushoutProduct
  - Mathlib.CategoryTheory.Monoidal.Braided.PushoutObjObj
  - Mathlib.CategoryTheory.Monoidal.Arrow
explains:
  E2: [CategoryTheory.Limits.IsColimit.tensor₂, CategoryTheory.Limits.IsColimit.tensor, CategoryTheory.Limits.CokernelCofork.isColimitTensor, CategoryTheory.MonoidalCategory.Limits.preservesColimit_curriedTensor, CategoryTheory.MonoidalCategory.Limits.preservesColimit_of_braided_and_preservesColimit_tensor_left, CategoryTheory.MonoidalCategory.Arrow.pushoutProduct, CategoryTheory.MonoidalCategory.Arrow.pullbackHom, CategoryTheory.MonoidalCategory.Arrow.PushoutProduct.associator, CategoryTheory.MonoidalCategory.Arrow.PushoutProduct.symmetricCategory, CategoryTheory.Functor.PushoutObjObj.flipTensor]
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

## Limits, colimits and the pushout-product

### Overview

This section is about the interaction of the tensor product with limits and colimits. Three questions occur often. Is the limit functor compatible with the tensor product? When is the tensor product of two colimits a colimit? When does $X \otimes -$ preserve a colimit, given that $- \otimes X$ does?

The last part of the section is about the arrow category. In a monoidal category with pushouts, two maps $f : A \to B$ and $g : X \to Y$ have a pushout-product $f \mathbin{\square} g$, a map from the pushout of $A \otimes Y \leftarrow A \otimes X \to B \otimes X$ to $B \otimes Y$. This construction is the base of the theory of monoidal model categories. When $C$ is cartesian closed and braided, the pushout-product makes the arrow category of $C$ symmetric monoidal and closed.

### The library around it

#### The limit functor is lax monoidal

Let $C$ be a monoidal category with limits of shape $J$. Give `J ⥤ C` the pointwise monoidal structure of Section 5. The instance `CategoryTheory.Limits.instLaxMonoidalFunctorLim` makes the limit functor lax monoidal. The unit map is $\mathbb{1} \to \lim \mathbb{1}$, the map to the limit of the constant functor. The tensor map $\lim F \otimes \lim G \to \lim (F \otimes G)$ has the components $\pi_j \otimes \pi_j$. The lemmas `CategoryTheory.Limits.lim_ε_π` and `CategoryTheory.Limits.lim_μ_π` give the composites of these maps with the projections.

The map $\lim F \otimes \lim G \to \lim (F \otimes G)$ is not an isomorphism in general. Let $C$ be the category of abelian groups with the tensor product and let $J$ be the discrete category on two objects. For $F = G = (\mathbb{Z}, \mathbb{Z})$ the map is $\mathbb{Z}^2 \otimes \mathbb{Z}^2 \to \mathbb{Z} \times \mathbb{Z}$, from a group of rank 4 to a group of rank 2.

#### Tensor products of colimits

Let $F_1 : J_1 \to C$ and $F_2 : J_2 \to C$ have the cocones $c_1$ and $c_2$. The cocone `CategoryTheory.Limits.Cocone.tensor₂ c₁ c₂` has the point $c_1.\mathrm{pt} \otimes c_2.\mathrm{pt}$ and is a cocone over the external product $F_1 \boxtimes F_2 : J_1 \times J_2 \to C$ of Section 10.

**Proposition.** If $c_1$ and $c_2$ are colimit cocones and the bifunctor `CategoryTheory.MonoidalCategory.curriedTensor C` preserves the colimits of $F_1$ and $F_2$ in each variable, then `CategoryTheory.Limits.Cocone.tensor₂ c₁ c₂` is a colimit cocone.

*Proof sketch.* A map out of $\mathrm{colim}_{(j_1, j_2)} F_1(j_1) \otimes F_2(j_2)$ is a colimit first over $j_1$ and then over $j_2$. The functor $- \otimes F_2(j_2)$ preserves the colimit over $j_1$, so the inner colimit is $c_1.\mathrm{pt} \otimes F_2(j_2)$. The functor $c_1.\mathrm{pt} \otimes -$ preserves the colimit over $j_2$, so the outer colimit is $c_1.\mathrm{pt} \otimes c_2.\mathrm{pt}$. $\square$

The result is `CategoryTheory.Limits.IsColimit.tensor₂`. For two functors $F_1, F_2 : J \to C$ on the same category, `CategoryTheory.Limits.Cocone.tensor` is a cocone over the pointwise tensor product $F_1 \otimes F_2$ with the same point. `CategoryTheory.Limits.IsColimit.tensor` says that it is a colimit cocone when $J$ is sifted. Sifted means that the diagonal $J \to J \times J$ is final, so the colimit over $J \times J$ is the colimit over the diagonal. Filtered categories and the categories with finite coproducts are sifted. Reflexive coequalizer diagrams are also sifted.

The module `Mathlib.CategoryTheory.Monoidal.Limits.Cokernels` gives the preadditive case. Let $c_1$ and $c_2$ be cokernel coforks of $f_1 : X_1 \to Y_1$ and $f_2 : X_2 \to Y_2$ in a monoidal preadditive category. Then `CategoryTheory.Limits.CokernelCofork.tensor` is a cokernel cofork of the map $(X_1 \otimes Y_2) \sqcup (Y_1 \otimes X_2) \to Y_1 \otimes Y_2$ with the point $c_1.\mathrm{pt} \otimes c_2.\mathrm{pt}$. `CategoryTheory.Limits.CokernelCofork.isColimitTensor` says that it is a colimit when $c_1$ and $c_2$ are colimits and the tensor products by the relevant objects keep the cokernels. For modules over a commutative ring this is the formula $M_1/N_1 \otimes M_2/N_2 \cong (M_1 \otimes M_2)/(N_1 \otimes M_2 + M_1 \otimes N_2)$, with images in place of $N_1 \otimes M_2$ and $M_1 \otimes N_2$.

#### Preservation on both sides

In a braided category, $X \otimes - \cong - \otimes X$, so a colimit preserved by one functor is preserved by the other. The instance `CategoryTheory.MonoidalCategory.Limits.preservesColimit_of_braided_and_preservesColimit_tensor_left` goes from `CategoryTheory.MonoidalCategory.tensorLeft` to `CategoryTheory.MonoidalCategory.tensorRight`. The opposite direction, `CategoryTheory.MonoidalCategory.Limits.preservesColimit_of_braided_and_preservesColimit_tensor_right`, is a lemma and not an instance, to avoid an instance loop. The limit versions have the same form.

The lemma `CategoryTheory.MonoidalCategory.Limits.preservesColimit_curriedTensor` says that the functor `CategoryTheory.MonoidalCategory.curriedTensor C`, from $C$ to `C ⥤ C`, preserves a colimit of $F$ when each `CategoryTheory.MonoidalCategory.tensorRight c` preserves it. Colimits in a functor category are computed pointwise, so this is a statement at each $c$.

#### Whiskered lemmas for colimits and pushouts

The modules `Mathlib.CategoryTheory.Monoidal.Limits.HasLimits` and `Mathlib.CategoryTheory.Monoidal.Limits.Shapes.Pullback` add whiskered forms of the standard lemmas. For a lemma $f \gg g = h$ on colimits or pushouts, they state $Q ◁ f \gg Q ◁ g = Q ◁ h$ and the right version, so that the simplifier can use them inside a tensor product. Examples are `CategoryTheory.MonoidalCategory.Limits.colimit.whiskerLeft_ι_desc`, `CategoryTheory.MonoidalCategory.Limits.pushout.whiskerLeft_condition` and `CategoryTheory.MonoidalCategory.IsPushout.inl_desc_whiskerRight`. The docstrings say that these modules exist to support the monoidal structure on the arrow category.

#### The pushout-product and the pullback-hom

Let $C$ be monoidal with pushouts. The bifunctor `CategoryTheory.MonoidalCategory.Arrow.pushoutProduct` on `Arrow C` sends $f : A \to B$ and $g : X \to Y$ to the map
$$f \mathbin{\square} g : (B \otimes X) \sqcup_{A \otimes X} (A \otimes Y) \to B \otimes Y.$$
The notation $f \mathbin{\square} g$ is scoped. If $C$ is also closed with pullbacks, `CategoryTheory.MonoidalCategory.Arrow.pullbackHom` sends $f$ and $g$ to the map
$$[B, X] \to [A, X] \times_{[A, Y]} [B, Y].$$
This is the pullback-hom, and the notation for it is scoped too.

**Example.** In the category of topological spaces, the pushout-product of the inclusions $S^{m-1} \to D^m$ and $S^{n-1} \to D^n$ is the inclusion $S^{m+n-1} \to D^{m+n}$, up to homeomorphism. This is the reason why products of cell complexes are cell complexes.

The structure maps are `CategoryTheory.MonoidalCategory.Arrow.PushoutProduct.associator`, `CategoryTheory.MonoidalCategory.Arrow.PushoutProduct.leftUnitor`, `CategoryTheory.MonoidalCategory.Arrow.PushoutProduct.rightUnitor` and, for braided $C$, `CategoryTheory.MonoidalCategory.Arrow.PushoutProduct.braiding`.

**Theorem.** Let $C$ be cartesian monoidal, closed and braided, with pushouts and an initial object. Then the pushout-product makes `Arrow C` a symmetric monoidal category with the unit $\emptyset \to \mathbb{1}$. If $C$ also has pullbacks, the pullback-hom makes it monoidal closed.

*Proof sketch.* In a cartesian closed category, $X \otimes -$ is a left adjoint, so it preserves pushouts and the initial object. Then $(f \mathbin{\square} g) \mathbin{\square} h$ and $f \mathbin{\square} (g \mathbin{\square} h)$ are both the map to $B \otimes Y \otimes W$ from the colimit of the cube of $A$, $B$, $X$, $Y$, $V$, $W$ without its last vertex, and the associator of $C$ identifies the two. For the unit, $X \otimes \emptyset \cong \emptyset$, so $f \mathbin{\square} (\emptyset \to \mathbb{1})$ is $f$; this is `CategoryTheory.MonoidalCategory.Arrow.PushoutProduct.isInitialIsTerminalIso`. A commutative square from $f \mathbin{\square} g$ to $h$ is the same as a commutative square from $g$ to the map `pullbackHom` of $f$ and $h$, by the adjunction of $C$ applied to each corner. $\square$

The monoidal structure, the braided instance and `CategoryTheory.MonoidalCategory.Arrow.PushoutProduct.symmetricCategory` are scoped instances in the namespace CategoryTheory.MonoidalCategory.Arrow.PushoutProduct. The closed structure is a scoped instance in the same namespace. The cartesian hypothesis is the reason why the unit and the initial object have this simple form.

#### Pushout objects and braiding

The structure `CategoryTheory.Functor.PushoutObjObj` of a bifunctor holds a chosen pushout for the pushout-product of two maps, for any bifunctor. In a braided category, `CategoryTheory.Functor.PushoutObjObj.flipTensor` turns such a structure for the tensor product and the maps $f_1$, $f_2$ into one for $f_2$, $f_1$, by the braiding.

#### Common errors

1. `CategoryTheory.Limits.IsColimit.tensor` needs a sifted index category. For a coproduct of two objects the tensor product of colimits is not the colimit of the pointwise tensor product; use `CategoryTheory.Limits.IsColimit.tensor₂` over $J_1 \times J_2$.
2. The monoidal structure on `Arrow C` is scoped. Without `open CategoryTheory.MonoidalCategory.Arrow.PushoutProduct`, the symbol $\otimes$ on arrows does not resolve.
3. `CategoryTheory.MonoidalCategory.Limits.preservesColimit_of_braided_and_preservesColimit_tensor_right` is a lemma. Add it as a local instance when the proof needs `CategoryTheory.MonoidalCategory.tensorLeft` from `CategoryTheory.MonoidalCategory.tensorRight`.

### Exercises

1. (A) In the category of sets with the cartesian product, describe the unit map and the tensor map of the lax monoidal limit functor for $J$ the discrete category on two objects.
2. (A) Show that the pushout-product of $\emptyset \to A$ and $\emptyset \to X$ in a cartesian closed category is $\emptyset \to A \times X$.
3. (B) Show that the pushout-product of two monomorphisms of sets is a monomorphism.
4. (B) Use `CategoryTheory.Limits.CokernelCofork.isColimitTensor` to compute $\mathbb{Z}/m \otimes \mathbb{Z}/n$ for abelian groups.
5. (B) Show that the pullback-hom of $f : A \to B$ and $Y \to 1$ in the category of sets is the map $Y^B \to Y^A$ given by restriction.
6. (C) Prove that $f \mathbin{\square} g$ is an isomorphism when $f$ is an isomorphism, in a cartesian closed category with pushouts.

### Reference

<?reference?>
