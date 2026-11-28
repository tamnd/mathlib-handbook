---
title: Functor categories, endofunctors and linear monoidal categories
kind: api
modules:
  - Mathlib.CategoryTheory.Pi.Monoidal
  - Mathlib.CategoryTheory.Monoidal.FunctorCategory
  - Mathlib.CategoryTheory.Monoidal.NaturalTransformation
  - Mathlib.CategoryTheory.Monoidal.End
  - Mathlib.CategoryTheory.Monoidal.Preadditive
  - Mathlib.CategoryTheory.Monoidal.Linear
  - Mathlib.CategoryTheory.Monoidal.Functor.Types
  - Mathlib.CategoryTheory.Monoidal.Types.Coyoneda
explains:
  E2: [CategoryTheory.Pi.monoidalCategory, CategoryTheory.Monoidal.functorCategoryMonoidal, CategoryTheory.Monoidal.functorCategoryBraided, CategoryTheory.NatTrans.IsMonoidal, CategoryTheory.LaxMonoidalFunctor.Hom, CategoryTheory.LaxMonoidalFunctor.isoOfComponents, CategoryTheory.equivOfTensorIsoUnit, CategoryTheory.MonoidalPreadditive, CategoryTheory.leftDistributor, CategoryTheory.MonoidalLinear]
  E1: auto
families: []
requires: [V24.C01, V24.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Functor categories, endofunctors and linear monoidal categories

### Overview

A monoidal structure on a category $D$ gives a monoidal structure on every functor category $C \to D$, with the tensor product computed at each object. A family of monoidal categories gives a monoidal structure on the product category, with the tensor product computed in each factor. These two constructions are the most common sources of new monoidal categories after the constructions of Section 4.

The functors between two monoidal categories form a category, and the natural transformations that respect the monoidal structure make the lax monoidal functors into a category too. For one category $C$, the endofunctors of $C$ form a monoidal category under composition, and a monoidal functor into it is an *action* of a monoidal category on $C$. When the hom sets of a monoidal category are abelian groups or modules, the tensor product must be additive or linear in each variable. This section gives these structures, with two small results that connect monoidal functors to the category of types.

### The library around it

#### Pointwise structures

Let $C$ be a category and let $D$ be a monoidal category. The instance `CategoryTheory.Monoidal.functorCategoryMonoidal` makes the functor category `C ⥤ D` monoidal, with
$$(F \otimes G)(X) = F(X) \otimes G(X), \qquad \mathbb{1}(X) = \mathbb{1}_D.$$
The tensor product of two natural transformations has the components $\alpha_X \otimes \beta_X$, and the associator and the unitors have the components of those of $D$. The functors and the natural transformations of the construction are `CategoryTheory.Monoidal.FunctorCategory.tensorObj` and `CategoryTheory.Monoidal.FunctorCategory.tensorHom`. The lemma `CategoryTheory.Monoidal.FunctorCategory.tensorObj_obj` computes the value of a tensor product at an object. When $D$ is braided or symmetric, so is `C ⥤ D`, by `CategoryTheory.Monoidal.functorCategoryBraided` and `CategoryTheory.Monoidal.functorCategorySymmetric`.

The pointwise structure is compatible with the two kinds of whiskering. A lax monoidal functor $L : D \to E$ gives a lax monoidal functor `(Functor.whiskeringRight C D E).obj L` from `C ⥤ D` to `C ⥤ E`, by `CategoryTheory.Functor.LaxMonoidal.whiskeringRight`; the oplax and the strong forms are also instances. For every functor $F : C \to D$, precomposition with $F$ is a monoidal functor from `D ⥤ E` to `C ⥤ E`, by `CategoryTheory.Functor.Monoidal.whiskeringLeft`. So an equivalence $C \simeq D$ gives a monoidal equivalence of the functor categories into $E$.

Let $(C_i)_{i \in I}$ be a family of monoidal categories. The instance `CategoryTheory.Pi.monoidalCategory` makes the product `∀ i, C i` monoidal, with $(X \otimes Y)_i = X_i \otimes Y_i$. The instances `CategoryTheory.Pi.braidedCategory` and `CategoryTheory.Pi.symmetricCategory` give the braided and the symmetric cases. When each $C_i$ is closed, the product is closed by `CategoryTheory.Pi.monoidalClosed`, with the internal hom `CategoryTheory.Pi.ihom` computed in each factor. Each projection `CategoryTheory.Pi.eval C i` is a monoidal functor. A family of lax monoidal functors $F_i : D \to C_i$ gives a lax monoidal functor into the product by `CategoryTheory.Pi.laxMonoidalPi'`, and a family $F_i : D_i \to C_i$ gives one between products by `CategoryTheory.Pi.laxMonoidalPi`. The strong forms are `CategoryTheory.Pi.monoidalPi'` and `CategoryTheory.Pi.monoidalPi`.

#### Monoidal natural transformations

Let $F_1$ and $F_2$ be lax monoidal functors from $C$ to $D$, with unit maps $\varepsilon_i : \mathbb{1} \to F_i(\mathbb{1})$ and tensor maps $\mu_i : F_i(X) \otimes F_i(Y) \to F_i(X \otimes Y)$. A natural transformation $\tau : F_1 \to F_2$ is *monoidal* if
$$\tau_{\mathbb{1}} \circ \varepsilon_1 = \varepsilon_2, \qquad \tau_{X \otimes Y} \circ \mu_1 = \mu_2 \circ (\tau_X \otimes \tau_Y).$$
The class `CategoryTheory.NatTrans.IsMonoidal` holds these two equations. The identity and the composite of monoidal transformations are monoidal, by `CategoryTheory.NatTrans.IsMonoidal.id` and `CategoryTheory.NatTrans.IsMonoidal.comp`. Whiskering and horizontal composition also keep the property, by `CategoryTheory.NatTrans.IsMonoidal.whiskerLeft`, `CategoryTheory.NatTrans.IsMonoidal.whiskerRight` and `CategoryTheory.NatTrans.IsMonoidal.hcomp`. The inverse of a monoidal natural isomorphism is monoidal, by `CategoryTheory.Iso.instIsMonoidalInvFunctor`. For a monoidal equivalence, the unit and the counit are monoidal transformations.

The bundled lax monoidal functors are the structure `CategoryTheory.LaxMonoidalFunctor`. A morphism of bundled functors is the structure `CategoryTheory.LaxMonoidalFunctor.Hom`: a natural transformation with an instance of `CategoryTheory.NatTrans.IsMonoidal`. With these morphisms the bundled functors form a category, by `CategoryTheory.LaxMonoidalFunctor.instCategory`. The function `CategoryTheory.LaxMonoidalFunctor.homMk` makes a morphism from a monoidal transformation, and `CategoryTheory.LaxMonoidalFunctor.isoMk` makes an isomorphism from a natural isomorphism whose forward map is monoidal. The function `CategoryTheory.LaxMonoidalFunctor.isoOfComponents` takes a family of isomorphisms of the components, naturality and the two equations above, and gives the isomorphism.

#### Endofunctors and actions

The definition `CategoryTheory.endofunctorMonoidalCategory` makes `C ⥤ C` monoidal, with $F \otimes G = F ⋙ G$ and the identity functor as unit. So $(F \otimes G)(X) = G(F(X))$. The docstring of the definition says that this is the monoidal opposite of the structure that most books use, where $F \otimes G = F \circ G$. It is a definition and not a global instance, because it is a different structure from the pointwise one of `CategoryTheory.Monoidal.functorCategoryMonoidal` when $C$ is monoidal.

For a monoidal category $C$, the functor `CategoryTheory.MonoidalCategory.tensoringRight C`, which sends $X$ to $- \otimes X$, is monoidal into the endofunctors, by `CategoryTheory.MonoidalCategory.instMonoidalFunctorTensoringRight`. The tensor map is the associator: $(- \otimes X) ⋙ (- \otimes Y)$ sends $Z$ to $(Z \otimes X) \otimes Y \cong Z \otimes (X \otimes Y)$. The order of composition in `CategoryTheory.endofunctorMonoidalCategory` is the one that makes this map go in the right direction.

Let $M$ be a monoidal category and let $F : M \to (C \to C)$ be a monoidal functor. Then $F$ sends invertible objects to auto-equivalences.

**Proposition.** If $m \otimes n \cong \mathbb{1}$ in $M$, then $F(m) ⋙ F(n) \cong \mathrm{id}_C$.

*Proof.* The composite $F(m) ⋙ F(n)$ is $F(m) \otimes F(n)$ in the monoidal category of endofunctors. The tensor isomorphism of $F$ gives $F(m) \otimes F(n) \cong F(m \otimes n)$, the given isomorphism gives $F(m \otimes n) \cong F(\mathbb{1})$, and the inverse of the unit isomorphism gives $F(\mathbb{1}) \cong \mathrm{id}_C$. $\square$

This is `CategoryTheory.unitOfTensorIsoUnit`. If also $n \otimes m \cong \mathbb{1}$, and the two isomorphisms satisfy one compatibility with the associator and the unitors, then `CategoryTheory.equivOfTensorIsoUnit` gives an equivalence $C \simeq C$ with functor $F(m)$ and inverse $F(n)$. The compatibility is the triangle identity of the equivalence.

#### Preadditive and linear monoidal categories

Let $C$ be a preadditive monoidal category. The class `CategoryTheory.MonoidalPreadditive` says that the whiskerings are additive: $X \triangleleft 0 = 0$, $0 \triangleright X = 0$, $X \triangleleft (f + g) = X \triangleleft f + X \triangleleft g$ and the same on the right. The fields are `CategoryTheory.MonoidalPreadditive.whiskerLeft_add` and three others. It follows that the tensor product of morphisms is additive in each variable, by `CategoryTheory.MonoidalPreadditive.tensor_add` and the lemmas next to it, and that $- \otimes X$ and $X \otimes -$ are additive functors, by `CategoryTheory.tensorLeft_additive` and `CategoryTheory.tensorRight_additive`. The result `CategoryTheory.monoidalPreadditive_of_faithful` moves the property back along a faithful additive monoidal functor.

An additive functor preserves the finite biproducts. So in a monoidal preadditive category with finite biproducts, the tensor product distributes over them.

**Proposition.** For an object $X$ and a finite family $(Y_j)_{j \in J}$ there is an isomorphism $X \otimes \bigoplus_j Y_j \cong \bigoplus_j (X \otimes Y_j)$, natural in the data, whose components are $X \triangleleft \iota_j$ and $X \triangleleft \pi_j$.

The isomorphism is `CategoryTheory.leftDistributor`, defined as the image of the biproduct under the additive functor $X \otimes -$. The right form is `CategoryTheory.rightDistributor`. The lemmas `CategoryTheory.leftDistributor_assoc` and `CategoryTheory.leftDistributor_rightDistributor_assoc` relate the distributors to the associator, and the lemmas `CategoryTheory.leftDistributor_ext_left` and `CategoryTheory.leftDistributor_ext_right` reduce an equality of maps out of or into $X \otimes \bigoplus_j Y_j$ to the components.

For a ring $R$ and an $R$-linear category $C$, the class `CategoryTheory.MonoidalLinear R C` says that the whiskerings commute with the scalars: $X \triangleleft (r \cdot f) = r \cdot (X \triangleleft f)$ and $(r \cdot f) \triangleright X = r \cdot (f \triangleright X)$. Then $X \otimes -$ and $- \otimes X$ are linear functors, by `CategoryTheory.tensorLeft_linear` and `CategoryTheory.tensorRight_linear`. The category of modules over a commutative ring is the main example.

#### Two lax monoidal functors into types

The category of types is monoidal with the cartesian product, as in Section 1. A lawful applicative functor `F : Type u → Type u` gives a lax monoidal functor `CategoryTheory.ofTypeFunctor F`, by the instance `CategoryTheory.instLaxMonoidalOfTypeFunctor`. The unit map sends the point to `pure PUnit.unit`, and the tensor map sends a pair $(p, q)$ to `Prod.mk <$> p <*> q`. The laws of a lawful applicative functor give the laws of a lax monoidal functor.

For a monoidal category $C$, the functor of points $\mathrm{Hom}(\mathbb{1}, -) : C \to \mathbf{Type}$, which is `CategoryTheory.coyoneda.obj (op (𝟙_ C))`, is lax monoidal by the instance `CategoryTheory.instLaxMonoidalObjOppositeFunctorTypeCoyonedaOpTensorUnit`. Two points $f : \mathbb{1} \to X$ and $g : \mathbb{1} \to Y$ go to the point $\lambda^{-1}_{\mathbb{1}} ≫ (f \otimes g)$ of $X \otimes Y$, and the unit map picks the identity of $\mathbb{1}$. This functor is not strong monoidal in general: in the category of abelian groups with the tensor product, a point of $A \otimes B$ need not be a pure tensor.

#### Common errors

1. The tensor product of `CategoryTheory.endofunctorMonoidalCategory` is `F ⋙ G`, which is $G \circ F$. A text that writes $F \otimes G = F \circ G$ uses the monoidal opposite, so the order of the factors must change when a result is moved.
2. The category `C ⥤ C` of a monoidal category $C$ has two monoidal structures, the pointwise one and the composition. Only the pointwise one is an instance; activate the other with `attribute [local instance] CategoryTheory.endofunctorMonoidalCategory`.
3. A natural transformation between lax monoidal functors is not a morphism of `CategoryTheory.LaxMonoidalFunctor` until `CategoryTheory.NatTrans.IsMonoidal` is proved for it; both equations, the unit and the tensor, are necessary.

### Exercises

1. (A) Show that the evaluation functor at an object $X$, from `C ⥤ D` with the pointwise structure to $D$, is strong monoidal.
2. (A) Show that the identity natural transformation of a lax monoidal functor satisfies the two equations of `CategoryTheory.NatTrans.IsMonoidal`.
3. (B) Prove that the tensor product of morphisms in a monoidal preadditive category satisfies $(f + g) \otimes h = f \otimes h + g \otimes h$.
4. (B) Show that for the option functor, the lax monoidal structure from its applicative instance sends two present values $a$ and $b$ to the present value $(a, b)$, and sends every other pair to the empty value.
5. (B) For a monoid $M$ viewed as a discrete monoidal category and a monoidal functor $F$ from it to the endofunctors of $C$, show that each $F(m)$ with $m$ invertible is an auto-equivalence of $C$.
6. (C) Prove that if $D$ is braided, then the braiding of the pointwise structure on `C ⥤ D` satisfies the hexagon axioms, starting from those of $D$.

### Reference

<?reference?>
