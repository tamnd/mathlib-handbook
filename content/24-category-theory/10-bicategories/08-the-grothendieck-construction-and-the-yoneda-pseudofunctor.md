---
title: The Grothendieck construction and the Yoneda pseudofunctor
kind: api
modules:
  - Mathlib.CategoryTheory.Bicategory.Grothendieck
  - Mathlib.CategoryTheory.Bicategory.Functor.Cat
  - Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
  - Mathlib.CategoryTheory.Bicategory.Yoneda
explains:
  E2: [CategoryTheory.Pseudofunctor.Grothendieck, CategoryTheory.Pseudofunctor.Grothendieck.forget, CategoryTheory.Pseudofunctor.Grothendieck.map, CategoryTheory.Pseudofunctor.CoGrothendieck, CategoryTheory.Pseudofunctor.ObjectProperty, CategoryTheory.Pseudofunctor.ObjectProperty.IsClosedUnderMapObj, CategoryTheory.Pseudofunctor.ObjectProperty.fullsubcategory, CategoryTheory.Bicategory.yoneda₀, CategoryTheory.Bicategory.postcomp₂, CategoryTheory.Bicategory.yoneda]
  E1: auto
families: []
requires: [V24.C02, V24.C03]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The Grothendieck construction and the Yoneda pseudofunctor

### Overview

A pseudofunctor from `LocallyDiscrete 𝒮` to `Cat` is a family of categories $F(S)$, one for each object $S$ of a category $\mathcal{S}$, with a functor $F(f) : F(R) \to F(S)$ for each morphism $f : R \to S$, that respects identities and composites up to given natural isomorphisms. Such indexed categories appear as the categories of sheaves or modules over the objects of a site, with the pullback or pushforward functors. The Grothendieck construction puts all the fibres $F(S)$ together into one category over $\mathcal{S}$.

This section has three parts. The first is the Grothendieck construction of a pseudofunctor to `Cat`, in a covariant and a contravariant form. The second is the API for pseudofunctors to `Cat`: naturality lemmas and full sub-pseudofunctors defined by a property of objects. The last is the Yoneda pseudofunctor of a bicategory, which sends an object $x$ to the pseudofunctor $a \mapsto (a \to x)$.

### The library around it

#### The Grothendieck construction

Let $F$ be a pseudofunctor from `LocallyDiscrete 𝒮` to `Cat`. The category `Pseudofunctor.Grothendieck F`, with the scoped notation `∫ F`, has:

1. as objects, the pairs of an object `base : 𝒮` and an object `fiber` of $F(\mathrm{base})$;
2. as morphisms from $X$ to $Y$, the pairs of a morphism `base : X.base ⟶ Y.base` and a morphism `fiber : (F.map base.toLoc).obj X.fiber ⟶ Y.fiber` in the fibre of $Y$.

The structure of morphisms is `Pseudofunctor.Grothendieck.Hom`. The identity of $X$ has the identity of $X.\mathrm{base}$ and the component of `F.mapId` at $X.\mathrm{fiber}$. The composite of $(f, \varphi) : X \to Y$ and $(g, \psi) : Y \to Z$ has the base $f \gg g$ and the fibre
$$F(f \gg g)(X) \to F(g)(F(f)(X)) \xrightarrow{F(g)(\varphi)} F(g)(Y) \xrightarrow{\psi} Z,$$
where the first map is the component of `F.mapComp f g`.

**Proposition.** These data form a category.

*Proof sketch.* The unit laws follow from the compatibility of `mapComp` with `mapId`, which is the unit axiom of a pseudofunctor, and the naturality of the comparisons. Associativity follows from the associativity axiom of a pseudofunctor, `Pseudofunctor.mapComp_assoc_right_hom`, which relates the two ways to decompose $F(f \gg g \gg h)$, with the naturality of `mapComp` in the fibre. Since `LocallyDiscrete 𝒮` is strict, the associators of the base are identities. $\square$

This is the instance `Pseudofunctor.Grothendieck.category`. Two morphisms are equal when their bases are equal and their fibres agree up to `eqToHom`, `Pseudofunctor.Grothendieck.Hom.ext`. The projection `Pseudofunctor.Grothendieck.forget F : ∫ F ⥤ 𝒮` keeps the base.

A strong transformation $\alpha : F \to G$ of Section 5 gives a functor `Pseudofunctor.Grothendieck.map α : ∫ F ⥤ ∫ G` over $\mathcal{S}$, which applies $\alpha$ in each fibre: `Pseudofunctor.Grothendieck.map_comp_forget` says that it commutes with the projections. It is functorial in $\alpha$ up to equality, `Pseudofunctor.Grothendieck.map_id_eq` and `Pseudofunctor.Grothendieck.map_comp_eq`, with the matching isomorphisms `Pseudofunctor.Grothendieck.mapIdIso` and `Pseudofunctor.Grothendieck.mapCompIso`.

The contravariant form starts from a pseudofunctor $F$ from `LocallyDiscrete 𝒮ᵒᵖ` to `Cat`. The category `Pseudofunctor.CoGrothendieck F`, with the notation `∫ᶜ F`, has the same objects, and a morphism from $X$ to $Y$ is a pair of `base : X.base ⟶ Y.base` and `fiber : X.fiber ⟶ (F.map base.op.toLoc).obj Y.fiber` in the fibre of $X$. The projection is `Pseudofunctor.CoGrothendieck.forget`, and `Pseudofunctor.CoGrothendieck.map` is the functor for a strong transformation. Pseudofunctors on the opposite category are the usual form of fibred categories, where pullback goes in the opposite direction of the morphisms of the base.

The Grothendieck construction for a functor $\mathcal{S} \to$ `Cat`, without the comparison isomorphisms, is the category `Grothendieck`. The two constructions have the same objects and morphisms when the pseudofunctor comes from a functor, but Mathlib does not yet deduce one from the other.

#### Naturality lemmas for pseudofunctors to Cat

For a pseudofunctor $F$ from a bicategory to `Cat`, the comparison isomorphisms `F.mapId' f hf` and `F.mapComp' f g fg hfg` of Section 4 are natural isomorphisms of functors. The module `Mathlib.CategoryTheory.Bicategory.Functor.Cat` states this naturality for a morphism `a : X ⟶ Y` in the fibre: `Pseudofunctor.mapComp'_hom_naturality` says that
$$F(fg)(a) \gg (\mathrm{mapComp}')_Y = (\mathrm{mapComp}')_X \gg F(g)(F(f)(a)),$$
and `Pseudofunctor.mapId'_hom_naturality`, `Pseudofunctor.mapId'_inv_naturality` and `Pseudofunctor.mapComp'_inv_naturality` are the other cases. The lemmas `Pseudofunctor.mapComp'_naturality_1` and `Pseudofunctor.mapComp'_naturality_2` are the forms in which one side is already composed. These lemmas have the `reassoc` attribute, and they are the rules that `simp` needs in computations with the fibres.

#### Full sub-pseudofunctors

Let $F$ be a pseudofunctor from a bicategory $B$ to `Cat`. A structure `Pseudofunctor.ObjectProperty F` is a family of properties of objects, one for each category $F(X)$: the field `prop X` is an `ObjectProperty` of $F(X)$ in the sense of Chapter 1. The class `Pseudofunctor.ObjectProperty.IsClosedUnderMapObj P` says that each functor $F(f)$ sends objects with the property to objects with the property.

**Proposition.** If $P$ is closed under the functors $F(f)$, then the full subcategories of the objects with $P$ form a pseudofunctor from $B$ to `Cat`, with a strong transformation to $F$.

*Proof sketch.* The functor $F(f)$ restricts to a functor $P(X) \to P(Y)$ of full subcategories, `Pseudofunctor.ObjectProperty.map`, and each 2-morphism $f \to g$ restricts to a natural transformation, `Pseudofunctor.ObjectProperty.map₂`. The comparison isomorphisms of $F$ restrict to the full subcategories, since a full subcategory has the same morphisms, `Pseudofunctor.ObjectProperty.mapId` and `Pseudofunctor.ObjectProperty.mapComp`. The axioms hold because they hold in $F$. The inclusions of the full subcategories commute with the functors $F(f)$ on the nose, so they form a strong transformation with identity naturality isomorphisms. $\square$

This is `Pseudofunctor.ObjectProperty.fullsubcategory P`, with the inclusion `Pseudofunctor.ObjectProperty.ι P` and the lemma `Pseudofunctor.ObjectProperty.ι_naturality`. The class `Pseudofunctor.ObjectProperty.IsClosedUnderIsomorphisms` says that each `prop X` is closed under isomorphisms. An example is the property of being a sheaf in each fibre of a pseudofunctor of presheaf categories.

#### The Yoneda pseudofunctor

For an object $x$ of a bicategory $B$, the categories $a \to x$ form a pseudofunctor $\mathrm{yoneda}_0(x)$ from `Bᵒᵖ` to `Cat`. A 1-morphism $f : b \to a$ of $B$ acts by precomposition, $(a \to x) \to (b \to x)$, $h \mapsto f \gg h$. The comparison isomorphisms are the left unitor and the associator of $B$, in the form of natural isomorphisms in `Cat`: `Bicategory.leftUnitorNatIsoCat` and `Bicategory.associatorNatIsoRightCat`. This is `Bicategory.yoneda₀ x`, with the functor `Bicategory.precomposingCat` for the action on 1-morphisms.

A 1-morphism $f : a \to b$ acts on the other side, by postcomposition $(c \to a) \to (c \to b)$, $h \mapsto h \gg f$. The naturality isomorphism of this action is the associator, `Bicategory.associatorNatIsoMiddleCat`, and so postcomposition is a strong transformation `Bicategory.postcomp₂ f : yoneda₀ a ⟶ yoneda₀ b`.

**Theorem.** The construction $x \mapsto \mathrm{yoneda}_0(x)$ is a pseudofunctor from $B$ to the bicategory of pseudofunctors from `Bᵒᵖ` to `Cat`.

*Proof sketch.* The action on 1-morphisms is `postcomp₂`, and a 2-morphism $\eta : f \to f'$ gives the modification with components $h \triangleleft \eta$. The comparison isomorphisms are the invertible modifications with components the right unitor, `Bicategory.rightUnitorNatIsoCat`, and the associator, `Bicategory.associatorNatIsoLeftCat`, built with `Pseudofunctor.StrongTrans.isoMk` of Section 5. The axioms of a pseudofunctor are the pentagon and triangle axioms of $B$ in each component. $\square$

This is `Bicategory.yoneda : B ⥤ᵖ Bᵒᵖ ⥤ᵖ Cat`. It uses the bicategory structure `Pseudofunctor.StrongTrans.instBicategory` on pseudofunctors. The docstrings of `yoneda₀` and `postcomposing₂` say that `yoneda.obj` and `yoneda.map` are the preferred forms after the definition. The module defines the pseudofunctor and its simp lemmas, but it does not prove a bicategorical Yoneda lemma.

#### Common errors

1. A morphism of `∫ F` has its fibre part in the fibre of the target, from `(F.map base.toLoc).obj X.fiber` to `Y.fiber`. A morphism of `∫ᶜ F` has its fibre part in the fibre of the source. Do not mix the two conventions.
2. The 1-morphism of `LocallyDiscrete 𝒮` for $f$ is `f.toLoc`, not $f$. Write `F.map f.toLoc` for the functor of a morphism of $\mathcal{S}$.
3. The type `yoneda₀ a ⟶ yoneda₀ b` of strong transformations needs the scoped bicategory structure of Section 5. Open `Pseudofunctor.StrongTrans` to use it.

### Exercises

1. (A) Let $F$ be the pseudofunctor from `LocallyDiscrete 𝒮` to `Cat` that is constant at the category $C$, with identity functors and identity comparisons. Show that `∫ F` is the product category $\mathcal{S} \times C$.
2. (A) Show that the fibre of the projection `Pseudofunctor.Grothendieck.forget F` over an object $S$, with the morphisms whose base is the identity, is equivalent to $F(S)$.
3. (B) Write the composite of three morphisms of `∫ F` in the two ways, and show that the pseudofunctor axiom for `mapComp` makes the fibres equal.
4. (B) Show that the property "is a terminal object" of each fibre is closed under the functors $F(f)$ when each $F(f)$ is a right adjoint, and describe `Pseudofunctor.ObjectProperty.fullsubcategory` for it.
5. (B) For a monoidal category $C$ seen as a bicategory with one object, describe `Bicategory.yoneda₀` of the single object as a pseudofunctor with one object.
6. (C) Show that for $f : a \to b$ and $g : b \to c$ in $B$, the strong transformation `postcomp₂ (f ≫ g)` is isomorphic to the composite of `postcomp₂ f` and `postcomp₂ g`, and that the isomorphism is the comparison isomorphism of `Bicategory.yoneda`.

### Reference

<?reference?>
