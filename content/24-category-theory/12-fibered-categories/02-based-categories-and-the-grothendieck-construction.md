---
title: Based categories and the Grothendieck construction
kind: api
modules:
  - Mathlib.CategoryTheory.FiberedCategory.BasedCategory
  - Mathlib.CategoryTheory.FiberedCategory.Grothendieck
  - Mathlib.CategoryTheory.Grothendieck
explains:
  E2: [CategoryTheory.BasedCategory, CategoryTheory.BasedFunctor, CategoryTheory.BasedNatTrans, CategoryTheory.Grothendieck, CategoryTheory.Grothendieck.Hom, CategoryTheory.Grothendieck.forget, CategoryTheory.Grothendieck.map, CategoryTheory.Grothendieck.functorFrom, CategoryTheory.Grothendieck.grothendieckTypeToCat, CategoryTheory.Pseudofunctor.CoGrothendieck.isStronglyCartesian_homCartesianLift]
  E1: auto
families: []
requires: [V24.C01, V24.C02, V24.C03, V24.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Based categories and the Grothendieck construction

### Overview

A category over $\mathcal{S}$ is a category $\mathcal{X}$ with a functor $p : \mathcal{X} \to \mathcal{S}$. Categories over $\mathcal{S}$ form a category, and in fact a strict bicategory: the 1-morphisms are the functors that commute with the projections, and the 2-morphisms are the natural transformations whose components lie over identities. Stacks over a site are categories of this kind, and their morphisms are the based functors. This section describes this structure in the library, with the names `BasedCategory`, `BasedFunctor` and `BasedNatTrans`.

The second part of the section is the Grothendieck construction of a functor $F : C \to \mathbf{Cat}$. Its objects are the pairs $(c, x)$ of an object $c$ of $C$ and an object $x$ of the category $F(c)$. A morphism $(c, x) \to (c', x')$ is a morphism $f : c \to c'$ with a morphism $F(f)(x) \to x'$ in $F(c')$. The projection to $C$ makes the construction a category over $C$, whose fiber over $c$ is $F(c)$. The category of elements of Chapter 3 is the case of a functor to sets. The contravariant form, for a pseudofunctor $F$ from $\mathcal{S}^{op}$ to categories, gives a fibered category in the sense of the previous section. The module `Mathlib.CategoryTheory.FiberedCategory.Grothendieck` proves this.

### The library around it

#### Based categories

The structure `BasedCategory 𝒮` has a type of objects `obj`, a category structure on it, and a functor `p : obj ⥤ 𝒮`. The definition `BasedCategory.ofFunctor p` makes a based category from a functor. The structure `BasedFunctor 𝒳 𝒴`, with the scoped notation `𝒳 ⥤ᵇ 𝒴`, extends a functor between the underlying categories with the field `w : toFunctor ⋙ 𝒴.p = 𝒳.p`. The equation is an equality of functors and not an isomorphism, so a based functor sends the fiber over $S$ into the fiber over $S$. The definitions `BasedFunctor.id` and `BasedFunctor.comp` give identities and composition, with the notations `𝟭` and `⋙`, and the lemmas `BasedFunctor.comp_id` and `BasedFunctor.id_comp` hold as equalities.

A based functor preserves the predicate of lying over a morphism. The instance `BasedFunctor.preserves_isHomLift` says that if $\varphi$ lies over $f$, then $F(\varphi)$ lies over $f$, and `BasedFunctor.isHomLift_iff` gives the converse. The lemma `BasedFunctor.w_obj` says that $F(a)$ lies over the same object as $a$.

The structure `BasedNatTrans F G` for two based functors extends a natural transformation $\alpha$ with the field `isHomLift'`: each component $\alpha_a$ lies over the identity of $p(a)$. The instance `BasedNatTrans.homCategory` makes the based functors from $\mathcal{X}$ to $\mathcal{Y}$ into a category. The functor `BasedNatTrans.forgetful 𝒳 𝒴` to the category of functors reflects isomorphisms, and `BasedNatIso.mkNatIso` builds an isomorphism of based functors from a natural isomorphism whose components lie over identities. The whiskerings `BasedCategory.whiskerLeft` and `BasedCategory.whiskerRight` give the remaining structure, and the instances `BasedCategory.bicategory` and `BasedCategory.instStrict` make `BasedCategory 𝒮` a strict bicategory. Chapter 10 defines bicategories.

#### The Grothendieck construction of a functor

Let `F : C ⥤ Cat`. The structure `Grothendieck F` has the fields `base : C` and `fiber : F.obj base`. A morphism `Grothendieck.Hom X Y` has the fields `base : X.base ⟶ Y.base` and `fiber : (F.map base).toFunctor.obj X.fiber ⟶ Y.fiber`. The composite of $(f, \varphi)$ and $(g, \psi)$ is $(f \gg g, F(g)(\varphi) \gg \psi)$, up to the identification of $F(f \gg g)$ with $F(f) \gg F(g)$. This identification is an equality because $F$ is a functor, so the definitions use `eqToHom`. The lemma `Grothendieck.ext` says that two morphisms are equal when their bases are equal and their fibers agree after this `eqToHom`. The lemmas `Grothendieck.comp_base` and `Grothendieck.comp_fiber` compute composites, and `Grothendieck.isoMk` builds an isomorphism from an isomorphism of bases and one of fibers.

The functor `Grothendieck.forget F : Grothendieck F ⥤ C` is the projection to the base. The functor `Grothendieck.ι F c : F.obj c ⥤ Grothendieck F` includes the fiber over $c$, and it is faithful by `Grothendieck.faithful_ι`. The morphisms $(f, 1)$ from $(c, x)$ to $(c', F(f)(x))$ form a natural transformation `Grothendieck.ιNatTrans f`. The morphisms of this form are cocartesian for the projection, so the projection is an opfibration, but the library does not state this with the classes of the previous section.

#### Functoriality

A natural transformation $\alpha : F \to G$ gives `Grothendieck.map α : Grothendieck F ⥤ Grothendieck G`, which applies $\alpha_c$ in each fiber. The lemma `Grothendieck.functor_comp_forget` says that it commutes with the projections, and `Grothendieck.map_id_eq` and `Grothendieck.map_comp_eq` give the functoriality as equalities. The functor `Grothendieck.functor : (E ⥤ Cat) ⥤ Over E` puts the construction for all functors together. A functor $G : D \to C$ in the base gives `Grothendieck.pre F G : Grothendieck (G ⋙ F) ⥤ Grothendieck F`, and an equivalence $G$ gives an equivalence `Grothendieck.preEquivalence`.

A functor out of the Grothendieck construction is given by its restrictions to the fibers with compatible transformations. The functor `Grothendieck.functorFrom fib hom hom_id hom_comp` builds it from functors `fib c : F.obj c ⥤ E` and transformations `hom f : fib c ⟶ (F.map f).toFunctor ⋙ fib c'` that respect identities and composition. The isomorphism `Grothendieck.ιCompFunctorFrom` says that its restriction to the fiber over $c$ is `fib c`.

For a functor $G : C \to \mathrm{Type}$, compose with the functor `typeToCat` that sends a type to the discrete category on it. The equivalence `Grothendieck.grothendieckTypeToCat G : Grothendieck (G ⋙ typeToCat) ≌ G.Elements` identifies the Grothendieck construction with the category of elements of Chapter 3. The equivalence `Grothendieck.compAsSmallFunctorEquivalence` treats the change of universe by `AsSmall`.

#### Pseudofunctors give fibered categories

Chapter 10 defines the contravariant construction `∫ᶜ F` for a pseudofunctor $F$ from `LocallyDiscrete 𝒮ᵒᵖ` to `Cat`. Its projection `Pseudofunctor.CoGrothendieck.forget F` is fibered. For an object $a$ of $F(S)$ and $f : R \to S$, the morphism `Pseudofunctor.CoGrothendieck.cartesianLift a f` goes from $(R, F(f)(a))$ to $(S, a)$, with the base $f$ and the identity in the fiber. The lemma `Pseudofunctor.CoGrothendieck.isStronglyCartesian_homCartesianLift` says that it is strongly cartesian, and an instance deduces `IsFibered (forget F)` with `Functor.IsFibered.of_exists_isStronglyCartesian`.

The fibers are the categories $F(S)$ themselves. The functor `Pseudofunctor.CoGrothendieck.ι F S` includes $F(S)$ into `∫ᶜ F`, and `Pseudofunctor.CoGrothendieck.comp_const` says that its composite with the projection is constant. Instances prove that the induced functor to the intrinsic fiber is full, faithful and essentially surjective, and so an equivalence. The instance `HasFibers (forget F)` then takes $F(S)$ as the fiber over $S$.

| Lean name | Statement |
|---|---|
| `BasedFunctor.isHomLift_iff` | a based functor preserves and reflects the predicate of lying over a morphism |
| `Grothendieck.ext` | morphisms of the construction are equal when their bases and fibers agree |
| `Grothendieck.preEquivalence` | an equivalence of bases gives an equivalence of Grothendieck constructions |
| `Grothendieck.functor` | the construction as a functor into the category over $E$ |
| `Pseudofunctor.CoGrothendieck.cartesianLift` | the cartesian lift of a morphism of the base |

#### Common errors

1. `Grothendieck F` needs a functor `F : C ⥤ Cat`, and its projection is an opfibration. The fibered category of a pseudofunctor on $\mathcal{S}^{op}$ is `Pseudofunctor.CoGrothendieck`, with the notation `∫ᶜ`, and not `Grothendieck`.
2. The field `fiber` of a morphism of `Grothendieck F` starts at `(F.map base).toFunctor.obj X.fiber`, not at `X.fiber`. Equations between fibers of composites need `eqToHom` and the lemma `Grothendieck.comp_fiber`.
3. The field `w` of a based functor is an equality of functors. A functor that commutes with the projections only up to isomorphism is not a `BasedFunctor`.

### Exercises

1. (A) Let $F : C \to \mathbf{Cat}$ be constant at a category $D$. Show that `Grothendieck F` is isomorphic to $C \times D$.
2. (A) Show that the fiber of `Grothendieck.forget F` over $c$, with the morphisms whose base is the identity, is isomorphic to $F(c)$.
3. (B) Let $G : C \to \mathrm{Type}$. Describe the objects and morphisms of `Grothendieck (G ⋙ typeToCat)`, and prove that it is equivalent to the category of elements of $G$.
4. (B) Show that the morphism $(f, 1) : (c, x) \to (c', F(f)(x))$ of the Grothendieck construction is cocartesian for the projection.
5. (B) Prove that a based natural transformation whose components are isomorphisms is an isomorphism of based functors.
6. (C) Let $F$ be a pseudofunctor from `LocallyDiscrete 𝒮ᵒᵖ` to `Cat`. Prove that the lift $(R, F(f)(a)) \to (S, a)$ of $f$ is strongly cartesian.

### Reference

<?reference?>
