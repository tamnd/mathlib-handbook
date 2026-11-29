---
title: Universes, small categories and the Yoneda embedding
kind: api
modules:
  - Mathlib.CategoryTheory.ShrinkYoneda
  - Mathlib.CategoryTheory.RestrictedYoneda
  - Mathlib.CategoryTheory.RepresentedBy
  - Mathlib.CategoryTheory.SmallRepresentatives
  - Mathlib.CategoryTheory.UnivLE
  - Mathlib.CategoryTheory.Types.Basic
explains:
  E2: [CategoryTheory.shrinkYoneda, CategoryTheory.shrinkYonedaEquiv, CategoryTheory.fullyFaithfulShrinkYoneda, CategoryTheory.FunctorToTypes.shrink, CategoryTheory.Presheaf.restrictedYoneda, CategoryTheory.Functor.IsRepresentedBy, CategoryTheory.Functor.IsRepresentedBy.iff_exists_representableBy, CategoryTheory.SmallCategoryOfSet.exists_equivalence, CategoryTheory.SmallCategoryCardinalLT.exists_equivalence, UnivLE_iff_essSurj, CategoryTheory.uliftFunctor]
  E1: auto
lower:
  CategoryTheory.uliftFunctor: "a tool for universe levels that moves a type to a larger universe; its content is that it is fully faithful, the instances uliftFunctor_full and uliftFunctor_faithful"
families: []
requires: [V24.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Universes, small categories and the Yoneda embedding

### Overview

Section 1 defines the Yoneda embedding of a category $C$ with objects in `Type u` and morphisms in `Type v` as a functor to $\mathrm{Fun}(C^{\mathrm{op}}, \mathbf{Type}_v)$. The universe of the presheaves is the universe of the morphisms. This is often the wrong universe. A category can have morphisms in a large universe and still be *locally small*: each hom set is in bijection with a type in a smaller universe. A category of sheaves on a site, or a localization, is of this kind.

This section gives the tools of the library for such questions of size. It gives the Yoneda embedding into presheaves of a chosen universe for a locally small category, the restricted Yoneda functor along a functor, a predicate form of representability, a small family of small categories that contains each small category up to equivalence, and the link between universe inequalities and the functor `CategoryTheory.uliftFunctor`.

### The library around it

#### Small functors to types and shrinking

A type $\alpha$ is $w$-small if it is in bijection with a type of the universe `Type w`. The class is `Small.{w} α`, and `Shrink α` is the chosen small model, with the bijection `equivShrink α`. A functor $F : C \to \mathbf{Type}_{w'}$ is $w$-small if each $F(X)$ is $w$-small. The class is `CategoryTheory.FunctorToTypes.Small`.

The functor `CategoryTheory.FunctorToTypes.shrink F` replaces each $F(X)$ with `Shrink (F.obj X)` and gives a functor $C \to \mathbf{Type}_w$. The map on morphisms is the transport of $F(f)$ along the bijections. A natural transformation $\tau : F \to G$ of small functors gives `CategoryTheory.FunctorToTypes.shrinkMap τ`, and `CategoryTheory.FunctorToTypes.shrinkCompUliftFunctorIso` says that shrinking and then lifting to a larger universe gives a functor isomorphic to the lift of $F$.

#### The Yoneda embedding of a locally small category

Let $C$ be locally $w$-small, in the sense of the class `CategoryTheory.LocallySmall`. Then each functor $\mathrm{Hom}(-, X)$ is $w$-small, and shrinking it gives a presheaf with values in `Type w`. The result is the functor
$$\mathrm{shrinkYoneda} : C \to \mathrm{Fun}(C^{\mathrm{op}}, \mathbf{Type}_w),$$
`CategoryTheory.shrinkYoneda`. The bijection `CategoryTheory.shrinkYonedaObjObjEquiv` identifies its value at $(X, Y)$ with $\mathrm{Hom}(Y, X)$.

**Theorem.** Let $C$ be locally $w$-small. For $X \in C$ and a presheaf $P : C^{\mathrm{op}} \to \mathbf{Type}_w$, the natural transformations $\mathrm{shrinkYoneda}(X) \to P$ are in bijection with $P(X)$. The functor $\mathrm{shrinkYoneda}$ is fully faithful.

*Proof.* The presheaf $\mathrm{shrinkYoneda}(X)$ is isomorphic to $\mathrm{Hom}(-, X)$ through the bijections of each hom set with its small model, and these bijections are natural. The proof of the Yoneda lemma of Section 1 goes through: a transformation $\tau$ is sent to the image of the element that matches $\mathrm{id}_X$, and an element $x \in P(X)$ is sent to the transformation $f \mapsto P(f)(x)$. The two maps are inverse by naturality. The full faithfulness follows from the bijection with $P = \mathrm{shrinkYoneda}(X')$, because $P(X)$ is then a small model of $\mathrm{Hom}(X, X')$. $\square$

The bijection is `CategoryTheory.shrinkYonedaEquiv`, and `CategoryTheory.shrinkYonedaEquiv_apply` gives its value. The full faithfulness is `CategoryTheory.fullyFaithfulShrinkYoneda`, with the instances `CategoryTheory.instFullFunctorOppositeTypeShrinkYoneda` and `CategoryTheory.instFaithfulFunctorOppositeTypeShrinkYoneda`. Each value $\mathrm{shrinkYoneda}(X)$ is representable, by `CategoryTheory.shrinkYonedaRepresentableBy`. When $w$ is the universe of the morphisms, `CategoryTheory.shrinkYonedaIsoYoneda` identifies the functor with `CategoryTheory.yoneda`, and `CategoryTheory.uliftYonedaIsoShrinkYoneda` relates it to the lifted Yoneda embedding. The dual functor is `CategoryTheory.shrinkCoyoneda`, with the bijection `CategoryTheory.shrinkCoyonedaEquiv` and the full faithfulness `CategoryTheory.fullyFaithfulShrinkCoyoneda`.

For a functor $F : C \to D$ with $D$ locally $w$-small, the functor `CategoryTheory.Presheaf.restrictedShrinkYoneda F` sends $Y \in D$ to the presheaf $X \mapsto \mathrm{Hom}(F(X), Y)$ on $C$, with values in `Type w`. The variants `CategoryTheory.Presheaf.restrictedYoneda` and `CategoryTheory.Presheaf.restrictedULiftYoneda` use the universe of the morphisms of $D$ and a lift of it. For the inclusion $F$ of a dense subcategory, this is often called the *nerve* functor. The isomorphism `CategoryTheory.Presheaf.restrictedYonedaIso` says that the restricted Yoneda functor along the identity is the Yoneda embedding.

#### Representability as a predicate

Section 2 gives two forms of representability: the data `CategoryTheory.Functor.RepresentableBy F X`, an explicit natural isomorphism, and the proposition `CategoryTheory.Functor.IsRepresentable F`, that such data exists. The module `Mathlib.CategoryTheory.RepresentedBy` adds a third form, which fixes the representing object $X$ and the universal element $x \in F(X)$.

A presheaf $F$ is *represented by* $x \in F(X)$ if the map $\mathrm{Hom}(Y, X) \to F(Y)$, $f \mapsto F(f)(x)$, is a bijection for each $Y$. The structure is `CategoryTheory.Functor.IsRepresentedBy F x`, with the one field `CategoryTheory.Functor.IsRepresentedBy.map_bijective`. It is a proposition, so a proof by a computation of maps is easy to give.

**Proposition.** The presheaf $F$ is represented by $x \in F(X)$ if and only if there is a representation of $F$ by $X$ that sends $\mathrm{id}_X$ to $x$. The presheaf $F$ is representable if and only if it is represented by some element.

*Proof.* A representation is a natural bijection $\mathrm{Hom}(-, X) \cong F$. By the Yoneda lemma it is determined by the image $x$ of $\mathrm{id}_X$, and its value at $f$ is $F(f)(x)$, by naturality. So the bijection exists if and only if the maps $f \mapsto F(f)(x)$ are bijections. The second claim follows by taking $x$ to be the image of $\mathrm{id}_X$. $\square$

The two statements are `CategoryTheory.Functor.IsRepresentedBy.iff_exists_representableBy` and `CategoryTheory.Functor.IsRepresentable.iff_exists_isRepresentedBy`. The function `CategoryTheory.Functor.IsRepresentedBy.representableBy` gives the data from the proposition, and `CategoryTheory.Functor.RepresentableBy.isRepresentedBy` goes back. The lemma `CategoryTheory.Functor.IsRepresentedBy.iff_isIso_uliftYonedaEquiv` states the condition as the invertibility of the natural transformation that $x$ induces. The lemmas `CategoryTheory.Functor.IsRepresentedBy.of_natIso` and `CategoryTheory.Functor.IsRepresentedBy.of_isoObj` transport the property along an isomorphism of presheaves and an isomorphism of objects.

#### A small family of small categories

The collection of all small categories is not a type of the same universe. For some arguments about size, a small family of small categories that contains each one of a bounded size, up to equivalence, is enough.

The structure `CategoryTheory.SmallCategoryOfSet Ω` holds a category whose objects form a subset `CategoryTheory.SmallCategoryOfSet.obj` of a fixed type $\Omega$, and whose hom sets `CategoryTheory.SmallCategoryOfSet.hom` are subsets of $\Omega$, with an identity, a composition and the axioms. The structure is in the universe of $\Omega$, so its terms form a small family `CategoryTheory.SmallCategoryOfSet.categoryFamily Ω`.

**Theorem.** Let $C$ be a category such that the set of objects and each hom set have cardinality at most $|\Omega|$. Then $C$ is equivalent to a category of the family `SmallCategoryOfSet.categoryFamily Ω`.

*Proof.* Choose injections of the objects and of each hom set into $\Omega$. Their images are the data of a term $h$ of `SmallCategoryOfSet Ω`, with the composition transported from $C$. The functor from this category to $C$ that inverts the injections is fully faithful and bijective on objects, so it is an equivalence. $\square$

The statement is `CategoryTheory.SmallCategoryOfSet.exists_equivalence`. The structure `CategoryTheory.CoreSmallCategoryOfSet Ω C` holds the injections, and `CategoryTheory.CoreSmallCategoryOfSet.equivalence` is the equivalence. The cardinal form `CategoryTheory.SmallCategoryCardinalLT κ` is the family of categories whose set of arrows has cardinality less than $\kappa$, and `CategoryTheory.SmallCategoryCardinalLT.exists_equivalence` says that each category $C$ with `HasCardinalLT (Arrow C) κ` is equivalent to one of them.

#### Universe inequalities

The class `UnivLE.{u, v}` says that each type in `Type u` is $v$-small. The functor `CategoryTheory.uliftFunctor.{u, v}` from `Type v` to `Type (max u v)` lifts a type to a larger universe, and it is fully faithful.

**Definition (The lifting functor).** The functor $\mathrm{ULift} : \mathbf{Type}_u \to \mathbf{Type}_{\max(u, v)}$ sends a type $X$ to the type `ULift X`, a copy of $X$ in the larger universe, and a function $f : X \to Y$ to the function $\mathrm{up}(x) \mapsto \mathrm{up}(f(x))$. It lets a statement about types of two universes be read in one universe, for example a presheaf with values in `Type v` as a presheaf with values in `Type (max u v)`.

::: mathlib
`CategoryTheory.uliftFunctor` · `Mathlib.CategoryTheory.Types.Basic`

The universe arguments come in the order `uliftFunctor.{v, u} : Type u ⥤ Type (max u v)`, so the first one is the level that is added. The instances `CategoryTheory.uliftFunctor_full` and `CategoryTheory.uliftFunctor_faithful` say that it is fully faithful, and `CategoryTheory.uliftFunctorTrivial` identifies it with the identity functor when the two levels are equal.

<?decl CategoryTheory.uliftFunctor?>
:::

**Proposition.** The inequality `UnivLE.{max u v, v}` holds if and only if the lifting functor from `Type v` to `Type (max u v)` is essentially surjective. It is then an equivalence.

*Proof.* Each type $\alpha$ of the larger universe is isomorphic to the lift of a type in `Type v` if and only if it is $v$-small. The functor is fully faithful, so if it is essentially surjective it is an equivalence by Chapter 2. $\square$

The statement is `UnivLE_iff_essSurj`, with the two directions `EssSurj.ofUnivLE` and `UnivLE.ofEssSurj`, and `instIsEquivalenceUliftFunctorOfUnivLE` gives the equivalence. The functor `UnivLE.witness` goes the other way, from `Type u` to `Type v`, by shrinking.

#### Common errors

1. `CategoryTheory.yoneda` takes its values in the universe of the morphisms of $C$. For a locally small category whose morphisms are in a larger universe, use `CategoryTheory.shrinkYoneda`, not a lift of `CategoryTheory.yoneda`.
2. The value of `CategoryTheory.shrinkYoneda` at $(X, Y)$ is a small model of $\mathrm{Hom}(Y, X)$, not the hom set itself. Move between them with `CategoryTheory.shrinkYonedaObjObjEquiv`.
3. `CategoryTheory.Functor.IsRepresentedBy` is stated for presheaves, that is, functors on $C^{\mathrm{op}}$. The dual form for functors on $C$ is not in the module.

### Exercises

1. (A) Show that a category whose morphisms are in `Type v` is locally $v$-small.
2. (A) Prove that if $F$ is represented by $x \in F(X)$ and $e : X' \cong X$, then $F$ is represented by $F(e)(x)$, and compare with `CategoryTheory.Functor.IsRepresentedBy.of_isoObj`.
3. (B) Show that the presheaf $\mathrm{Hom}(-, X)$ is represented by $\mathrm{id}_X$.
4. (B) Prove that the restricted Yoneda functor along a fully faithful functor $F$ sends $F(X)$ to a presheaf isomorphic to $\mathrm{Hom}(-, X)$.
5. (B) Explain why the collection of all small categories with objects in `Type u` is not a type in `Type u`.
6. (C) Prove that the functor `CategoryTheory.uliftFunctor` is fully faithful.

### Reference

<?reference?>
