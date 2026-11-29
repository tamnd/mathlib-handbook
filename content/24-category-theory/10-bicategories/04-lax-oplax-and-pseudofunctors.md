---
title: Lax functors, oplax functors and pseudofunctors
kind: api
modules:
  - Mathlib.CategoryTheory.Bicategory.Functor.Prelax
  - Mathlib.CategoryTheory.Bicategory.Functor.Lax
  - Mathlib.CategoryTheory.Bicategory.Functor.Oplax
  - Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
  - Mathlib.CategoryTheory.Bicategory.Functor.StrictlyUnitary
  - Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
  - Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
  - Mathlib.CategoryTheory.Bicategory.Strict.Pseudofunctor
explains:
  E2: [CategoryTheory.PrelaxFunctor, CategoryTheory.LaxFunctor, CategoryTheory.LaxFunctor.map₂_associator, CategoryTheory.OplaxFunctor, CategoryTheory.Pseudofunctor, CategoryTheory.Pseudofunctor.mkOfOplax, CategoryTheory.StrictlyUnitaryPseudofunctor, CategoryTheory.StrictPseudofunctor, CategoryTheory.Functor.toPseudofunctor, CategoryTheory.Pseudofunctor.isoMapOfCommSq, CategoryTheory.PrelaxFunctorStruct, CategoryTheory.LaxFunctor.PseudoCore]
  E1: auto
lower:
  CategoryTheory.PrelaxFunctor: "the common base of LaxFunctor, OplaxFunctor and Pseudofunctor, a map of bicategories with no comparison 2-morphisms"
  CategoryTheory.PrelaxFunctorStruct: "the data of a PrelaxFunctor without the two functor laws on 2-morphisms"
  CategoryTheory.LaxFunctor.PseudoCore: "the inverse comparisons that Pseudofunctor.mkOfLax needs, the lax form of OplaxFunctor.PseudoCore"
families: []
requires: [V24.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Lax functors, oplax functors and pseudofunctors

### Overview

A map between bicategories sends objects to objects, 1-morphisms to 1-morphisms and 2-morphisms to 2-morphisms. Since composition of 1-morphisms in a bicategory holds only up to isomorphism, the map need not keep composites and identities up to equality. It comes with comparison 2-morphisms between $F(f) \gg F(g)$ and $F(f \gg g)$, and between $\mathbb{1}_{F(a)}$ and $F(\mathbb{1}_a)$.

The direction and the invertibility of these comparisons give four notions. A *lax functor* has comparisons $F(f) \gg F(g) \to F(f \gg g)$ and $\mathbb{1} \to F(\mathbb{1})$. An *oplax functor* has them in the other direction. A *pseudofunctor* has invertible comparisons. A *strict pseudofunctor* keeps composites and identities up to equality. All four are built on a common base, the *prelax functor*, which has the three maps and no comparisons. This section is the API of these structures and of the ways to build them.

### The library around it

#### Prelax functors

**Definition (Prelax functor).** A prelax functor $F : B \to C$ between bicategories is a map $F$ on objects, a map on 1-morphisms that sends $f : a \to b$ to $F(f) : F(a) \to F(b)$, and a map on 2-morphisms that sends $\theta : f \to g$ to $F(\theta) : F(f) \to F(g)$, such that $F(\mathrm{id}_f) = \mathrm{id}_{F(f)}$ and $F(\theta \cdot \theta') = F(\theta) \cdot F(\theta')$ for vertical composites. It is the common base of lax functors, oplax functors and pseudofunctors: it asks for no comparison between $F(f \gg g)$ and $F(f) \gg F(g)$.

A `PrelaxFunctor B C` has a function `obj` on objects, a function `map` on 1-morphisms and a function `map₂` on 2-morphisms, and `map₂` keeps identities and vertical composites, `PrelaxFunctor.map₂_id` and `PrelaxFunctor.map₂_comp`. So for each $a$ and $b$ it gives a functor between the categories of 1-morphisms, `PrelaxFunctor.mapFunctor F a b`. Conversely, `PrelaxFunctor.mkOfHomFunctors` builds a prelax functor from a function on objects and a functor for each pair of objects. A prelax functor sends invertible 2-morphisms to invertible 2-morphisms, `PrelaxFunctor.map₂Iso`, since `map₂` is a functor. The structure without the two laws on 2-morphisms is `PrelaxFunctorStruct`. It is defined between quivers whose hom types are quivers, and `PrelaxFunctor` extends it with `map₂_id` and `map₂_comp`.

#### Lax and oplax functors

A lax functor `F : B ⥤ᴸ C` is a prelax functor with 2-morphisms
$$F.\mathrm{mapId}\ a : \mathbb{1}_{F(a)} \to F(\mathbb{1}_a), \qquad F.\mathrm{mapComp}\ f\ g : F(f) \gg F(g) \to F(f \gg g).$$
The axioms are the naturality of `mapComp` in each variable, `LaxFunctor.mapComp_naturality_left` and `LaxFunctor.mapComp_naturality_right`, the compatibility with the associator, `LaxFunctor.map₂_associator`, and the compatibility with the unitors, `LaxFunctor.map₂_leftUnitor` and `LaxFunctor.map₂_rightUnitor`. The axiom for the associator says that the two ways to go from $(F f \gg F g) \gg F h$ to $F(f \gg (g \gg h))$ agree:
$$(\mathrm{mapComp}\ f\ g \triangleright F h) \gg \mathrm{mapComp}\ (f \gg g)\ h \gg F(\alpha) = \alpha \gg (F f \triangleleft \mathrm{mapComp}\ g\ h) \gg \mathrm{mapComp}\ f\ (g \gg h).$$

An oplax functor `F : B ⥤ᵒᵖᴸ C`, the structure `OplaxFunctor B C`, has the comparisons `F.mapId a : F(𝟙 a) ⟶ 𝟙 (F a)` and `F.mapComp f g : F(f ≫ g) ⟶ F f ≫ F g` and the dual axioms. Both have an identity `LaxFunctor.id` or `OplaxFunctor.id` and a composite `LaxFunctor.comp` or `OplaxFunctor.comp`. The composite comparison is the comparison of $G$ applied to $F(f)$ and $F(g)$, followed by $G$ applied to the comparison of $F$.

The variants `LaxFunctor.mapComp'` and `LaxFunctor.mapId'` take a 1-morphism `fg` with a proof of `f ≫ g = fg`, and the lemma `LaxFunctor.mapComp'_eq_mapComp` compares them with `mapComp`. They avoid `eqToHom` when a composite is equal to a given 1-morphism only by a proof.

#### Pseudofunctors

A pseudofunctor `F : B ⥤ᵖ C` has invertible comparisons, `F.mapId a : F.map (𝟙 a) ≅ 𝟙 (F.obj a)` and `F.mapComp f g : F.map (f ≫ g) ≅ F.map f ≫ F.map g`. Mathlib orients them in the oplax direction. The default constructor asks for the compatibility of `map₂` with whiskering, `Pseudofunctor.map₂_whisker_left` and `Pseudofunctor.map₂_whisker_right`, instead of the naturality of `mapComp`. A pseudofunctor gives a lax functor `Pseudofunctor.toLax` and an oplax functor `Pseudofunctor.toOplax`, with coercions.

**Proposition.** An oplax functor whose comparisons `mapId` and `mapComp` are invertible is a pseudofunctor.

*Proof.* The data of a pseudofunctor are the data of the oplax functor with the inverses of the comparisons. The axioms of a pseudofunctor about the forward comparisons are the axioms of the oplax functor. The axioms about the inverses follow from them, since an equality $u \gg x = y \gg v$ with $u$ and $v$ invertible gives $x \gg v^{-1} = u^{-1} \gg y$. $\square$

This is `Pseudofunctor.mkOfOplax'`, with `IsIso` instances as hypotheses. The variant `Pseudofunctor.mkOfOplax` takes the inverses as data, in the structure `OplaxFunctor.PseudoCore`, and `Pseudofunctor.mkOfLax` and `Pseudofunctor.mkOfLax'` do the same for lax functors.

**Definition (Pseudo core of a lax functor).** For a lax functor $F$, a pseudo core is a choice of isomorphisms $F(\mathbb{1}_a) \cong \mathbb{1}_{F(a)}$ and $F(f \gg g) \cong F(f) \gg F(g)$ whose inverses are the comparisons `mapId` and `mapComp` of $F$. It is the data that makes the lax functor a pseudofunctor.

This is `LaxFunctor.PseudoCore`, with the fields `mapIdIso` and `mapCompIso` and the conditions `mapIdIso_inv` and `mapCompIso_inv`. The constructor `Pseudofunctor.mkOfLax F h` takes a lax functor and a pseudo core. The composite of pseudofunctors is `Pseudofunctor.comp`. The lemmas `Pseudofunctor.mapComp_id_left` and `Pseudofunctor.mapComp_id_right` express `F.mapComp (𝟙 a) f` with the unitors and `F.mapId`, and `Pseudofunctor.whiskerLeftIso_mapId` is a variant.

#### Strictly unitary and strict pseudofunctors

A lax functor is *strictly unitary*, or *normal*, when `F.map (𝟙 X) = 𝟙 (F.obj X)` and `F.mapId X` is the identity 2-morphism given by this equality. The structures are `StrictlyUnitaryLaxFunctor B C` and `StrictlyUnitaryPseudofunctor B C`. The constructors `StrictlyUnitaryLaxFunctor.mk'` and `StrictlyUnitaryPseudofunctor.mk'` take a core structure without the field `mapId`, since this field is fixed by the equality. A strictly unitary lax functor has an invertible `mapId`, `StrictlyUnitaryLaxFunctor.mapIdIso`.

A *strict pseudofunctor* also keeps composites up to equality, and its `mapComp` is `eqToIso` of this equality, `StrictPseudofunctor.mapComp_eq_eqToIso`. The structure is `StrictPseudofunctor B C`. The constructors `StrictPseudofunctor.mk'` and `StrictPseudofunctor.mk''` start from cores where only the equalities of composites and identities and the compatibility of `map₂` with the structure isomorphisms are asked. Between strict bicategories, a strict pseudofunctor gives a functor of the underlying categories, `StrictPseudofunctor.toFunctor`. The projections of a product of bicategories and the forgetful map from an induced bicategory are strict pseudofunctors.

#### Pseudofunctors on locally discrete bicategories

A functor of categories $F : C \to D$ gives a pseudofunctor `Functor.toPseudofunctor F` from `LocallyDiscrete C` to `LocallyDiscrete D`, and an oplax functor `Functor.toOplaxFunctor F`. A functor $F : I \to B$ to a strict bicategory $B$ gives a pseudofunctor `Functor.toPseudofunctor' F` from `LocallyDiscrete I` to $B$. For example, a functor from a category to `Cat` gives a pseudofunctor to the bicategory `Cat`.

In the other direction, a pseudofunctor from `LocallyDiscrete C` is a function on objects and morphisms with invertible comparisons, and no condition on 2-morphisms is needed, because the only 2-morphisms are identities. The constructors `LocallyDiscrete.mkPseudofunctor` and `pseudofunctorOfIsLocallyDiscrete` build it from this data and the associativity and unit conditions. The oplax variant is `oplaxFunctorOfIsLocallyDiscrete`.

**Proposition.** Let $F$ be a pseudofunctor from a strict bicategory $B$, and let $t \gg r = l \gg b$ be a commutative square of 1-morphisms of $B$. Then there is an invertible 2-morphism $F(t) \gg F(r) \cong F(l) \gg F(b)$.

*Proof.* Compose the inverse of $F.\mathrm{mapComp}\ t\ r$, the isomorphism $F(t \gg r) \cong F(l \gg b)$ given by the equality, and $F.\mathrm{mapComp}\ l\ b$. $\square$

This is `Pseudofunctor.isoMapOfCommSq`, with `CommSq` from Chapter 5. When one side of the square is an identity, the lemmas `Pseudofunctor.isoMapOfCommSq_horiz_id` and `Pseudofunctor.isoMapOfCommSq_vert_id` compute it. The module `Mathlib.CategoryTheory.Bicategory.Strict.Pseudofunctor` also gives the compatibilities of `mapComp'` with identities and associativity, such as `Pseudofunctor.mapComp'_comp_id` and `Pseudofunctor.mapComp'₀₁₃_hom_comp_whiskerLeft_mapComp'_hom`. These lemmas are the tools for pseudofunctors from `LocallyDiscrete C` to `Cat`, which describe categories indexed by a category $C$, such as the fibres of a fibration or the categories of descent data.

#### Common errors

1. In Mathlib, `Pseudofunctor.mapComp f g` goes from `F.map (f ≫ g)` to `F.map f ≫ F.map g`, the oplax direction. The comparison of a lax functor goes the other way. Check the direction before a `rw` with `Iso.hom` or `Iso.inv`.
2. A functor $C \to D$ is not a pseudofunctor from $C$. It is a pseudofunctor from `LocallyDiscrete C`, through `Functor.toPseudofunctor`, and its 1-morphisms are written `f.toLoc`.
3. A pseudofunctor whose comparisons are identities only up to `eqToHom` is not automatically a `StrictPseudofunctor`. Use `StrictPseudofunctor.mk'` and prove the equalities of composites.

### Exercises

1. (A) Show that a lax functor from the one-object bicategory of a monoidal category $C$ to that of a monoidal category $D$ is a lax monoidal functor from $C$ to $D$.
2. (A) Write the comparison 2-morphisms of `LaxFunctor.comp F G` and check the unit axiom for them.
3. (B) Prove the proposition about invertible comparisons for lax functors, and compare with `Pseudofunctor.mkOfLax'`.
4. (B) Let $M$ be a monoid. Show that a pseudofunctor from `LocallyDiscrete (SingleObj M)` to `Cat` is a category $X$ with a functor $\rho_m : X \to X$ for each $m$ and natural isomorphisms $\rho_m \circ \rho_n \cong \rho_{mn}$ and $\rho_1 \cong 1$, with a coherence condition.
5. (B) Show that `Functor.toPseudofunctor` keeps composites: the pseudofunctor of $G \circ F$ is isomorphic to the composite of the pseudofunctors of $F$ and $G$.
6. (C) Let $F$ be a pseudofunctor from `LocallyDiscrete C` to `Cat`. For a commutative square $t \gg r = l \gg b$ in $C$ with $t$ and $l$ identities, show that `Pseudofunctor.isoMapOfCommSq` is given by the unitors and `F.mapId`.

### Reference

<?reference?>
