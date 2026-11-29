---
title: Equality of objects, endomorphisms and induced categories
kind: api
modules:
  - Mathlib.CategoryTheory.EqToHom
  - Mathlib.CategoryTheory.HomCongr
  - Mathlib.CategoryTheory.Elementwise
  - Mathlib.CategoryTheory.IsomorphismClasses
  - Mathlib.CategoryTheory.Endomorphism
  - Mathlib.CategoryTheory.InducedCategory
  - Mathlib.CategoryTheory.IsoCat
explains:
  E2: [CategoryTheory.eqToHom, CategoryTheory.eqToHom_trans, CategoryTheory.Functor.ext, CategoryTheory.Iso.homCongr, CategoryTheory.End, CategoryTheory.Aut.unitsEndEquivAut, CategoryTheory.InducedCategory, CategoryTheory.fullyFaithfulInducedFunctor, CategoryTheory.IsoCat, CategoryTheory.IsoCat.toEquivalence, CategoryTheory.Functor.IsIso]
  E1: auto
lower:
  CategoryTheory.IsoCat: "the strict form of CategoryTheory.Equivalence, with equalities of functors in place of natural isomorphisms; the theory of the volume uses equivalences"
  CategoryTheory.Functor.IsIso: "the property form of CategoryTheory.IsoCat for one functor; Functor.asIsomorphism turns it into an IsoCat with the strict inverse Functor.strictInv"
families: []
requires: [V24.C01, V05.C01, V05.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Equality of objects, endomorphisms and induced categories

### Overview

The theory of categories rarely asks whether two objects are equal. A proof in Lean must often handle such an equality all the same. If $X = Y$, the types `X ⟶ Z` and `Y ⟶ Z` are equal only up to the equality, and a morphism of one type is not literally a morphism of the other. The library turns an equality of objects into a morphism, `eqToHom`, and gives the rules to compute with it. The same tool proves that two functors are equal, which is a strict and rarely useful notion, but which some constructions need.

This section also describes three small constructions that the rest of the volume uses. The endomorphisms of an object form a monoid `End X` and its automorphisms a group `Aut X`. A map $F : C \to D$ from a type to the objects of a category gives an induced category on $C$. And an isomorphism of categories, `IsoCat`, is the strict form of an equivalence. The section needs the functors and equivalences of Sections 1 and 3.

### The library around it

#### Morphisms from equalities

For an equality `p : X = Y` of objects, `eqToHom p : X ⟶ Y` is the morphism that the equality gives. It is the identity when $p$ is reflexivity, by `eqToHom_refl`. It is an isomorphism, by the instance `instIsIsoEqToHom`, and `eqToIso p` is the bundled isomorphism. The main computation rules are these:

| Lean name | Statement |
|---|---|
| `eqToHom_refl` | `eqToHom rfl` is the identity |
| `eqToHom_trans` | `eqToHom p ≫ eqToHom q = eqToHom (p.trans q)` |
| `inv_eqToHom` | the inverse of `eqToHom p` is `eqToHom p.symm` |
| `eqToHom_map` | a functor sends `eqToHom p` to `eqToHom` of the equality of the images |
| `eqToHom_app` | for an equality of functors $F = G$, the component at $X$ is `eqToHom` |
| `eqToHom_op` | `eqToHom` commutes with the opposite |
| `eqToHom_naturality` | a family of morphisms indexed by $b$ commutes with `eqToHom` of an equality $j = j'$ |
| `comp_eqToHom_iff` | move `eqToHom` from one side of an equation to the other |

The proof of `eqToHom_trans` is one line: substitute the two equalities, and both sides become identities. Most of the lemmas are `simp` lemmas, and `simp` moves each `eqToHom` to a normal form where adjacent ones merge by `eqToHom_trans`. The library prefers a statement with `eqToHom` to a statement with a heterogeneous equality, and lemmas such as `conj_eqToHom_iff_heq` and `comp_eqToHom_heq_iff` translate between the two.

#### Equality of functors

Two functors $F, G : C \to D$ are equal when they agree on objects and, after a correction by `eqToHom`, on morphisms. This is `Functor.ext`: from `h_obj : ∀ X, F.obj X = G.obj X` and the condition `F.map f = eqToHom (h_obj X) ≫ G.map f ≫ eqToHom (h_obj Y).symm` for each $f$, it proves $F = G$. The form `Functor.hext` takes the condition on morphisms as a heterogeneous equality. In the other direction, `Functor.congr_obj` and `Functor.congr_hom` read the equality on objects and on morphisms from $F = G$. The lemma `Functor.ext_of_iso` proves equality from a natural isomorphism whose components are `eqToHom`.

The equality of functors is not invariant under equivalence of categories, and the volume avoids it. It appears in the theory of `Cat` of Chapter 1, where the morphisms are functors and the composition is strictly associative, and in the isomorphisms of categories below.

#### Conjugation by isomorphisms

An isomorphism $\alpha : X \cong X_1$ and an isomorphism $\beta : Y \cong Y_1$ give a bijection `Iso.homCongr α β : (X ⟶ Y) ≃ (X₁ ⟶ Y₁)`. By `Iso.homCongr_apply`, it sends $f$ to $\alpha^{-1} \gg f \gg \beta$, in diagram order. Its inverse is `homCongr` of the inverses, by `Iso.homCongr_symm`, and it respects composition, by `Iso.homCongr_comp`. The proof of both facts is the cancellation of $\beta \gg \beta^{-1}$ in the middle of a composite. The bijection `Iso.isoCongr` is the same construction for isomorphisms, and `Iso.isoCongrLeft` and `Iso.isoCongrRight` change only one end. This is the categorical form of `Equiv.arrowCongr` for types.

The module `Mathlib.CategoryTheory.Elementwise` gives the elementwise forms of the axioms of an isomorphism in a concrete category. `Iso.hom_inv_id_apply` says that $\alpha^{-1}(\alpha(x)) = x$ for an element $x$, and `Iso.inv_hom_id_apply` gives the other order. `IsIso.hom_inv_id_apply` and `IsIso.inv_hom_id_apply` are the same facts for a morphism with `IsIso`. These are `simp` lemmas, and they let `simp` work with elements in categories such as groups or rings.

The module `Mathlib.CategoryTheory.IsomorphismClasses` defines the relation `IsIsomorphic X Y`, which says that $X \cong Y$ is not empty. It is an equivalence relation, and `isIsomorphicSetoid C` is the setoid. The functor `isomorphismClasses : Cat ⥤ Type u` sends a category to its set of isomorphism classes.

#### Endomorphisms and automorphisms

For an object $X$, the type `End X` is a copy of `X ⟶ X` with the structure of a monoid. The maps `End.of` and `End.asHom` move between the two types. The product is composition in the order of functions: by `End.mul_asHom`, $f \cdot g$ is `g ≫ f`, so it is $f \circ g$. This choice makes `End X` act on the left on the morphisms into $X$: the instance `End.mulActionRight` gives the action of `End Y` on `X ⟶ Y` by composition, and `End.mulActionLeft` gives the action of the opposite monoid of `End X`.

The type `Aut X` is a copy of `X ≅ X`, a group under the same order of product: `Aut.mul_asIso` says that $(x \cdot y)$ is `y.asIso ≪≫ x.asIso`. The two structures are related as in each monoid:

| Lean name | Statement |
|---|---|
| `Aut.toEnd` | the monoid map from automorphisms to endomorphisms |
| `Aut.unitsEndEquivAut` | the units of `End X` form the group `Aut X` |
| `isUnit_iff_isIso` | an endomorphism is a unit if and only if it is an isomorphism |
| `Aut.autMulEquivOfIso` | an isomorphism $X \cong Y$ gives $\mathrm{Aut}(X) \cong \mathrm{Aut}(Y)$ |
| `Functor.mapEnd` | a functor gives a monoid map `End X →* End (F.obj X)` |
| `Functor.mapAut` | a functor gives a group map on automorphisms |
| `Functor.FullyFaithful.mulEquivEnd` | a fully faithful functor gives an isomorphism of endomorphism monoids |

The proof of `Aut.unitsEndEquivAut` is direct. A unit $u$ of `End X` has an inverse $u^{-1}$ with $u u^{-1} = u^{-1} u = 1$, and these two equations are the axioms of an isomorphism. In a groupoid, `End X` is a group too, by the instance `End.group`. The vertex group of the previous section has the other order of product.

#### Induced categories

Let $D$ be a category and $F : C \to D$ a map from a type $C$ to the objects of $D$. The induced category `InducedCategory D F` has the elements of $C$ as objects and the morphisms $F(X) \to F(Y)$ of $D$ as morphisms from $X$ to $Y$. A morphism is a structure `InducedCategory.Hom` with one field `hom`, and `InducedCategory.homMk` builds one. The functor `inducedFunctor F` maps the induced category into $D$. It is full and faithful by construction, which `fullyFaithfulInducedFunctor F` records. So the induced category is a full subcategory of $D$ when $F$ is injective, and in general it may repeat objects.

A concrete category such as the category of groups often uses this construction. Its objects are bundled structures, and its morphisms are those of a larger category. The equivalence `InducedCategory.homEquiv` identifies morphisms with morphisms of $D$, `InducedCategory.isoMk` builds isomorphisms, and `InducedCategory.endEquiv` identifies the endomorphism monoids. When $F$ is a bijection `e : C ≃ D`, `Equivalence.induced e` is an equivalence `InducedCategory D e ≌ D`.

#### Isomorphisms of categories

**Definition (Isomorphism of categories).** An *isomorphism of categories* $C \to D$ is a pair of functors $F : C \to D$ and $G : D \to C$ with $G \circ F = 1_C$ and $F \circ G = 1_D$, as equalities of functors. Equivalent categories need not be isomorphic: the category with one object and the category with two isomorphic objects and one morphism between each pair are equivalent, but their sets of objects have different sizes.

An isomorphism of categories is a pair of functors $F : C \to D$ and $G : D \to C$ whose composites are equal to the identity functors. The structure `IsoCat C D` holds the two functors `IsoCat.functor` and `IsoCat.inverse` and the two equations `IsoCat.unit_eq` and `IsoCat.counit_eq`. It is stronger than an equivalence, which asks only for natural isomorphisms. The library has the usual groupoid operations:

1. `IsoCat.refl`, `IsoCat.symm` and `IsoCat.trans` give the identity, the inverse and the composite.
2. `IsoCat.toEquivalence` forgets to an equivalence. Its unit and counit are the isomorphisms `eqToIso` of the two equations.
3. `Equivalence.toIsoCat` goes back when the composites of the equivalence fix each object.
4. `IsoCat.objEquiv` gives the bijection on objects.

**Proposition.** A functor $F : C \to D$ that is full, faithful and bijective on objects is part of an isomorphism of categories.

*Proof.* Let $G$ send an object $d$ to the unique $c$ with $F(c) = d$. For $g : d \to d'$, the map $F : \mathrm{Hom}(G d, G d') \to \mathrm{Hom}(d, d')$ is a bijection, so $g = F(h)$ for exactly one $h$, and $G(g) = h$. Uniqueness shows that $G$ preserves identities and composites, and that $G \circ F$ and $F \circ G$ are the identity functors. $\square$

The class `Functor.IsIso F` says that $F$ is fully faithful and bijective on objects. Such a functor has a strict inverse `Functor.strictInv F`, and `Functor.asIsomorphism F` gives an `IsoCat`. The proof builds the inverse on objects from the bijection, and on morphisms from the bijection `F.map` between hom sets. The instance `Functor.instIsEquivalence` says that $F$ is then an equivalence. The lemma `isIso_inducedFunctor_of_bijective` gives the main example: an induced category over a bijection. The library advises an equivalence over an `IsoCat` unless a construction needs the strict equations.

#### Common errors

1. The products in `End X` and `Aut X` follow the order of functions: `f * g` is `g ≫ f`. The product in `Groupoid.vertexGroup` is in diagram order. A computation that mixes the two must reverse products.
2. A goal with two different proofs of the same equality of objects is not a problem: `eqToHom` takes a proof of a proposition, and two such proofs are equal. A goal with `eqToHom` of an equality of two different objects needs the equality, not `rfl`.
3. `Functor.ext` asks for the condition on morphisms with the two corrections `eqToHom`. When the functors agree on objects by `rfl`, `simp` often removes the corrections, but the goal must still be stated in that form.

### Exercises

1. (A) Prove that `eqToHom p ≫ eqToHom p.symm` is the identity, from `eqToHom_trans` and `eqToHom_refl`.
2. (A) Show that `Iso.homCongr α β` sends an isomorphism to an isomorphism.
3. (B) Let $X$ be an object with $X \cong Y$. Show that the monoids `End X` and `End Y` are isomorphic, and that the isomorphism sends `Aut X` onto `Aut Y`.
4. (B) Show that the induced category of an injective map is equivalent to the full subcategory on its image.
5. (B) Give two categories that are equivalent but not isomorphic.
6. (C) Prove that a functor that is fully faithful and bijective on objects has an inverse functor with strict equations, and describe the inverse on morphisms.

### Reference

<?reference?>
