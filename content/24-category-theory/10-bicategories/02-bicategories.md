---
title: Bicategories
kind: api
modules:
  - Mathlib.CategoryTheory.Bicategory.Basic
  - Mathlib.CategoryTheory.Bicategory.Strict.Basic
  - Mathlib.CategoryTheory.Bicategory.EqToHom
  - Mathlib.CategoryTheory.Bicategory.End
  - Mathlib.CategoryTheory.Bicategory.SingleObj
  - Mathlib.CategoryTheory.Bicategory.Opposites
  - Mathlib.CategoryTheory.Bicategory.Product
  - Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
  - Mathlib.CategoryTheory.Bicategory.LocallyGroupoid
explains:
  E2: [CategoryTheory.Bicategory, CategoryTheory.Bicategory.pentagon, CategoryTheory.Bicategory.triangle, CategoryTheory.Bicategory.whisker_exchange, CategoryTheory.Bicategory.Strict, CategoryTheory.EndMonoidal, CategoryTheory.MonoidalSingleObj, Bicategory.Opposite.bicategory, CategoryTheory.LocallyDiscrete, CategoryTheory.Bicategory.Pith]
  E1: auto
families: []
requires: [V24.C01, V24.C02, V24.C07]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Bicategories

### Overview

In the category `Cat`, two functors $F, G : C \to D$ can be compared by natural transformations, and most statements about functors hold only up to natural isomorphism. A *bicategory* records this structure. It has objects, *1-morphisms* between objects, and *2-morphisms* between parallel 1-morphisms. The 1-morphisms from $a$ to $b$ with the 2-morphisms between them form a category. Composition of 1-morphisms is associative and unital only up to given invertible 2-morphisms, the associator and the unitors, and these satisfy the pentagon and triangle axioms of a monoidal category.

The main examples are `Cat` with functors and natural transformations, a monoidal category seen as a bicategory with one object, the bicategory of spans of Section 3, and the bicategory of profunctors of Chapter 5. This section gives the definition, the basic constructions on bicategories, and the special cases of strict, locally discrete and locally groupoidal bicategories.

### The library around it

#### The definition

A bicategory structure on a type `B` is the class `Bicategory B`. It extends `CategoryStruct B`, so `a ⟶ b` is the type of 1-morphisms, `𝟙 a` is the identity 1-morphism and `f ≫ g` is the composite. For each pair of objects, `Bicategory.homCategory a b` is a category on `a ⟶ b`, whose morphisms are the 2-morphisms, written `η : f ⟶ g`. The other data are:

| Lean name | Notation | Type |
|---|---|---|
| `Bicategory.whiskerLeft` | `f ◁ η` | `f ≫ g ⟶ f ≫ h` for `η : g ⟶ h` |
| `Bicategory.whiskerRight` | `η ▷ h` | `f ≫ h ⟶ g ≫ h` for `η : f ⟶ g` |
| `Bicategory.associator` | `α_ f g h` | `(f ≫ g) ≫ h ≅ f ≫ (g ≫ h)` |
| `Bicategory.leftUnitor` | `λ_ f` | `𝟙 a ≫ f ≅ f` |
| `Bicategory.rightUnitor` | `ρ_ f` | `f ≫ 𝟙 b ≅ f` |

The axioms say that whiskering is functorial, that the associator and the unitors are natural, and that the pentagon `Bicategory.pentagon` and the triangle `Bicategory.triangle` hold. This is the form of the axioms with whiskering, the same as for monoidal categories in Chapter 7. The horizontal composite of $\eta : f \to g$ and $\theta : h \to i$ is $(\eta \triangleright h) \gg (g \triangleleft \theta)$.

**Proposition.** For $\eta : f \to g$ in $a \to b$ and $\theta : h \to i$ in $b \to c$,
$$(f \triangleleft \theta) \gg (\eta \triangleright i) = (\eta \triangleright h) \gg (g \triangleleft \theta).$$

*Proof.* This is one of the axioms in the form of Mathlib: the whiskering $\eta \triangleright -$ is natural with respect to 2-morphisms in its second argument. It says that the two ways to compose $\eta$ and $\theta$ horizontally agree. $\square$

This is `Bicategory.whisker_exchange`. The other lemmas of `Mathlib.CategoryTheory.Bicategory.Basic` are the rules that `simp` and the tactic `bicategory` use: `Bicategory.whiskerLeft_comp`, `Bicategory.id_whiskerLeft`, `Bicategory.associator_naturality_left`, the variants of the pentagon such as `Bicategory.pentagon_inv`, and `Bicategory.unitors_equal`, which says that $\lambda_{\mathbb{1}} = \rho_{\mathbb{1}}$. The functors `Bicategory.precomposing` and `Bicategory.postcomposing` present composition as a functor of two variables, and `Bicategory.associatorNatIsoLeft` and its variants present the associator as a natural isomorphism. In `Cat`, the bicategory instance is `Cat.bicategory`.

#### Strict bicategories and equalities

A bicategory is *strict* when composition of 1-morphisms is associative and unital up to equality, and the associator and unitors are the isomorphisms that these equalities give: `Bicategory.Strict`, with `Bicategory.Strict.associator_eqToIso`. A strict bicategory has an underlying category, `StrictBicategory.category`. The bicategory `Cat` is strict, since composition of functors is associative up to equality in Mathlib.

The module `Mathlib.CategoryTheory.Bicategory.EqToHom` handles equalities of 1-morphisms. The lemmas `Bicategory.associator_hom_congr`, `Bicategory.leftUnitor_hom_congr` and `Bicategory.whiskerRight_congr` move `eqToHom` across the structure maps, and `Bicategory.eqToHomTransIso` compares `eqToHom` of a composite equality with the composite of the `eqToHom` maps.

#### Monoidal categories and bicategories with one object

For an object $a$ of a bicategory, the 1-morphisms $a \to a$ form a monoidal category, with composition as tensor product: `EndMonoidal a`, with the instance `instMonoidalCategoryHom`. Conversely, a monoidal category $C$ is a bicategory with one object, `MonoidalSingleObj C`, with 1-morphisms the objects of $C$ and 2-morphisms the morphisms of $C$.

**Proposition.** For a monoidal category $C$, the monoidal category of endomorphisms of the single object of `MonoidalSingleObj C` is monoidally equivalent to $C$.

*Proof.* The 1-morphisms from the single object to itself are the objects of $C$, and the 2-morphisms are the morphisms of $C$, by definition. The composite of 1-morphisms is the tensor product, and the associator and unitors are those of $C$. So the functor that unpacks a 1-morphism is the identity on the data and is monoidal. $\square$

This is `MonoidalSingleObj.endMonoidalStarFunctorEquivalence`, with the functor `MonoidalSingleObj.endMonoidalStarFunctor` and its monoidal structure. The same construction for categories is the monoid of endomorphisms of an object of Chapter 2.

#### Opposites and products

The opposite bicategory `Bᵒᵖ` reverses the 1-morphisms and keeps the direction of the 2-morphisms: a 2-morphism from `f.op` to `g.op` is a 2-morphism from $f$ to $g$, wrapped in the structure `Bicategory.Opposite.Hom2`. The instance is `Bicategory.Opposite.bicategory`, and `Bicategory.Opposite.op2` and `Bicategory.Opposite.opFunctor` move 2-morphisms to the opposite. The isomorphisms `Iso.op2` and `Iso.unop2` move invertible 2-morphisms.

The product of two bicategories has the pairs of objects, 1-morphisms and 2-morphisms, and componentwise structure: `Bicategory.prod`. The projections `Bicategory.Prod.fst` and `Bicategory.Prod.snd` and the swap `Bicategory.Prod.swap` are strict pseudofunctors, and `Bicategory.Prod.sectL` and `Bicategory.Prod.sectR` include one factor at a fixed object of the other. Pseudofunctors are the subject of Section 4.

#### Locally discrete and locally groupoidal bicategories

A category $C$ gives the bicategory `LocallyDiscrete C`, whose objects are the objects of $C$, whose 1-morphisms are the morphisms of $C$, and whose only 2-morphisms are identities. The 1-morphism of `LocallyDiscrete C` for $f$ is `f.toLoc`. Each Hom category of a locally discrete bicategory is discrete, `Bicategory.IsLocallyDiscrete`, and so the bicategory is strict, `Bicategory.instStrictOfIsLocallyDiscrete`. Locally discrete bicategories let a functor on a category be seen as a pseudofunctor, and the Grothendieck construction of Section 8 uses them.

A bicategory is *locally groupoidal* when all its 2-morphisms are invertible, `Bicategory.IsLocallyGroupoid`. Each bicategory $B$ has a locally groupoidal part `Bicategory.Pith B`, with the same objects and 1-morphisms and only the invertible 2-morphisms, and an inclusion pseudofunctor `Bicategory.Pith.inclusion`. A lax functor into a locally groupoidal bicategory is a pseudofunctor, since its structure 2-morphisms are invertible: `Bicategory.Pseudofunctor.ofLaxFunctorToLocallyGroupoid`.

#### Common errors

1. In Mathlib, the composite `f ≫ g` of 1-morphisms is "first `f`, then `g`", and the whiskering `f ◁ η` puts $f$ on the left of the composite `f ≫ g`. The textbook notation $g \circ f$ has the reverse order.
2. The opposite bicategory `Bᵒᵖ` reverses only the 1-morphisms. A bicategory with the 2-morphisms reversed is a different construction, and Mathlib does not use the notation `ᵒᵖ` for it.
3. The equality `(f ≫ g) ≫ h = f ≫ (g ≫ h)` is false in a general bicategory. Use the associator `α_ f g h`, or the class `Bicategory.Strict` when the bicategory is strict.

### Exercises

1. (A) Write the pentagon and the triangle axioms for `MonoidalSingleObj C` and show that they are the pentagon and triangle axioms of the monoidal category $C$.
2. (A) Show that in `LocallyDiscrete C` the associator and the unitors are identities.
3. (B) Prove `Bicategory.unitors_equal` from the triangle axiom and the naturality of the unitors, as in Chapter 7.
4. (B) Show that the horizontal composite of $\eta$ and $\theta$ defined with the other order of whiskering is the same 2-morphism, and that horizontal composition is a functor $(a \to b) \times (b \to c) \to (a \to c)$.
5. (B) Show that the opposite of `MonoidalSingleObj C` is `MonoidalSingleObj` of the monoidal category $C$ with the reversed tensor product.
6. (C) Show that a bicategory in which each Hom category is a groupoid and each 1-morphism has an inverse up to invertible 2-morphism gives a group for each object, with the isomorphism classes of 1-morphisms from the object to itself as elements.

### Reference

<?reference?>
