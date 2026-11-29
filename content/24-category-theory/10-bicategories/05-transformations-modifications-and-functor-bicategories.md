---
title: Transformations, modifications and functor bicategories
kind: api
modules:
  - Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Lax
  - Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Oplax
  - Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
  - Mathlib.CategoryTheory.Bicategory.Modification.Lax
  - Mathlib.CategoryTheory.Bicategory.Modification.Oplax
  - Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
  - Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Lax
  - Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Oplax
  - Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
explains:
  E2: [CategoryTheory.Lax.LaxTrans, CategoryTheory.Oplax.OplaxTrans, CategoryTheory.Oplax.StrongTrans, CategoryTheory.Oplax.StrongTrans.mkOfOplax', CategoryTheory.Pseudofunctor.StrongTrans, CategoryTheory.Oplax.OplaxTrans.Modification, CategoryTheory.Pseudofunctor.StrongTrans.Modification, CategoryTheory.Pseudofunctor.StrongTrans.isoMk, CategoryTheory.Oplax.OplaxTrans.OplaxFunctor.bicategory, CategoryTheory.Pseudofunctor.StrongTrans.instBicategory, CategoryTheory.Lax.StrongTrans, CategoryTheory.Lax.StrongTrans.mkOfLax, CategoryTheory.Pseudofunctor.StrongTrans.mkOfOplax, CategoryTheory.Pseudofunctor.StrongTrans.categoryStruct]
  E1: auto
lower:
  CategoryTheory.Lax.StrongTrans: "the lax functor form of Oplax.StrongTrans, with the same fields and axioms"
  CategoryTheory.Lax.StrongTrans.mkOfLax: "the lax form of Oplax.StrongTrans.mkOfOplax, which builds a strong transformation from a lax one with chosen inverses"
  CategoryTheory.Pseudofunctor.StrongTrans.mkOfOplax: "a constructor that copies the fields of an Oplax.StrongTrans between the underlying oplax functors"
  CategoryTheory.Pseudofunctor.StrongTrans.categoryStruct: "the scoped notation instance for StrongTrans.id and StrongTrans.vcomp, whose laws hold only up to modification in Pseudofunctor.StrongTrans.instBicategory"
families: []
requires: [V24.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Transformations, modifications and functor bicategories

### Overview

Between two functors there are natural transformations, and between two functors from $C$ to $D$ these form the category of functors. For lax functors, oplax functors and pseudofunctors between bicategories there is one more level. A *transformation* $\eta : F \to G$ has a 1-morphism $\eta_a : F(a) \to G(a)$ for each object $a$, and the naturality square for $f : a \to b$ commutes only up to a given 2-morphism. A *modification* $\Gamma : \eta \to \theta$ between two transformations has a 2-morphism $\Gamma_a : \eta_a \to \theta_a$ for each object, compatible with the naturality 2-morphisms.

The functors of each kind from $B$ to $C$, with the transformations as 1-morphisms and the modifications as 2-morphisms, form a bicategory. This section is the API of the transformations, of the modifications and of these functor bicategories.

### The library around it

#### Three kinds of transformations

For $f : a \to b$, the naturality square of $\eta$ has the two composites $F(f) \gg \eta_b$ and $\eta_a \gg G(f)$ from $F(a)$ to $G(b)$. The kind of the transformation is the direction of the naturality 2-morphism:

| Kind | Naturality 2-morphism |
|---|---|
| lax | `η.app a ≫ G.map f ⟶ F.map f ≫ η.app b` |
| oplax | `F.map f ≫ η.app b ⟶ η.app a ≫ G.map f` |
| strong | `F.map f ≫ η.app b ≅ η.app a ≫ G.map f` |

Mathlib defines each kind of transformation for each kind of functor that it needs, and puts them in namespaces by the kind of functor. Between oplax functors, the structures are `Oplax.LaxTrans F G`, `Oplax.OplaxTrans F G` and `Oplax.StrongTrans F G`. Between lax functors, they are `Lax.LaxTrans F G`, `Lax.OplaxTrans F G` and `Lax.StrongTrans F G`. Between pseudofunctors, Mathlib uses the strong transformations, `Pseudofunctor.StrongTrans F G`, and `Pseudofunctor.StrongTrans.toOplax` sees one as a strong transformation between the underlying oplax functors.

**Definition (Strong transformation of lax functors).** Let $F, G : B \to C$ be lax functors. A strong transformation $\eta : F \to G$ is a 1-morphism $\eta_a : F(a) \to G(a)$ for each object $a$ and an invertible 2-morphism $\eta_a \gg G(f) \cong F(f) \gg \eta_b$ for each $f : a \to b$, natural in $f$ and compatible with the comparisons of $F$ and $G$. It is the structure `Lax.StrongTrans F G`, and it is the lax form of `Oplax.StrongTrans`.

The naturality 2-morphism is `η.naturality f`. The axioms say that it is natural in $f$ for 2-morphisms, `Oplax.OplaxTrans.naturality_naturality`, and compatible with the comparisons of $F$ and $G$ for identities and composites, `Oplax.OplaxTrans.naturality_id` and `Oplax.OplaxTrans.naturality_comp`. The lemmas with the same names in the other namespaces are the same axioms.

**Proposition.** An oplax transformation whose naturality 2-morphisms are all invertible is a strong transformation.

*Proof.* The data of a strong transformation are the components and the invertible naturality 2-morphisms, with the same axioms on the forward 2-morphisms. The axioms are those of the oplax transformation. $\square$

This is `Oplax.StrongTrans.mkOfOplax'`, with `IsIso` instances as hypotheses. The variant `Oplax.StrongTrans.mkOfOplax` takes the inverses as data in the structure `Oplax.OplaxTrans.StrongCore`, and `Lax.StrongTrans.mkOfLax` and `Lax.StrongTrans.mkOfLax'` do the same for lax transformations: a lax transformation $\eta$ with inverses of its naturality 2-morphisms, in the structure `Lax.LaxTrans.StrongCore η`, gives a strong transformation of lax functors, by the same proof.

**Proposition.** Let $F$ and $G$ be pseudofunctors. A strong transformation between the underlying oplax functors of $F$ and $G$ is a strong transformation $F \to G$.

*Proof.* The two structures have the same fields: the components, the invertible naturality 2-morphisms and the three axioms. The axioms only use the comparisons of $F$ and $G$, which are the same in the two views. $\square$

This is `Pseudofunctor.StrongTrans.mkOfOplax`, which copies the fields. The function `Pseudofunctor.StrongTrans.toOplax` goes in the other direction.

#### Composition of transformations

The identity transformation `Oplax.OplaxTrans.id F` has the identity 1-morphisms as components and the unitors as naturality 2-morphisms. The composite `Oplax.OplaxTrans.vcomp η θ` has the components $\eta_a \gg \theta_a$, and its naturality 2-morphism is
$$F(f) \gg (\eta_b \gg \theta_b) \cong (F(f) \gg \eta_b) \gg \theta_b \to (\eta_a \gg G(f)) \gg \theta_b \cong \eta_a \gg (G(f) \gg \theta_b) \to \eta_a \gg (\theta_a \gg H(f)) \cong (\eta_a \gg \theta_a) \gg H(f),$$
made of associators and the whiskered naturality 2-morphisms of $\eta$ and $\theta$. The lax and the strong versions are `Lax.LaxTrans.vComp`, `Oplax.StrongTrans.vcomp` and `Pseudofunctor.StrongTrans.vcomp`. These give scoped `CategoryStruct` instances on the type of functors, one in each namespace, such as `Oplax.OplaxTrans.categoryStruct`. Open the namespace to use `η ≫ θ` for the composite and `𝟙 F` for the identity.

**Definition (Composition of strong transformations).** For pseudofunctors $F, G, H : B \to C$, the identity strong transformation of $F$ and the composite of strong transformations $\eta : F \to G$ and $\theta : G \to H$, with components $(\theta \circ \eta)_a = \eta_a \gg \theta_a$, make the pseudofunctors $B \to C$ the objects of a category structure. It has no category laws: these hold only up to invertible modifications, in the bicategory below.

This is the scoped instance `Pseudofunctor.StrongTrans.categoryStruct`, made of `Pseudofunctor.StrongTrans.id` and `Pseudofunctor.StrongTrans.vcomp`. Use `open scoped Pseudofunctor.StrongTrans`. The lemma `Pseudofunctor.StrongTrans.comp_app` gives the components of `η ≫ θ`.

#### Modifications

A modification between two oplax transformations $\eta, \theta : F \to G$ is a structure `Oplax.OplaxTrans.Modification η θ` with a 2-morphism `Γ.app a : η.app a ⟶ θ.app a` for each object, and the condition `Oplax.OplaxTrans.Modification.naturality`: for each $f : a \to b$,
$$(F(f) \triangleleft \Gamma_b) \gg \theta.\mathrm{naturality}\ f = \eta.\mathrm{naturality}\ f \gg (\Gamma_a \triangleright G(f)).$$
For strong transformations between pseudofunctors, the condition uses the forward part of the naturality isomorphisms, in `Pseudofunctor.StrongTrans.Modification`. The identity and composite modifications are `Modification.id` and `Modification.vcomp` in each namespace, and `Modification.ext` says that two modifications are equal when their components are equal.

The modifications form a category on the type of transformations from $F$ to $G$, such as `Oplax.OplaxTrans.homCategory`. Its morphisms are the structure `Oplax.OplaxTrans.Hom η θ`, a wrapper around a modification, with `Hom.of` and `Hom.as` to move between the two. The wrapper keeps the `Quiver` instance on transformations separate from the type of modifications. The lemma `Oplax.OplaxTrans.homCategory.ext` proves that two morphisms of this category are equal from their components.

**Proposition.** A modification whose components are all invertible is invertible.

*Proof.* Let $\Gamma$ have invertible components. The family $\Gamma_a^{-1}$ satisfies the condition of a modification from $\theta$ to $\eta$: compose the condition for $\Gamma$ on the left with $F(f) \triangleleft \Gamma_b^{-1}$ and on the right with $\Gamma_a^{-1} \triangleright G(f)$. The composites with $\Gamma$ are identities in each component, so they are identities. $\square$

This is `Pseudofunctor.StrongTrans.isoMk` and its variants `Oplax.OplaxTrans.isoMk` and `Lax.LaxTrans.isoMk`. They take a family of invertible 2-morphisms with the naturality condition and give an isomorphism in the category of transformations.

#### Functor bicategories

**Theorem.** For bicategories $B$ and $C$, the pseudofunctors from $B$ to $C$, the strong transformations and the modifications form a bicategory.

*Proof sketch.* The Hom categories are the categories of modifications. The whiskering of a modification $\Gamma : \theta \to \iota$ by a transformation $\eta$ has components $\eta_a \triangleleft \Gamma_a$, and the whiskering on the other side has components $\Gamma_a \triangleright \iota_a$. The associator and the unitors are the modifications whose components are the associators and unitors of $C$. The axioms hold in each component, since they are the axioms of $C$. The naturality condition of these modifications follows from the coherence of $C$. $\square$

This is `Pseudofunctor.StrongTrans.instBicategory`. It is a scoped instance in the namespace `Pseudofunctor.StrongTrans`, so that other bicategory structures on `Pseudofunctor B C` can be defined later. The same construction gives the bicategories `Oplax.OplaxTrans.OplaxFunctor.bicategory` and `Oplax.LaxTrans.OplaxFunctor.bicategory` on oplax functors, and `Lax.LaxTrans.LaxFunctor.bicategory` and `Lax.OplaxTrans.LaxFunctor.bicategory` on lax functors. The structure maps of these bicategories, such as `Oplax.OplaxTrans.whiskerLeft` and `Oplax.OplaxTrans.associator`, are defined in each namespace.

#### Common errors

1. The bicategory instances on functors are scoped. Without `open Pseudofunctor.StrongTrans` or the matching namespace, `F ⟶ G` for two pseudofunctors has no meaning, and with two namespaces open the instances can conflict.
2. A 2-morphism of the functor bicategory is a `Hom η θ`, not a `Modification η θ`. Use `Hom.of` to wrap a modification and `Hom.as` to unwrap it, or use `isoMk` and `homCategory.ext`.
3. The words lax and oplax are used twice: for the functors and for the transformations. `Lax.OplaxTrans` is an oplax transformation between lax functors, and `Oplax.LaxTrans` is a lax transformation between oplax functors.

### Exercises

1. (A) Show that a strong transformation between two pseudofunctors from `LocallyDiscrete C` to `LocallyDiscrete D` is a natural transformation between the corresponding functors from $C$ to $D$.
2. (A) Write the components and the naturality 2-morphism of `Oplax.OplaxTrans.id F`, and check the axiom `naturality_id` for them.
3. (B) Let $B$ be the one-object bicategory of a monoidal category $M$ and $C$ that of a monoidal category $N$. Describe an oplax transformation between two oplax functors from $B$ to $C$.
4. (B) Let $\Gamma$ be a modification between two strong transformations of pseudofunctors whose components are invertible. Use `Pseudofunctor.StrongTrans.isoMk` to build an isomorphism in the category of transformations, and show that the components of its inverse are the inverses $\Gamma_a^{-1}$.
5. (B) Check that the whiskering of a modification by a transformation, as in the proof sketch, satisfies the condition of a modification.
6. (C) Let $\eta$ be a strong transformation between pseudofunctors whose components $\eta_a$ are equivalences in $C$. Construct, for each $a$, an inverse 1-morphism, and show that the inverses form a strong transformation in the other direction.

### Reference

<?reference?>
