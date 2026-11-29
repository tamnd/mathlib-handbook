---
title: "monoidal, bicategory and coherence"
kind: api
modules:
  - Mathlib.Tactic.CategoryTheory.MonoidalComp
  - Mathlib.Tactic.CategoryTheory.BicategoricalComp
  - Mathlib.Tactic.CategoryTheory.Coherence.Datatypes
  - Mathlib.Tactic.CategoryTheory.Coherence.Normalize
  - Mathlib.Tactic.CategoryTheory.Coherence.PureCoherence
  - Mathlib.Tactic.CategoryTheory.Coherence.Basic
  - Mathlib.Tactic.CategoryTheory.Monoidal.Datatypes
  - Mathlib.Tactic.CategoryTheory.Monoidal.Normalize
  - Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence
  - Mathlib.Tactic.CategoryTheory.Monoidal.Basic
  - Mathlib.Tactic.CategoryTheory.Bicategory.Datatypes
  - Mathlib.Tactic.CategoryTheory.Bicategory.Normalize
  - Mathlib.Tactic.CategoryTheory.Bicategory.PureCoherence
  - Mathlib.Tactic.CategoryTheory.Bicategory.Basic
  - Mathlib.Tactic.CategoryTheory.Coherence
  - Mathlib.Tactic.CategoryTheory.BicategoryCoherence
explains:
  E2: [CategoryTheory.monoidalComp, CategoryTheory.MonoidalCoherence, CategoryTheory.bicategoricalComp, Mathlib.Tactic.BicategoryLike.main, Mathlib.Tactic.BicategoryLike.NormalExpr, Mathlib.Tactic.BicategoryLike.eval, Mathlib.Tactic.BicategoryLike.pureCoherence, Mathlib.Tactic.Monoidal.of_normalize_eq, Mathlib.Tactic.Monoidal.naturality_associator, Mathlib.Tactic.Coherence.LiftHom]
  E1: auto
lower:
  Mathlib.Tactic.BicategoryLike.eval: "the normalization step of Mathlib.Tactic.BicategoryLike.main, which returns a Mathlib.Tactic.BicategoryLike.NormalExpr with a proof"
families: []
requires: [V00, V24.C07, V24.C10]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## monoidal, bicategory and coherence

### Overview

In a monoidal category, the tensor product is associative and unital only up to isomorphism. So a computation contains many *structural* morphisms: the associators $\alpha$, the left unitors $\lambda$, the right unitors $\rho$, their inverses and the identities, tensored and composed with each other. The coherence theorem for monoidal categories says that two structural morphisms with the same source and target are equal. The section "Monoidal categories and coherence" of Volume 24 states and proves it. On paper, a mathematician uses the theorem without a word. In Lean, each structural morphism is a term, and two terms that the theorem makes equal are not equal by `rfl`.

The tactics of this section use the theorem. The tactic `monoidal` proves an equation in a monoidal category when the two sides have the same non-structural morphisms in the same order, and they differ only in the structural morphisms between them. The tactic `bicategory` does the same in a bicategory. The tactics `monoidal_nf` and `bicategory_nf` put both sides in the normal form and leave the goal. The operator `⊗≫` composes two morphisms and inserts the structural morphism between them that makes the types agree.

The section explains the normal form, the theorem behind the proof of the structural parts, and the older tactic `coherence`, which works through the free monoidal category. The same code serves monoidal categories and bicategories, because a monoidal category is a bicategory with one object.

### The library around it

#### Composition up to structural isomorphisms

The module `Mathlib.Tactic.CategoryTheory.MonoidalComp` defines the class `CategoryTheory.MonoidalCoherence`. An instance `MonoidalCoherence X Y` holds a chosen structural isomorphism $X ≅ Y$, and type class search builds it with the instances `CategoryTheory.MonoidalCoherence.refl`, `CategoryTheory.MonoidalCoherence.assoc`, `CategoryTheory.MonoidalCoherence.left` and their relatives. Each instance removes one associator or one unitor from the source or the target. The notation `⊗𝟙` is this isomorphism.

The composite `CategoryTheory.monoidalComp`, written `f ⊗≫ g`, is $f ≫ {⊗𝟙}.\mathrm{hom} ≫ g$ for $f : W \to X$ and $g : Y \to Z$ when an instance `MonoidalCoherence X Y` exists. The source of the module gives a typical use. Let $R$ be a morphism $V_2 \otimes V_3 \to V_3 \otimes V_2$. The morphism $V_1 \otimes V_2 \otimes V_3 \otimes V_4 \otimes V_5 \to V_1 \otimes V_3 \otimes V_2 \otimes V_4 \otimes V_5$ that applies $R$ to the second and the third factor is `𝟙 _ ⊗≫ V₁ ◁ R ▷ V₄ ▷ V₅ ⊗≫ 𝟙 _`. The two operators `⊗≫` insert the associators that change the brackets of the five factors. The composite `CategoryTheory.monoidalIsoComp`, written `≪⊗≫`, does the same for isomorphisms. The module `Mathlib.Tactic.CategoryTheory.BicategoricalComp` gives the same tools in a bicategory: the class `CategoryTheory.BicategoricalCoherence` and the composite `CategoryTheory.bicategoricalComp`.

#### The normal form

The modules `Mathlib.Tactic.CategoryTheory.Coherence.Datatypes` and `Mathlib.Tactic.CategoryTheory.Coherence.Normalize` hold the data and the normalization for bicategories. A morphism of a monoidal category is read as a 2-morphism of a bicategory with one object. The type `Mathlib.Tactic.BicategoryLike.Mor₁` holds the 1-morphisms, which are the objects of the monoidal category, and `Mathlib.Tactic.BicategoryLike.Mor₂Iso` holds the structural 2-isomorphisms, with constructors for composition, whiskering, inverse, `⊗≫` and atoms. The structure `Mathlib.Tactic.BicategoryLike.Atom` is a non-structural 2-morphism, such as a variable $f$ of the goal. The monad `Mathlib.Tactic.BicategoryLike.CoherenceM` carries the context, of type `Mathlib.Tactic.Monoidal.Context` or `Mathlib.Tactic.Bicategory.Context`.

A 2-morphism is in normal form when it has the shape
$$\alpha_0 ≫ \eta_0 ≫ \alpha_1 ≫ \eta_1 ≫ \dots ≫ \alpha_m ≫ \eta_m ≫ \alpha_{m+1},$$
where each $\alpha_i$ is structural and each $\eta_i$ is a non-structural layer. A layer is one non-structural piece, whiskered on the left and on the right by 1-morphisms. The type `Mathlib.Tactic.BicategoryLike.NormalExpr` has two constructors for this list: `nil` for the last structural part and `cons` for a structural part, a layer and the rest.

**Definition (Normalization).** The function `Mathlib.Tactic.BicategoryLike.eval` computes the normal form of a term and a proof that the term equals it. It uses one lemma for each form of term. For example, `Mathlib.Tactic.Monoidal.evalWhiskerLeft_comp` states that $(f \otimes g) \triangleleft \eta$ is the composite of an associator, $f \triangleleft (g \triangleleft \eta)$ and an inverse associator. So the whiskerings go to the inside, and the structural morphisms that this creates go to the parts $\alpha_i$. The modules `Mathlib.Tactic.CategoryTheory.Monoidal.Normalize` and `Mathlib.Tactic.CategoryTheory.Bicategory.Normalize` hold these lemmas for the two cases, and `Mathlib.Tactic.CategoryTheory.Monoidal.Datatypes` and `Mathlib.Tactic.CategoryTheory.Bicategory.Datatypes` read the terms of Lean into the data.

#### The main function

The module `Mathlib.Tactic.CategoryTheory.Coherence.Basic` holds `Mathlib.Tactic.BicategoryLike.main`, which is the tactic `monoidal` from `Mathlib.Tactic.CategoryTheory.Monoidal.Basic` and the tactic `bicategory` from `Mathlib.Tactic.CategoryTheory.Bicategory.Basic`. It works in three steps.

1. It computes the normal forms $\alpha_0 ≫ \eta_0 ≫ \dots$ of the left side and $\alpha'_0 ≫ \eta'_0 ≫ \dots$ of the right side, with `Mathlib.Tactic.BicategoryLike.normalForm`.
2. It splits the equation into the equations $\alpha_i = \alpha'_i$ and $\eta_i = \eta'_i$, with the lemma `Mathlib.Tactic.BicategoryLike.mk_eq_of_cons`.
3. It closes each $\eta_i = \eta'_i$ by `rfl`, and each $\alpha_i = \alpha'_i$ by `Mathlib.Tactic.BicategoryLike.pureCoherence`.

So `monoidal` succeeds when the two sides have the same layers in the same order. The normal form does not move one layer past another. The exchange law `CategoryTheory.MonoidalCategory.whisker_exchange` changes the order of two layers, so `monoidal` cannot prove it, and a goal that needs it must first be rewritten with it.

#### The proof of the structural parts

The module `Mathlib.Tactic.CategoryTheory.Coherence.PureCoherence` proves an equation $\eta = \theta$ of two structural isomorphisms $f ≅ g$. It is a version, at the level of the tactic, of the proof of coherence for the free bicategory: `CategoryTheory.FreeBicategory.normalizeIso` and `CategoryTheory.FreeBicategory.normalize_naturality`. The function `Mathlib.Tactic.BicategoryLike.normalize` sends a 1-morphism $f$ to the list of its atoms, with a structural isomorphism $\nu_f : \mathbb{1} \otimes f ≅ \bar f$ to the product $\bar f$ of the list, built from associators and unitors. Then the function proves the naturality $(\mathbb{1} \triangleleft \eta) ≫ \nu_g = \nu_f$ by induction on the term $\eta$, with one lemma for each constructor. The lemma `Mathlib.Tactic.Monoidal.naturality_associator` is the case of an associator. The last step is the following theorem, which is `Mathlib.Tactic.Monoidal.of_normalize_eq` in Lean.

**Theorem.** Let $\eta, \theta : f ≅ g$ be isomorphisms in a monoidal category, and let $\nu_f : \mathbb{1} \otimes f ≅ f'$ and $\nu_g : \mathbb{1} \otimes g ≅ f'$. If $(\mathbb{1} \triangleleft \eta) ≫ \nu_g = \nu_f$ and $(\mathbb{1} \triangleleft \theta) ≫ \nu_g = \nu_f$, then $\eta = \theta$.

*Proof.* Compose the two hypotheses on the right with $\nu_g^{-1}$. This gives $\mathbb{1} \triangleleft \eta = \nu_f ≫ \nu_g^{-1} = \mathbb{1} \triangleleft \theta$. The left unitor is natural, so $(\mathbb{1} \triangleleft \eta) ≫ \lambda_g = \lambda_f ≫ \eta$. Thus $\eta = \lambda_f^{-1} ≫ (\mathbb{1} \triangleleft \eta) ≫ \lambda_g$, and the same holds for $\theta$. The right sides are equal, so $\eta = \theta$. $\square$

The naturality holds for each structural $\eta$, so `pureCoherence` proves each true equation of structural isomorphisms. This is the coherence theorem in a form that a program can check. The modules `Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence` and `Mathlib.Tactic.CategoryTheory.Bicategory.PureCoherence` give the lemmas for the two cases and the tactics `monoidal_coherence` and `bicategory_coherence`, which prove only equations of structural morphisms.

#### The older coherence tactic

The module `Mathlib.Tactic.CategoryTheory.Coherence` defines `coherence` and `pure_coherence`. They use a different method. The classes `Mathlib.Tactic.Coherence.LiftObj` and `Mathlib.Tactic.Coherence.LiftHom` lift an object and a structural morphism to the free monoidal category `CategoryTheory.FreeMonoidalCategory`, and type class search finds the lifts. The tactic changes the goal to an equation of the images of the lifts under `CategoryTheory.FreeMonoidalCategory.projectMap`. In the free monoidal category, any two morphisms with the same source and target are equal by `CategoryTheory.FreeMonoidalCategory.subsingleton_hom`. For a goal with non-structural morphisms, `coherence` uses the lemma `Mathlib.Tactic.Coherence.assoc_liftHom` to split off the longest structural prefix of each side, and it repeats. The module `Mathlib.Tactic.CategoryTheory.BicategoryCoherence` gives the lifts for bicategories. Both tactics print a warning that recommends `monoidal` or `bicategory`. The method through type class search is slow on large goals, and the option `synthInstance.maxSize` can need a larger value.

#### Common errors

1. `monoidal` fails when the two sides have the same non-structural morphisms in a different order. Rewrite with `CategoryTheory.MonoidalCategory.whisker_exchange` until the orders agree, or use `monoidal_nf` to see the two normal forms.
2. `f ⊗≫ g` fails to elaborate when no instance `CategoryTheory.MonoidalCoherence X Y` exists for the target $X$ of $f$ and the source $Y$ of $g$. Then $X$ and $Y$ differ by more than brackets and units, for example by the order of two factors.
3. `pure_coherence` fails on a goal with a variable morphism, because a variable has no lift to the free monoidal category. Use `monoidal`.

### Exercises

1. (A) Write the normal form of the left unitor $\lambda_X : \mathbb{1} \otimes X \to X$ and of $f ≫ \lambda_X^{-1}$ for $f : X \to X$. Say which parts are structural.
2. (A) Give the type of `f ⊗≫ g` for $f : W \to (X \otimes Y) \otimes Z$ and $g : X \otimes (Y \otimes Z) \to V$, and the structural morphism that `⊗≫` inserts.
3. (B) Prove the theorem of this section in the case $f = g$ and $\theta = \mathrm{id}$: if $(\mathbb{1} \triangleleft \eta) ≫ \nu = \nu$, then $\eta = \mathrm{id}$.
4. (B) Explain why `monoidal` cannot prove the exchange law $(f \triangleleft \eta) ≫ (\theta \triangleright g') = (\theta \triangleright g) ≫ (f' \triangleleft \eta)$, although both sides have the same string diagram up to deformation.
5. (B) A monoidal category is a bicategory with one object. Explain how this lets one code for normal forms serve `monoidal` and `bicategory`.
6. (C) In the category of sets with the cartesian product, the swap $X \times X \to X \times X$ is not the identity. Explain why this does not contradict the success of `pureCoherence` on each equation of structural morphisms.

### Reference

<?reference?>
