---
title: Sums, products and families of categories
kind: api
modules:
  - Mathlib.CategoryTheory.Pi.Basic
  - Mathlib.CategoryTheory.Sigma.Basic
  - Mathlib.CategoryTheory.Sums.Basic
  - Mathlib.CategoryTheory.Sums.Associator
  - Mathlib.CategoryTheory.Sums.Products
  - Mathlib.CategoryTheory.Products.Associator
  - Mathlib.CategoryTheory.Products.Bifunctor
  - Mathlib.CategoryTheory.Products.Unitor
  - Mathlib.CategoryTheory.PEmpty
  - Mathlib.CategoryTheory.PUnit
  - Mathlib.CategoryTheory.Discrete.SumsProducts
explains:
  E2: [CategoryTheory.pi, CategoryTheory.isIso_pi_iff, CategoryTheory.Sigma.sigma, CategoryTheory.Sigma.desc, CategoryTheory.sum, CategoryTheory.hom_inl_inr_false, CategoryTheory.Sum.functorEquiv, CategoryTheory.prod.associativity, CategoryTheory.equiv_punit_iff_unique, CategoryTheory.equivalenceOfIsEmpty, CategoryTheory.Discrete.productEquiv, CategoryTheory.Discrete.sumEquiv, CategoryTheory.IsDiscrete.prod, CategoryTheory.IsDiscrete.sum]
  E1: auto
lower:
  CategoryTheory.Discrete.productEquiv: "the identity on objects between Discrete (J × K) and the product category, a direct check"
  CategoryTheory.Discrete.sumEquiv: "the identity on objects between Discrete (J ⊕ K) and the sum category, a direct check"
  CategoryTheory.IsDiscrete.prod: "an instance that follows from the Hom sets of the product category CategoryTheory.prod"
  CategoryTheory.IsDiscrete.sum: "an instance that follows from the Hom sets of the sum category CategoryTheory.sum"
families: []
requires: []
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Sums, products and families of categories

### Overview

Section 1 builds the product $C \times D$ of two categories. This section collects the other ways to combine categories: the product of a family, the disjoint union of a family, the sum $C \sqcup D$ of two categories, the empty category and the category with one object. It also gives the coherence of these constructions: the product is associative and has the one-object category as a unit, up to equivalence, and the same holds for the sum with the empty category.

These constructions are the products and the coproducts of the category $\mathbf{Cat}$ of small categories, which Chapter 4 studies as limits. A reader meets them as the index categories of diagrams. A diagram over a sum is a pair of diagrams, and a diagram over a family is a family of diagrams. The sections later in the volume use the coherence equivalences without comment, and this section says where they live.

### The library around it

#### Families of categories

Let $(C_i)_{i \in I}$ be a family of categories. Their *product* has the families $X = (X_i)$ with $X_i \in C_i$ as objects, and the families $(f_i : X_i \to Y_i)$ as morphisms, with composition in each coordinate.

The instance is `CategoryTheory.pi`, on the type of dependent functions `(i : I) → C i`. A morphism `f : X ⟶ Y` is a function, and `f i` is its component, so a lemma such as `CategoryTheory.Pi.comp_apply` says that $(f \gg g)_i = f_i \gg g_i$. The functor `CategoryTheory.Pi.eval C i` is the projection to $C_i$. The functor `CategoryTheory.Pi.comap C h` restricts a family along a map $h : J \to I$ of indices, and `CategoryTheory.Pi.comapEvalIsoEval` says that the restriction followed by the projection at $j$ is the projection at $h(j)$.

**Proposition.** A morphism $f$ of the product category is an isomorphism if and only if each component $f_i$ is an isomorphism.

*Proof.* If $f$ has an inverse $g$, then $g_i$ is an inverse of $f_i$, because composition is computed in each coordinate. Conversely, choose an inverse $g_i$ of each $f_i$. The family $g = (g_i)$ is a morphism of the product, and $f \gg g$ and $g \gg f$ are the identities in each coordinate. $\square$

The statement is `CategoryTheory.isIso_pi_iff`. The function `CategoryTheory.Pi.isoMk` builds an isomorphism from a family of isomorphisms, and `CategoryTheory.Pi.isoApp` takes the component of an isomorphism.

The library has the functors and natural transformations in each coordinate.

| Lean name | Statement |
|---|---|
| `CategoryTheory.Functor.pi` | a family $F_i : C_i \to D_i$ gives $\prod_i C_i \to \prod_i D_i$ |
| `CategoryTheory.Functor.pi'` | a family $F_i : A \to C_i$ gives $A \to \prod_i C_i$ |
| `CategoryTheory.Functor.pi'CompEval` | the functor `CategoryTheory.Functor.pi'` followed by the projection at $i$ is $F_i$ |
| `CategoryTheory.NatTrans.pi` | a family of natural transformations in each coordinate |
| `CategoryTheory.NatIso.pi` | a family of natural isomorphisms in each coordinate |
| `CategoryTheory.Equivalence.pi` | a family of equivalences gives an equivalence of products |
| `CategoryTheory.Pi.equivalenceOfEquiv` | a bijection $e : J \simeq I$ of indices gives $\prod_j C_{e(j)} \simeq \prod_i C_i$ |
| `CategoryTheory.Pi.optionEquivalence` | $\prod_{i : \mathrm{Option}\ J} C_i \simeq C_{\mathrm{none}} \times \prod_j C_{\mathrm{some}\ j}$ |
| `CategoryTheory.Pi.sum` | a family over $I$ and a family over $J$ give a family over $I \sqcup J$ |

The equivalence `CategoryTheory.Pi.eqToEquivalence` comes from an equality $i = j$ of indices: it is the equivalence $C_i \simeq C_j$ given by the transport. It is useful because $C_i$ and $C_j$ are different types when $i$ and $j$ are only propositionally equal.

#### Disjoint unions of families

The *disjoint union* of a family $(C_i)$ has the pairs $(i, X)$ with $X \in C_i$ as objects. There is no morphism from $(i, X)$ to $(j, Y)$ for $i \neq j$, and the morphisms from $(i, X)$ to $(i, Y)$ are those of $C_i$. The instance is `CategoryTheory.Sigma.sigma` on the type `(i : I) × C i`. The morphisms form the inductive family `CategoryTheory.Sigma.SigmaHom`, with the one constructor `CategoryTheory.Sigma.SigmaHom.mk`, so a morphism between two objects with different indices cannot exist.

**Proposition.** Let $D$ be a category and let $F_i : C_i \to D$ be functors. There is a functor $F : \coprod_i C_i \to D$ that restricts to $F_i$ on each $C_i$, and it is unique up to a unique isomorphism.

The inclusion is `CategoryTheory.Sigma.incl i`, which is full and faithful by `CategoryTheory.Sigma.instFullSigmaIncl` and `CategoryTheory.Sigma.instFaithfulSigmaIncl`. The functor $F$ is `CategoryTheory.Sigma.desc`, the restriction is the isomorphism `CategoryTheory.Sigma.inclDesc`, and the uniqueness is `CategoryTheory.Sigma.descUniq`. A natural transformation out of the disjoint union is a family of natural transformations, by `CategoryTheory.Sigma.natTrans`, and `CategoryTheory.Sigma.map` reindexes a disjoint union along a map of indices. So the disjoint union is the coproduct in $\mathbf{Cat}$, up to equivalence.

#### The sum of two categories

The sum $C \sqcup D$ is the disjoint union of a family of two categories, but the library defines it directly on the sum type `C ⊕ D`, because it is used often. The instance is `CategoryTheory.sum`. The inclusions are `CategoryTheory.Sum.inl_` and `CategoryTheory.Sum.inr_`. A morphism from `Sum.inl X` to `Sum.inr Y` does not exist, and `CategoryTheory.hom_inl_inr_false` states this as a function to the false proposition. The principle `CategoryTheory.Sum.homInduction` proves a property of each morphism of $C \sqcup D$ from its two cases.

The functor `CategoryTheory.Functor.sum` sums two functors $C \to E$ and $D \to F$ to a functor $C \sqcup D \to E \sqcup F$, and `CategoryTheory.Functor.sum'` takes two functors $C \to E$ and $D \to E$ to one functor $C \sqcup D \to E$. The functor `CategoryTheory.Sum.swap` exchanges the two parts, and `CategoryTheory.Sum.Swap.equivalence` says that it is an equivalence $C \sqcup D \simeq D \sqcup C$, with `CategoryTheory.Sum.Swap.symmetry` saying that swapping twice is the identity.

**Theorem.** For categories $A$, $A'$ and $B$, a functor $A \sqcup A' \to B$ is the same as a pair of functors $A \to B$ and $A' \to B$:
$$\mathrm{Fun}(A \sqcup A', B) \simeq \mathrm{Fun}(A, B) \times \mathrm{Fun}(A', B).$$

*Proof.* The functor sends $F$ to the pair of its restrictions $F \circ \mathrm{inl}$ and $F \circ \mathrm{inr}$, and a natural transformation to the pair of its whiskerings. The inverse sends a pair $(G, G')$ to the functor `CategoryTheory.Functor.sum'`. Its restrictions are $G$ and $G'$, up to an identity isomorphism, and a functor out of $A \sqcup A'$ is determined by its values on the two parts, because no morphism crosses between them. $\square$

The equivalence is `CategoryTheory.Sum.functorEquiv`, and `CategoryTheory.Sum.functorEquivFunctorCompFstIso` and `CategoryTheory.Sum.functorEquivFunctorCompSndIso` say that its first and second components are the restrictions. The functions `CategoryTheory.Sum.natTransOfWhiskerLeftInlInr` and `CategoryTheory.Sum.natIsoOfWhiskerLeftInlInr` build a natural transformation or isomorphism of functors out of $A \sqcup A'$ from its two restrictions.

**Proposition.** Call a category discrete when each $\mathrm{Hom}(X, Y)$ has at most one element and is empty when $X \ne Y$. If $C$ and $D$ are discrete, then $C \sqcup D$ and $C \times D$ are discrete. For types $J$ and $K$, there are equivalences of categories $\mathrm{Disc}(J \sqcup K) \simeq \mathrm{Disc}(J) \sqcup \mathrm{Disc}(K)$ and $\mathrm{Disc}(J \times K) \simeq \mathrm{Disc}(J) \times \mathrm{Disc}(K)$.

*Proof.* In $C \sqcup D$, there is no morphism between an object of $C$ and an object of $D$, and the other Hom sets are those of $C$ or $D$. In $C \times D$, $\mathrm{Hom}((X, Y), (X', Y')) = \mathrm{Hom}(X, X') \times \mathrm{Hom}(Y, Y')$ has at most one element, and it is empty unless $X = X'$ and $Y = Y'$. For the equivalences, the objects on the two sides correspond, as elements of $J \sqcup K$ or of $J \times K$. Both sides are discrete by the first part, so each Hom set is a point when the objects are equal and empty otherwise. So the identity map on objects is an isomorphism of categories. $\square$

The module `Mathlib.CategoryTheory.Discrete.SumsProducts` compares the discrete categories of Chapter 1 with these constructions. The equivalence `Discrete.sumEquiv` identifies `Discrete (J ⊕ K)` with the sum of `Discrete J` and `Discrete K`, and `Discrete.productEquiv` identifies `Discrete (J × K)` with the product of the two discrete categories. The instances `IsDiscrete.sum` and `IsDiscrete.prod` say that a sum and a product of discrete categories are discrete.

#### Associators and unitors

The product and the sum are associative and unital up to equivalence. The equivalences have the names of the monoidal structures of Chapter 7, because they make $\mathbf{Cat}$ a monoidal category in two ways.

| Lean name | Statement |
|---|---|
| `CategoryTheory.prod.associativity` | $(C \times D) \times E \simeq C \times (D \times E)$ |
| `CategoryTheory.prod.associator` | the functor of this equivalence |
| `CategoryTheory.prod.prodμ` | $(A \times C) \times (D \times E) \simeq (A \times D) \times (C \times E)$ |
| `CategoryTheory.prod.leftUnitorEquivalence` | $\mathbf{1} \times C \simeq C$ |
| `CategoryTheory.prod.rightUnitorEquivalence` | $C \times \mathbf{1} \simeq C$ |
| `CategoryTheory.sum.associativity` | $(C \sqcup D) \sqcup E \simeq C \sqcup (D \sqcup E)$ |
| `CategoryTheory.Sum.associativityFunctorEquivNaturalityFunctorIso` | the associator commutes with `CategoryTheory.Sum.functorEquiv` |

Here $\mathbf{1}$ is `CategoryTheory.Discrete PUnit`, the category with one object and one morphism. The equivalence `CategoryTheory.prod.prodμ` exchanges the middle two factors. It is the structure map of the monoidal structure on $\mathbf{Cat}$ that a later section uses for Day convolution. The isomorphism `CategoryTheory.prod.functorProdToProdFunctorAssociator` says that the identification of a functor into a product with a pair of functors commutes with the associator.

The module `Mathlib.CategoryTheory.Products.Bifunctor` has the first lemmas about a functor $F : C \times D \to E$ of two variables. The lemma `CategoryTheory.Bifunctor.map_id_comp` says that $F$ preserves composites in the second variable when the first is fixed, and `CategoryTheory.Bifunctor.diagonal` says that $F(f, g)$ is the composite of $F(f, \mathrm{id})$ and $F(\mathrm{id}, g)$.

#### The empty category and the one-object category

The category `CategoryTheory.Discrete PEmpty` has no objects. The functor `CategoryTheory.Functor.empty C` is the unique functor from it to $C$, and `CategoryTheory.Functor.uniqueFromEmpty` says that each functor from it is isomorphic to this one. The equivalence `CategoryTheory.equivalenceOfIsEmpty` says that two categories with no objects are equivalent. So the empty category is initial in $\mathbf{Cat}$, and it is the unit of the sum.

The category `CategoryTheory.Discrete PUnit` has one object. The functor `CategoryTheory.Functor.star C` is the unique functor to it, and `CategoryTheory.Functor.punitExt` says that two functors to it are isomorphic. The functor `CategoryTheory.Functor.fromPUnit X` picks the object $X$, and the equivalence `CategoryTheory.Functor.equiv` says that a functor from the one-object category to $C$ is the same as an object of $C$.

**Proposition.** A category $C$ is equivalent to the one-object category if and only if $C$ is nonempty and each hom set of $C$ has exactly one element.

*Proof.* An equivalence preserves the hom sets up to bijection, so the condition is necessary. Conversely, pick an object $X$. The functor from the one-object category that picks $X$ is fully faithful, because each hom set is a point, and it is essentially surjective, because the unique morphisms $X \to Y$ and $Y \to X$ are inverse isomorphisms. By Chapter 2 it is an equivalence. $\square$

The statement is `CategoryTheory.equiv_punit_iff_unique`.

#### Common errors

1. A morphism of `(i : I) → C i` is a function, and its component is `f i`. The notation looks like the application of a morphism to an element, but it is not one. A lemma about the evaluation of a morphism of a concrete category does not apply.
2. The sum `C ⊕ D` of two categories and the disjoint union of the family `Bool → Cat` are two different types. The equivalence between them is not in this module, so choose one form and keep to it.
3. The associators are equivalences, not equalities. The category $(C \times D) \times E$ is a different type from $C \times (D \times E)$, and a proof must move along `CategoryTheory.prod.associativity`.

### Exercises

1. (A) Prove that the projection `CategoryTheory.Pi.eval C i` preserves isomorphisms.
2. (A) Show that the sum of two discrete categories is discrete.
3. (B) Prove that the functor category $\mathrm{Fun}(\coprod_i C_i, D)$ is equivalent to $\prod_i \mathrm{Fun}(C_i, D)$.
4. (B) Show that a category is a disjoint union of the full subcategories on its connected components.
5. (B) Prove that $C \times \mathbf{1} \simeq C$ directly, without the library, and compare with `CategoryTheory.prod.rightUnitorEquivalence`.
6. (C) Show that $\mathbf{Cat}$ with the product and the one-object category satisfies the pentagon axiom, with the associator `CategoryTheory.prod.associativity`, up to a natural isomorphism.

### Reference

<?reference?>
