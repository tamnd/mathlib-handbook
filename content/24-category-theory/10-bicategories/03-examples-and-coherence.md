---
title: Examples of bicategories and coherence
kind: api
modules:
  - Mathlib.CategoryTheory.Bicategory.InducedBicategory
  - Mathlib.CategoryTheory.Bicategory.CatEnriched
  - Mathlib.CategoryTheory.Bicategory.Span.Basic
  - Mathlib.CategoryTheory.Bicategory.RetractArrow
  - Mathlib.CategoryTheory.Bicategory.Free
  - Mathlib.CategoryTheory.Bicategory.Coherence
explains:
  E2: [CategoryTheory.Bicategory.InducedBicategory, CategoryTheory.CatEnriched, CategoryTheory.CatEnrichedOrdinary, CategoryTheory.Span, CategoryTheory.Span.SpanBicat, CategoryTheory.Bicategory.RetractArrow₁.equivalence, CategoryTheory.FreeBicategory, CategoryTheory.FreeBicategory.lift, CategoryTheory.FreeBicategory.normalizeEquiv, CategoryTheory.FreeBicategory.locally_thin]
  E1: auto
lower:
  CategoryTheory.FreeBicategory.locally_thin: "the bicategory form of the coherence theorem FreeMonoidalCategory.subsingleton_hom of Chapter 7, with the same normalization proof through FreeBicategory.normalizeEquiv"
families: []
requires: [V24.C01, V24.C04, V24.C07]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Examples of bicategories and coherence

### Overview

Section 2 gives the definition of a bicategory and the examples that come from categories and monoidal categories. This section gives four more constructions of bicategories: the full sub-bicategory on a family of objects, the strict bicategory of a category enriched in `Cat`, the bicategory of spans in a category with pullbacks, and the free bicategory on a quiver. It also gives the retracts of 1-morphisms.

The free bicategory gives the coherence theorem. In a bicategory, each diagram of 2-morphisms made only of associators, unitors, their inverses and whiskerings of these commutes. Mathlib states this as a property of the free bicategory: between two 1-morphisms of the free bicategory there is at most one 2-morphism. The tactics `bicategory_coherence` and `bicategory` use the same idea to prove equalities of 2-morphisms.

### The library around it

#### Induced bicategories

Let $C$ be a bicategory and $F : B \to C$ a function from a type $B$. The bicategory `Bicategory.InducedBicategory C F` has the elements of $B$ as objects, and the 1-morphisms and 2-morphisms from $X$ to $Y$ are those of $C$ from $F(X)$ to $F(Y)$. This is the bicategory form of `InducedCategory` of Chapter 1. A 1-morphism is a structure `Bicategory.InducedBicategory.Hom` with a field `hom`, and a 2-morphism is a structure `Bicategory.InducedBicategory.Hom₂` with a field `hom`. The abbreviations `Bicategory.InducedBicategory.mkHom` and `Bicategory.InducedBicategory.mkHom₂` wrap the morphisms of $C$, and `Bicategory.InducedBicategory.isoMk` builds an invertible 2-morphism.

The forgetful map `Bicategory.InducedBicategory.forget` is a strict pseudofunctor to $C$, in the sense of Section 4. The lemmas `Bicategory.InducedBicategory.hom_ext` and `Bicategory.InducedBicategory.hom₂_ext` prove equalities of 1-morphisms and of 2-morphisms from equalities in $C$. The instance `Bicategory.InducedBicategory.instStrict` makes the induced bicategory strict when $C$ is strict.

#### Bicategories from enriched categories

A category enriched in `Cat` (Chapter 7) has a category of morphisms between each two objects, and the composition is a functor. The type alias `CatEnriched C` takes such a $C$ and gives it a bicategory structure, `CatEnriched.instBicategory`. The 1-morphisms are the objects of the categories of morphisms and the 2-morphisms are their morphisms. Composition of 1-morphisms is associative and unital up to equality, since the enriched category axioms are equalities of functors. So `CatEnriched C` is strict, `CatEnriched.instStrict`. The horizontal composite of 2-morphisms is `CatEnriched.hComp`, and the lemmas `CatEnriched.hComp_id` and `CatEnriched.id_hComp` say that whiskering by an identity changes nothing.

A type with `EnrichedOrdinaryCategory Cat C` has a category structure and an enriched structure that agree up to an equivalence `eHomEquiv`. For these, `CatEnrichedOrdinary C` gives a strict bicategory whose underlying category is the given category of $C$. The equivalence `CatEnrichedOrdinary.homEquiv` moves 1-morphisms between the two descriptions, and `CatEnrichedOrdinary.Hom.base` gives the underlying morphism of a 2-morphism.

#### Spans

Let $C$ be a category. A *span* from $c$ to $c'$ is an object $a$ of $C$, the *apex*, with two morphisms $l : a \to c$ and $r : a \to c'$. Mathlib lets the two legs belong to given classes of morphisms: `Span Wₗ Wᵣ c c'` is the type of spans with $l$ in `Wₗ` and $r$ in `Wᵣ`, built by `Span.mk`. A morphism of spans is a morphism of apexes that commutes with both legs, `Span.Hom`, and the spans from $c$ to $c'$ form a category, `Span.instCategory`.

The composite of a span from $c$ to $c'$ and a span from $c'$ to $c''$ has the pullback of the two inner legs as apex:
$$c \xleftarrow{l_1} a_1 \xrightarrow{r_1} c' \xleftarrow{l_2} a_2 \xrightarrow{r_2} c'' \quad\leadsto\quad c \leftarrow a_1 \times_{c'} a_2 \rightarrow c''.$$
This is `Span.comp`, with `Span.id c` the span with identity legs. For the composite to be a span of the same type, `Wₗ` and `Wᵣ` must contain the identities, be stable under composition, and be stable under base change against each other, and the pullbacks must exist. With these conditions, `Span.SpanBicat C Wₗ Wᵣ` is a bicategory, `Span.SpanBicat.instBicategory`. When `Wₗ` and `Wᵣ` are all morphisms, this is the usual bicategory of spans of a category with pullbacks.

**Proposition.** Composition of spans is associative up to a unique isomorphism of spans.

*Proof.* Both $(a_1 \times_{c'} a_2) \times_{c''} a_3$ and $a_1 \times_{c'} (a_2 \times_{c''} a_3)$ are limits of the same diagram $a_1 \to c' \leftarrow a_2 \to c'' \leftarrow a_3$, by the pasting lemma for pullbacks of Chapter 4. Two limits of the same diagram are isomorphic by a unique isomorphism that commutes with the projections, and the projections to $a_1$ and $a_3$ give the legs. $\square$

The composite uses an arbitrary choice of pullback. So Mathlib gives an interface that does not depend on this choice: the two projections `Span.SpanBicat.πₗ` and `Span.SpanBicat.πᵣ` from the apex of a composite, the square `Span.SpanBicat.comp_comm`, the proof `Span.SpanBicat.isLimitCompPullbackCone` that this square is a pullback, and the map `Span.SpanBicat.compLift` into the apex of a composite. The associator `Span.SpanBicat.associator` and the unitors are built with this interface, and the lemmas such as `Span.SpanBicat.associator_hom_hom_πₗ` describe them by their projections. Each 2-morphism of spans that is an isomorphism has an invertible map of apexes, `Span.SpanBicat.instIsIsoHomOfHom`.

#### Retracts of 1-morphisms

In a bicategory, a 1-morphism $f' : X' \to Y'$ is a *retract* of $f : X \to Y$ when there are 1-morphisms $i_1 : X' \to X$, $r_1 : X \to X'$, $i_2 : Y' \to Y$ and $r_2 : Y \to Y'$ with invertible 2-morphisms $i_1 \gg r_1 \cong 1$, $i_2 \gg r_2 \cong 1$, $f' \gg i_2 \cong i_1 \gg f$ and $f \gg r_2 \cong r_1 \gg f'$, and a compatibility condition. This is `Bicategory.RetractArrow₁ f' f`. A retract in a category gives a retract in its locally discrete bicategory, `RetractArrow.toLoc`, and a pseudofunctor keeps retracts, `Bicategory.RetractArrow₁.map`.

**Proposition.** In a bicategory, a retract of an equivalence is an equivalence.

*Proof sketch.* Let $g$ be an inverse of $f$ up to invertible 2-morphisms, and let $g' = i_2 \gg g \gg r_1$. Then
$$f' \gg g' = f' \gg i_2 \gg g \gg r_1 \cong i_1 \gg f \gg g \gg r_1 \cong i_1 \gg r_1 \cong 1,$$
and in the same way $g' \gg f' \cong i_2 \gg g \gg f \gg r_2 \cong i_2 \gg r_2 \cong 1$. The compatibility condition of the retract gives the triangle law of an adjoint equivalence. $\square$

This is `Bicategory.RetractArrow₁.equivalence`. The equivalences of a bicategory are the adjoint equivalences `Bicategory.Equivalence` of Section 6, with the notation `X ≌ Y`.

#### The free bicategory and coherence

For a quiver $B$, `FreeBicategory B` has the vertices of $B$ as objects. Its 1-morphisms are the formal composites of arrows and identities, the inductive type `FreeBicategory.Hom`. Its 2-morphisms are the formal expressions `FreeBicategory.Hom₂` built from identities, associators, unitors, their inverses, whiskerings and vertical composites. Two expressions are equal when the relation `FreeBicategory.Rel` relates them, and this relation has a constructor for each axiom of a bicategory, for example `FreeBicategory.Rel.pentagon`. The prefunctor `FreeBicategory.of` includes $B$.

**Proposition.** For a quiver $B$ and a bicategory $C$, each prefunctor from $B$ to $C$ extends to a pseudofunctor from `FreeBicategory B` to $C$.

*Proof sketch.* Send a formal composite of arrows to the composite of their images in $C$, and a formal associator or unitor to the associator or unitor of $C$. Each constructor of `FreeBicategory.Rel` is an axiom of $C$, so the map on 2-morphisms is well defined on the quotient. The composites and identities go to composites and identities on the nose, so the structure isomorphisms of the pseudofunctor are identities. $\square$

This is `FreeBicategory.lift`, with `FreeBicategory.liftHom` and `FreeBicategory.liftHom₂` for the maps on 1-morphisms and 2-morphisms.

**Theorem.** For a quiver $B$ and two 1-morphisms $f, g : a \to b$ of `FreeBicategory B`, there is at most one 2-morphism from $f$ to $g$.

*Proof sketch.* Each 1-morphism has a normal form, the path of arrows that it contains, with the identities and the brackets removed. The map to normal forms is a pseudofunctor `FreeBicategory.normalize` from `FreeBicategory B` to the locally discrete bicategory `LocallyDiscrete (Paths B)`. For each pair of objects, it gives an equivalence of categories between `FreeBicategory.Hom a b` and the discrete category of paths, `FreeBicategory.normalizeEquiv`. A category equivalent to a discrete category has at most one morphism between two objects. $\square$

This is the instance `FreeBicategory.locally_thin`. The pseudofunctor `FreeBicategory.inclusion` goes in the other direction, from paths to the free bicategory. With `FreeBicategory.lift`, the theorem says that in each bicategory, two 2-morphisms built only from structure isomorphisms are equal when they have the same source and target in the free bicategory.

#### Common errors

1. The coherence theorem is about 2-morphisms built from structure isomorphisms. It does not say that two parallel 2-morphisms of a bicategory are equal, and it does not apply to diagrams that contain other 2-morphisms as vertices.
2. The composite of spans uses a chosen pullback, so `(S₁ ≫ S₂).apex` is not equal to a given pullback. Use `Span.SpanBicat.πₗ`, `Span.SpanBicat.πᵣ` and `Span.SpanBicat.compLift` instead of the definition.
3. `CatEnriched C` and `CatEnrichedOrdinary C` are type aliases. An instance on $C$ does not pass to them, and a 1-morphism of `CatEnrichedOrdinary C` is a morphism of the given category of $C$, not of `CatEnriched C`.

### Exercises

1. (A) Show that in `Span.SpanBicat C ⊤ ⊤` the identity span `Span.id c` is a unit for composition up to isomorphism, with the pullback $a \times_c c \cong a$.
2. (A) Describe `Bicategory.InducedBicategory Cat F` for $F$ the function from the type of groups to `Cat` that sends a group to its one-object category.
3. (B) Let $C$ be the category of sets. Show that the 1-morphisms from $c$ to $c'$ in `Span.SpanBicat C ⊤ ⊤` whose legs are jointly injective correspond to relations between $c$ and $c'$, and that composition of these spans followed by the image of the apex is composition of relations.
4. (B) Write two 2-morphisms of `FreeBicategory B` from $((f \gg g) \gg h) \gg i$ to $f \gg (g \gg (h \gg i))$ built from associators and whiskerings, and show that they are equal with the constructor `FreeBicategory.Rel.pentagon`, without the coherence theorem.
5. (B) Use the retract of an equivalence to show that a retract of an isomorphism in a category is an isomorphism.
6. (C) Let $C$ be a category with pullbacks. Show that the span $c \xleftarrow{1} c \xrightarrow{u} c'$ and the span $c' \xleftarrow{u} c \xrightarrow{1} c$ form an adjunction in the bicategory of spans.

### Reference

<?reference?>
