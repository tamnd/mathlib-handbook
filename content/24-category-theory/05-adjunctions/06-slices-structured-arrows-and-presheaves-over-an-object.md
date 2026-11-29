---
title: Slices, structured arrows and presheaves over an object
kind: api
modules:
  - Mathlib.CategoryTheory.Comma.Over.Pullback
  - Mathlib.CategoryTheory.Comma.Over.StrictInitial
  - Mathlib.CategoryTheory.Comma.Over.OverClass
  - Mathlib.CategoryTheory.Comma.LocallySmall
  - Mathlib.CategoryTheory.Comma.StructuredArrow.Small
  - Mathlib.CategoryTheory.Comma.StructuredArrow.CommaMap
  - Mathlib.CategoryTheory.Comma.StructuredArrow.Functor
  - Mathlib.CategoryTheory.Comma.Final
  - Mathlib.CategoryTheory.Comma.StructuredArrow.Final
  - Mathlib.CategoryTheory.Comma.Presheaf.Basic
  - Mathlib.CategoryTheory.Comma.Presheaf.Colimit
  - Mathlib.CategoryTheory.Discrete.StructuredArrow
explains:
  E2: [CategoryTheory.Over.pullback, CategoryTheory.Over.mapPullbackAdj, CategoryTheory.Over.star, CategoryTheory.Over.forgetAdjStar, CategoryTheory.overEquivOfIsInitial, CategoryTheory.OverClass, CategoryTheory.HomIsOver, CategoryTheory.Comma.final_fst, CategoryTheory.CostructuredArrow.grothendieckPrecompFunctorEquivalence, CategoryTheory.overEquivPresheafCostructuredArrow, CategoryTheory.CostructuredArrow.toOverCompOverEquivPresheafCostructuredArrow]
  E1: auto
lower:
  CategoryTheory.HomIsOver: "the class form of a morphism of Over S, the commuting triangle with the structure morphisms of OverClass"
  CategoryTheory.OverClass: "the class form of an object of Over S, meant for algebraic geometry, with OverClass.asOver to the bundled form"
  CategoryTheory.Over.forgetAdjStar: "the case of Over.mapPullbackAdj for the map to a terminal object"
  CategoryTheory.Over.mapPullbackAdj: "base change in slices, a direct consequence of the universal property of pullbacks"
  CategoryTheory.CostructuredArrow.toOverCompOverEquivPresheafCostructuredArrow: "the second claim of overEquivPresheafCostructuredArrow, its compatibility with the Yoneda embedding"
  CategoryTheory.overEquivPresheafCostructuredArrow: "the equivalence between presheaves over A and presheaves on the category of elements, a construction of the Yoneda lemma of Chapter 3"
families: []
requires: [V24.C01, V24.C02, V24.C03, V24.C04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Slices, structured arrows and presheaves over an object

### Overview

Section 3 defines the comma category `Comma L R`, the slice `Over X`, the coslice `Under X` and the categories of structured and costructured arrows, and uses them to prove the adjoint functor theorems. This section collects the rest of the library on these categories. Its first part is about the slice categories as a setting for geometry: base change along a morphism $f : X \to Y$ is a functor $C/Y \to C/X$, and it is right adjoint to composition with $f$. In algebraic geometry an object over a base scheme $S$ is a scheme with a structure map to $S$, and the class `OverClass` lets a type carry such a map as an instance.

The second part is about size and functoriality: comma categories of locally small categories are locally small, a structured arrow category depends functorially on its base object, and a comma category is a Grothendieck construction. The third part gives criteria for finality of the projections of a comma category. The last part proves that the slice of a presheaf category over a presheaf $A$ is again a presheaf category, on the category of elements of $A$.

### The library around it

#### Base change in slice categories

Let $C$ have pullbacks and let $f : X \to Y$. The functor `Over.map f : Over X ⥤ Over Y` composes with $f$: it sends $Z \to X$ to $Z \to X \to Y$. The functor `Over.pullback f : Over Y ⥤ Over X` sends $W \to Y$ to the projection $X \times_Y W \to X$. The lemmas `Over.pullback_obj_left` and `Over.pullback_obj_hom` compute it.

**Proposition.** `Over.map f` is left adjoint to `Over.pullback f`.

*Proof.* Let $a : Z \to X$ and $b : W \to Y$. A map $\operatorname{map}_f(a) \to b$ in $C/Y$ is a map $h : Z \to W$ with $h b = a f$ in diagram order. By the universal property of the pullback, such maps $h$ correspond to maps $Z \to X \times_Y W$ whose first component is $a$, that is to maps $a \to \operatorname{pullback}_f(b)$ in $C/X$. The correspondence is natural in $a$ and $b$. $\square$

The adjunction is `Over.mapPullbackAdj f`, and the instances `Over.instIsRightAdjointPullback` and `Over.faithful_pullback` record that `Over.pullback f` is a faithful right adjoint. Base change is functorial up to isomorphism: `Over.pullbackId` identifies the base change along an identity with the identity functor, and `Over.pullbackComp f g` identifies the base change along $f \gg g$ with the composite of the base changes. These isomorphisms come from the uniqueness of right adjoints, since `Over.map` is strictly functorial.

**Proposition.** Let $C$ have binary products. The forgetful functor $C/X \to C$ is left adjoint to the functor $C \to C/X$ that sends $Z$ to the projection $X \times Z \to X$.

*Proof.* A map from $a : W \to X$ to the projection $X \times Z \to X$ in $C/X$ is a map $W \to X \times Z$ with first component $a$, so it is the same as a map $W \to Z$ in $C$. This bijection is natural in $a$ and $Z$. $\square$

The functor is `Over.star X : C ⥤ Over X`, and `Over.forgetAdjStar X` is the adjunction `Over.forget X ⊣ Over.star X`. It is the case of `Over.mapPullbackAdj` for the map from $X$ to a terminal object, and `Over.forgetMapTerminal` and `Over.starPullbackIsoStar` express this. An adjunction $F \dashv G$ gives an adjunction between slices: `Over.postAdjunctionLeft` says that `Over.post F` is left adjoint to `Over.post G` followed by base change along the unit. The dual names for coslices are `Under.pushout`, `Under.mapPushoutAdj`, `Under.costar` and `Under.costarAdjForget`.

The module `Mathlib.CategoryTheory.Comma.Over.StrictInitial` treats a category with strict initial objects, such as the category of types or of topological spaces: each map into an initial object is an isomorphism. In such a category, the slice over an initial object $\varnothing$ has one object up to isomorphism, and `overEquivOfIsInitial` is the equivalence of `Over ∅` with the category with one object and one morphism. The dual `underEquivOfIsTerminal` needs strict terminal objects. The variants `MorphismProperty.overEquivOfIsInitial` and `MorphismProperty.underEquivOfIsTerminal` do the same for the subcategories of slices cut out by classes of morphisms.

#### Objects over a base as a class

**Definition (Object over a base, as a class).** An object $X$ over $S$ is an object with a chosen morphism $X \to S$, and a morphism $f : X \to Y$ of objects over $S$ is *over $S$* when it commutes with the two chosen morphisms. As classes, these let the library find the morphism to $S$ by type class search, as in algebraic geometry.

The class `OverClass X S` holds a morphism `X ↘ S : X ⟶ S`, the *structure morphism*, written with the notation `↘` and the function `over`. The class `HomIsOver f S` says that a morphism $f : X \to Y$ between objects over $S$ commutes with the structure morphisms: $f \gg (Y \searrow S) = X \searrow S$. The instances `instHomIsOverId` and `instHomIsOverComp` say that identities and composites are over $S$. The class `IsOverTower X Y S` says that the structure morphism $X \to S$ factors through $Y$, which handles towers $X \to Y \to S$ such as a scheme over a field over $\mathbb{Q}$.

This use of classes is like the class `Algebra R A` of ring theory, where a ring homomorphism is a structure on $A$. It is meant for algebraic geometry. For other uses the library asks for the bundled form `Over S`. The functions `OverClass.asOver` and `OverClass.asOverHom` convert from the class to the bundled form, and the instance `OverClass.fromOver` goes back. The class `CanonicallyOverClass` marks a structure morphism that the library should find by type class search, such as the map from a scheme to its base.

#### Size and functoriality

The comma category of locally small categories is locally small: the instances `Comma.locallySmall`, `StructuredArrow.locallySmall`, `CostructuredArrow.locallySmall`, `Over.locallySmall` and `Under.locallySmall` say so. A morphism of structured arrows is a morphism of the source with a property, so it lives in the same universe as the morphisms of the source. The module `Mathlib.CategoryTheory.Comma.StructuredArrow.Small` adds that `StructuredArrow S T` is small and essentially small when the source is small and the target locally small: `StructuredArrow.instSmallOfLocallySmall` and `StructuredArrow.essentiallySmall`.

The module `Mathlib.CategoryTheory.Discrete.StructuredArrow` treats a functor $F : C \to$ `Discrete T` into a discrete category with at most one object. Each object of $C$ then goes to $t$, and there is exactly one morphism from $t$ to its image, so `Discrete.structuredArrowEquivalenceOfUnique F t` is an equivalence `StructuredArrow ⟨t⟩ F ≌ C`, and `Discrete.costructuredArrowEquivalenceOfUnique F t` is the dual for costructured arrows. The hypothesis `[Subsingleton T]` is needed, because a morphism of a discrete category is an equality of its objects.

The category `CostructuredArrow L d` of objects $c$ with a map $L c \to d$ depends on $d$: a map $d \to d'$ induces a functor by composition. This gives a functor `CostructuredArrow.functor L : D ⥤ Cat`, and dually `StructuredArrow.functor T : Dᵒᵖ ⥤ Cat`. The functoriality is strict, so the target is the category `Cat` of Chapter 2 and not a bicategory.

**Proposition.** Let $L : C \to D$ and $R : E \to D$. The Grothendieck construction of the functor $e \mapsto L \downarrow R(e)$ is equivalent to the comma category $L \downarrow R$.

*Proof sketch.* An object of the Grothendieck construction is a pair of an object $e$ of $E$ and an object of the fiber $L \downarrow R(e)$, that is an object $c$ and a map $L c \to R e$. This is an object of `Comma L R`. A morphism is a map $e \to e'$ with a map of the fibers, and this unfolds to a commutative square, a morphism of the comma category. $\square$

The equivalence is `CostructuredArrow.grothendieckPrecompFunctorEquivalence L R`, with the functors `CostructuredArrow.grothendieckPrecompFunctorToComma` and `CostructuredArrow.commaToGrothendieckPrecompFunctor`. The Grothendieck construction of a functor to `Cat` is `Grothendieck`, described in Chapter 12, Section 2, and Chapter 10, Section 8 has its version for pseudofunctors. A related result, `StructuredArrow.commaMapEquivalence`, describes the structured arrow category of a functor `Comma.map α β` between comma categories as a comma category of structured arrow categories.

#### Finality of the projections

A functor $R : B \to T$ is *final* when, for each object $t$, the category of structured arrows $t \downarrow R$ is nonempty and connected. Final functors do not change colimits, so the results below compute colimits over comma categories.

| Lean name | Statement |
|---|---|
| `Comma.final_fst` | if $R$ is final, the projection $L \downarrow R \to A$ is final |
| `Comma.initial_snd` | if $L$ is initial, the projection $L \downarrow R \to B$ is initial |
| `Comma.isConnected_comma_of_final` | if $R$ is final and $A$ is connected, the comma category is connected |
| `Comma.isFiltered_of_final` | if $A$ and $B$ are filtered and $R$ is final, the comma category is filtered |
| `Comma.final_snd` | under the same hypotheses, the projection to $B$ is final |
| `Comma.map_final` | a map of comma categories along final functors is final, for $B$ filtered |
| `Functor.final_of_final_costructuredArrowToOver` | a criterion for finality of $L$ through the slices over the values of a final functor |

The first line has a short proof. For $a$ in $A$, the category of structured arrows from $a$ to the projection is equivalent to the category $L a \downarrow R$, and this category is connected because $R$ is final. The lemma `Comma.final_fst_of_isConnected_structuredArrow` states this step.

#### Presheaves over a presheaf

Let $A : C^{\mathrm{op}} \to \mathrm{Set}$ be a presheaf, and let $\int A$ be the category `CostructuredArrow yoneda A` of pairs of an object $X$ and a map $y X \to A$, which is the category of elements of $A$ by the Yoneda lemma.

**Theorem.** There is an equivalence of categories
$$\mathrm{PSh}(C)/A \simeq \mathrm{PSh}\Big(\int A\Big).$$
Under it, the inclusion $\int A \to \mathrm{PSh}(C)/A$ corresponds to the Yoneda embedding of $\int A$.

*Proof sketch.* In one direction, a presheaf $\eta : F \to A$ over $A$ gives the presheaf on $\int A$ that sends $(X, s)$ to the set of $u \in F(X)$ with $\eta(u) = s$. In the other direction, a presheaf $G$ on $\int A$ gives the presheaf $X \mapsto \coprod_{s \in A(X)} G(X, s)$, with the map to $A$ that takes the index $s$. The two constructions are inverse up to natural isomorphism. For the second claim, the first construction sends $s : y X \to A$ to the presheaf $(X', s') \mapsto \{u : X' \to X : s \circ y(u) = s'\}$, which is $\operatorname{Hom}((X', s'), (X, s))$ in $\int A$, the presheaf represented by $(X, s)$. $\square$

The equivalence is `overEquivPresheafCostructuredArrow A`. The auxiliary namespace `OverPresheafAux` holds the two constructions: `OverPresheafAux.restrictedYoneda` and `OverPresheafAux.costructuredArrowPresheafToOver`, with the dependent pairs `OverPresheafAux.YonedaCollection` for the coproduct. The compatibility with the Yoneda embedding is `CostructuredArrow.toOverCompOverEquivPresheafCostructuredArrow`. The module `Mathlib.CategoryTheory.Comma.Presheaf.Colimit` has one declaration, `CostructuredArrow.toOverCompYonedaColimit`, which says that the relative Yoneda functor `CostructuredArrow.toOver yoneda A` turns the colimit of a diagram $F$ in `Over A` into the colimit of the presheaves that $F$ represents.

#### Common errors

1. `Over.pullback f` needs `HasPullbacks` or at least the pullbacks along $f$, and it goes in the opposite direction to $f$: for `f : X ⟶ Y` it is a functor `Over Y ⥤ Over X`. Its left adjoint is `Over.map f`, not `Over.post`.
2. `OverClass` is a class, so two structure morphisms $X \to S$ cannot both be instances. Use the bundled `Over S` when an object has several maps to $S$ in the same proof.
3. `StructuredArrow.functor` has the domain `Dᵒᵖ`, since a map $d \to d'$ gives a functor from $d' \downarrow T$ to $d \downarrow T$, by precomposition.

### Exercises

1. (A) In the category of sets, compute `Over.pullback f` for the inclusion $f$ of a subset $X \subseteq Y$, and show that it restricts a family over $Y$ to $X$.
2. (A) Use `Over.forgetAdjStar` to show that `Over.forget X` preserves colimits, and explain why it does not preserve products in general.
3. (B) Show that the category of sets has strict initial objects, and use `overEquivOfIsInitial` to describe the slice over the empty set.
4. (B) Show that the uniqueness of right adjoints gives the isomorphism `Over.pullbackComp f g` from the equality `Over.map (f ≫ g) = Over.map f ⋙ Over.map g` up to isomorphism.
5. (B) For $C$ the category with one object and $A$ the presheaf given by a set $S$, show that $\int A$ is the discrete category on $S$, and check `overEquivPresheafCostructuredArrow` directly: sets over $S$ are families of sets indexed by $S$.
6. (C) Prove `Comma.isConnected_comma_of_final`: if $R$ is final and $A$ is connected, then $L \downarrow R$ is connected.

### Reference

<?reference?>
