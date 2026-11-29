---
title: Presheaves as colimits and ind-objects
kind: api
modules:
  - Mathlib.CategoryTheory.Limits.Presheaf
  - Mathlib.CategoryTheory.Limits.Preserves.Presheaf
  - Mathlib.CategoryTheory.Limits.IndYoneda
  - Mathlib.CategoryTheory.Limits.Presentation
  - Mathlib.CategoryTheory.Limits.Indization.IndObject
  - Mathlib.CategoryTheory.Limits.Indization.Category
  - Mathlib.CategoryTheory.Limits.Indization.Equalizers
  - Mathlib.CategoryTheory.Limits.Indization.FilteredColimits
  - Mathlib.CategoryTheory.Limits.Indization.LocallySmall
  - Mathlib.CategoryTheory.Limits.Indization.ParallelPair
  - Mathlib.CategoryTheory.Limits.Indization.Products
explains:
  E2: [CategoryTheory.denseAtYoneda, CategoryTheory.Functor.Elements.isColimitYonedaCocone, CategoryTheory.Presheaf.restrictedULiftYonedaAdjunction, CategoryTheory.Presheaf.isLeftKanExtension_along_uliftYoneda_iff, CategoryTheory.Limits.colimitHomIsoLimitYoneda, CategoryTheory.Limits.ColimitPresentation, CategoryTheory.Limits.IsIndObject, CategoryTheory.Limits.isIndObject_iff, CategoryTheory.Ind, CategoryTheory.Ind.yoneda, CategoryTheory.Limits.isIndObject_iff_preservesFiniteLimits, CategoryTheory.Limits.colimitCoyonedaHomIsoLimit, CategoryTheory.Limits.colimitCoyonedaHomIsoLimit', CategoryTheory.Limits.LimitPresentation]
  E1: auto
lower:
  CategoryTheory.Limits.colimitCoyonedaHomIsoLimit: "the composite of CategoryTheory.Limits.colimitHomIsoLimitYoneda with CategoryTheory.coyonedaLemma at each index"
  CategoryTheory.Limits.colimitCoyonedaHomIsoLimit': "the variant of CategoryTheory.Limits.colimitCoyonedaHomIsoLimit for a covariant diagram"
  CategoryTheory.Limits.ColimitPresentation: "a structure that only bundles a diagram with a colimit cocone and its CategoryTheory.Limits.IsColimit; the facts about such data are the lemmas on CategoryTheory.Limits.IsColimit"
  CategoryTheory.Limits.LimitPresentation: "the dual of CategoryTheory.Limits.ColimitPresentation, it records the data of a limit cone of CategoryTheory.Limits.IsLimit"
families: []
requires: [V24.C03, V24.C04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Presheaves as colimits and ind-objects

### Overview

Each presheaf on a category $C$ is a colimit of representable presheaves. The diagram is the category of elements of the presheaf, or equivalently the category of maps from representables into it. This fact is the density of the Yoneda embedding. It has two main uses. First, a functor from $C$ to a cocomplete category extends uniquely to a functor on presheaves that preserves colimits, and this extension is a left adjoint. Second, the presheaves that are *filtered* colimits of representables form the category of ind-objects $\mathrm{Ind}(C)$, the free completion of $C$ under filtered colimits.

This section explains the density theorem and the extension along the Yoneda embedding, the isomorphisms that turn maps out of a colimit into a limit of sets, the structures `ColimitPresentation` and `LimitPresentation`, the class `IsIndObject` with its criteria, and the category `Ind C` with its limits and colimits.

### The library around it

#### Each presheaf is a colimit of representables

Let $P : C^{\mathrm{op}} \to$ `Type`. The category `CostructuredArrow yoneda P` has as objects the pairs of an object $X$ and a map $\mathrm{Hom}(-, X) \to P$, that is, an element of $P(X)$ by the Yoneda lemma. The projection to $C$ followed by the Yoneda embedding is a diagram of representables over $P$, and the given maps form a cocone with point $P$.

**Theorem.** This cocone is a colimit. So $P$ is a colimit of representable presheaves.

*Proof sketch.* Let $s$ be a cocone with point $Q$. An element $x \in P(X)$ is an object of the index category, so $s$ gives a map $\mathrm{Hom}(-, X) \to Q$, that is, an element of $Q(X)$. This defines $P \to Q$ at $X$. The cocone condition for the maps $X' \to X$ gives naturality. Each map out of $P$ that is compatible with $s$ must take these values, by the Yoneda lemma, so the map is unique. $\square$

In Lean the theorem says that the Yoneda embedding is dense at $P$. The property `Functor.DenseAt`, a form of a pointwise left Kan extension at $P$, states that the canonical cocone over `CostructuredArrow yoneda P` is a colimit, and `denseAtYoneda P : yoneda.DenseAt P` is the theorem. The form `denseAtUliftYoneda` uses the `uliftYoneda` embedding for presheaves in a larger universe, and the instance `(yoneda (C := C)).IsDense` collects the statement for all $P$. The same result with the opposite of the category of elements `P.Elements` as index category is `Functor.Elements.isColimitYonedaCocone P`, with the cocone `Functor.Elements.yonedaCocone P`. The older names `Presheaf.isColimitTautologicalCocone` and `Presheaf.colimitOfRepresentable` are deprecated.

#### Extension along the Yoneda embedding

Let $A : C \to E$, where $E$ has enough colimits. Let $L$ be a functor from presheaves on $C$ to $E$ with a map $\alpha : A \to$ `uliftYoneda ⋙ L` that makes $L$ a left Kan extension of $A$ along `uliftYoneda`. Then $L$ sends a presheaf $P$ to the colimit of $A$ over the elements of $P$. The module `Mathlib.CategoryTheory.Functor.KanExtension.RestrictedYoneda` proves the main properties of $L$:

| Lean name | Statement |
|---|---|
| `Presheaf.restrictedULiftYonedaAdjunction` | $L$ is left adjoint to `Presheaf.restrictedULiftYoneda A`, which sends $e$ to $\mathrm{Hom}(A(-), e)$ |
| `Presheaf.isLeftKanExtension_along_uliftYoneda_iff` | $L$ is a left Kan extension along `uliftYoneda` if and only if $\alpha$ is an isomorphism and $L$ preserves colimits |
| `Presheaf.isLeftKanExtension_along_uliftYoneda_of_preservesColimits` | a functor that preserves colimits is the left Kan extension of its restriction |
| `Presheaf.preservesColimitsOfSize_leftKanExtension` | the left Kan extension preserves colimits |
| `Presheaf.restrictedShrinkYonedaAdjunction` | the same adjunction for `shrinkYoneda`, for a locally small $C$ |

The second line gives the uniqueness of the extension: two functors that preserve colimits and restrict to $A$ are both left Kan extensions of $A$, so they are isomorphic. The module `Mathlib.CategoryTheory.Limits.Presheaf` has the older forms of these results, and all its names are deprecated.

The extension is often called the *nerve and realization* adjunction. For example, with $C$ the simplex category and $A$ the standard simplices in topological spaces, $L$ is the geometric realization of simplicial sets.

#### Maps out of a colimit

A map out of a colimit is a compatible family of maps out of the pieces. The module `Mathlib.CategoryTheory.Limits.IndYoneda` states this as isomorphisms of types. For $F : I \to C$ with a colimit and an object $A$, the isomorphism `colimitHomIsoLimitYoneda F A` identifies $\mathrm{Hom}(\mathrm{colim}\, F, A)$ with the limit of the sets $\mathrm{Hom}(F(i), A)$. The lemmas `colimitHomIsoLimitYoneda_hom_comp_π` and `colimitHomIsoLimitYoneda_inv_comp_π` compute it on the projections. The isomorphism `colimitYonedaHomIsoLimit` does the same for the colimit of the representables $\mathrm{Hom}(-, F(i))$ in presheaves.

**Proposition (Maps out of a colimit of corepresentables).** Let $D : I^{\mathrm{op}} \to C$ be a diagram and $G : C \to \mathrm{Type}$ a functor. Then the maps from $\mathrm{colim}_i\, \mathrm{Hom}(D(i), -)$ to $G$ are in bijection with the elements of $\lim_i G(D(i))$.

*Proof.* By `colimitHomIsoLimitYoneda`, a map out of the colimit is the same as an element of $\lim_i \mathrm{Hom}(\mathrm{Hom}(D(i), -), G)$. By the Yoneda lemma for corepresentables, `coyonedaLemma`, the set $\mathrm{Hom}(\mathrm{Hom}(D(i), -), G)$ is in bijection with $G(D(i))$, naturally in $i$. So the two limits are isomorphic. $\square$

The Lean form is `colimitCoyonedaHomIsoLimit D G`, and `colimitCoyonedaHomIsoLimit'` is the form for a diagram $D : I \to C$ with the colimit over $I^{\mathrm{op}}$. An object of the form $\mathrm{colim}_i\, \mathrm{Hom}(D(i), -)$ is a pro-object, and the proposition is the Yoneda lemma for pro-objects. The forms with `Op`, `LeftOp`, `RightOp` and `Unop` in the name handle the variants for $F$ on $I^{\mathrm{op}}$. The equivalence `colimitYonedaHomEquiv` in `Mathlib.CategoryTheory.Limits.Indization.LocallySmall` is the version for maps into an arbitrary presheaf.

#### Colimit presentations

**Definition (Colimit presentation).** Let $J$ be a category and $X$ an object of $C$. A *colimit presentation* of $X$ of shape $J$ is a diagram $D : J \to C$ together with a colimit cocone of $D$ with point $X$. Dually, a *limit presentation* of $X$ is a diagram together with a limit cone with point $X$.

A `ColimitPresentation J X` has the diagram `ColimitPresentation.diag : J ⥤ C` and the colimit property in the field `ColimitPresentation.isColimit`. It records how $X$ is built, not only that a colimit exists. The structure is data. The constructions are:

1. `ColimitPresentation.self X`, the trivial presentation over a category with one object.
2. `ColimitPresentation.ofIso`, which moves a presentation along an isomorphism $X \cong Y$.
3. `ColimitPresentation.changeDiag`, which replaces the diagram by an isomorphic one.
4. `ColimitPresentation.map`, which pushes a presentation along a functor that preserves colimits of shape $J$.
5. `ColimitPresentation.reindex`, which restricts along a final functor $J' \to J$, with the results of Section 11.

The dual structure is `LimitPresentation J X`, with the same constructions. Its `LimitPresentation.reindex` asks for an initial functor in place of a final one.

#### Ind-objects

A presheaf $A$ on $C$ is an *ind-object* if it is the colimit of a small filtered diagram of representables. The structure `IndObjectPresentation A` gives a small filtered category `IndObjectPresentation.I`, a diagram `IndObjectPresentation.F` into $C$, and a colimit cocone of its composite with the Yoneda embedding. The class `IsIndObject A` says that a presentation exists. A representable presheaf is an ind-object, `isIndObject_yoneda`, with the trivial presentation `IndObjectPresentation.yoneda X`. A colimit cocone of a filtered diagram of representables gives a presentation, `IndObjectPresentation.ofCocone`.

**Theorem.** A presheaf $A$ is an ind-object if and only if the category `CostructuredArrow yoneda A` is filtered and finally small.

*Proof sketch.* If $A$ is the colimit of $F \circ y$ with $F : I \to C$ and $I$ filtered, then the induced functor from $I$ to `CostructuredArrow yoneda A` is final, so this category is finally small. A finite diagram in it has a cocone because $I$ is filtered and each element of a filtered colimit comes from one stage. For the converse, the tautological cocone of the density theorem is a colimit over `CostructuredArrow yoneda A`. Restrict it along a final functor from a small filtered category. $\square$

The Lean statement is `isIndObject_iff`, with `isIndObject_of_isFiltered_of_finallySmall` and `IsIndObject.finallySmall` for the two directions. When $C$ is small and has finite colimits, there is a simpler test: a presheaf is an ind-object if and only if it preserves finite limits, `isIndObject_iff_preservesFiniteLimits`. The module `Mathlib.CategoryTheory.Limits.Preserves.Presheaf` gives the key step, `isFiltered_costructuredArrow_yoneda_iff_nonempty_preservesFiniteLimits`.

Ind-objects are closed under several constructions:

| Lean name | Statement |
|---|---|
| `isIndObject_colimit` | a small filtered colimit of ind-objects is an ind-object |
| `isIndObject_limit_comp_yoneda` | the presheaf represented by a limit in $C$ is an ind-object |
| `isIndObject_pi` | a product of ind-objects is an ind-object, if the products of representables are |
| `isIndObject_limit_of_discrete` | the form for a discrete diagram |
| `isIndObject_limit_comp_yoneda_comp_colim` | the step for equalizers |
| `IsIndObject.map` | the class passes along an isomorphism of presheaves |

For equalizers, the key fact is that a parallel pair of maps between ind-objects has a presentation over one filtered category, `nonempty_indParallelPairPresentation`. The structure `IndParallelPairPresentation f g` gives two diagrams on the same filtered category and a pair of maps between them whose colimits are $f$ and $g$.

#### The category of ind-objects

The category `Ind C` is the full subcategory of ind-objects, with a universe shift that makes it locally small. The equivalence `Ind.equivalence C` compares it with the full subcategory of presheaves, and the instance `instLocallySmallFullSubcategoryFunctorOppositeTypeIsIndObject` makes the full subcategory locally small. The functor `Ind.inclusion C` to presheaves is fully faithful, `Ind.inclusion.fullyFaithful`. The embedding `Ind.yoneda : C ⥤ Ind C` is fully faithful, `Ind.yoneda.fullyFaithful`, and `Ind.yonedaCompInclusion` says that its composite with the inclusion is the Yoneda embedding. The functor `Ind.lim I` sends a filtered diagram $I \to C$ to its colimit in `Ind C`.

The category `Ind C` has filtered colimits, `instHasFilteredColimitsInd`, and the inclusion creates them. It has all colimits when $C$ has finite colimits, `instHasColimitsIndOfHasFiniteColimits`. It has finite limits when $C$ has finite limits, `instHasFiniteLimitsInd`, and all limits when $C$ has all limits, `instHasLimitsInd`. The embedding `Ind.yoneda` preserves limits and finite colimits. For a small category $C$ with finite colimits, the test of the last subsection gives an equivalence `Ind.leftExactFunctorEquivalence C` of `Ind C` with the left exact functors $C^{\mathrm{op}} \to$ `Type`. Each map in `Ind C` is isomorphic, as an arrow, to the colimit of a map of filtered diagrams over one index category, `Ind.exists_nonempty_arrow_mk_iso_ind_lim`.

#### Common errors

1. `denseAtYoneda P` uses the index category `CostructuredArrow yoneda P`, and `Functor.Elements.isColimitYonedaCocone P` uses the opposite of `P.Elements`. The two diagrams are equivalent, but a proof must use the one in the statement.
2. `IsIndObject A` is a proposition. To compute with the diagram, use `IsIndObject.presentation`, which chooses an `IndObjectPresentation A`.
3. `isIndObject_iff_preservesFiniteLimits` needs $C$ small with finite colimits and presheaves in the same universe as $C$. For a large $C$ use `isIndObject_iff`.

### Exercises

1. (A) Show that a representable presheaf is an ind-object, and give its presentation.
2. (A) Compute the category `CostructuredArrow yoneda P` for the terminal presheaf $P$ on $C$, and check that it is equivalent to $C$.
3. (B) Prove that the extension of $A : C \to E$ along the Yoneda embedding is unique among functors that preserve colimits.
4. (B) Show that $\mathrm{Hom}(\mathrm{colim}\, F, A)$ is the limit of the sets $\mathrm{Hom}(F(i), A)$, directly from the universal property of the colimit.
5. (B) For a field $k$ and $C$ the category of finite-dimensional vector spaces, show that each vector space gives an ind-object of $C$.
6. (C) Prove that a presheaf on a small category with finite colimits is an ind-object if it preserves finite limits.

### Reference

<?reference?>
