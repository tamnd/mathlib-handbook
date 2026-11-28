---
title: Kan extensions as adjoints and dense functors
kind: api
modules:
  - Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
  - Mathlib.CategoryTheory.Functor.KanExtension.AdjunctionPreserves
  - Mathlib.CategoryTheory.Functor.KanExtension.Dense
  - Mathlib.CategoryTheory.Functor.KanExtension.DenseAt
  - Mathlib.CategoryTheory.Functor.KanExtension.DenseAtCoyoneda
  - Mathlib.CategoryTheory.Functor.KanExtension.DenseAtYoneda
  - Mathlib.CategoryTheory.Functor.KanExtension.DenseIff
  - Mathlib.CategoryTheory.Functor.KanExtension.RestrictedYoneda
  - Mathlib.CategoryTheory.Functor.KanExtension.StrongGenerator
  - Mathlib.CategoryTheory.Functor.KanExtension.Yoneda
explains:
  E2: [CategoryTheory.Functor.lan, CategoryTheory.Functor.lanAdjunction, CategoryTheory.Functor.ranAdjunction, CategoryTheory.Functor.leftKanExtensionObjIsoColimit, CategoryTheory.Adjunction.preservesLeftKanExtension, CategoryTheory.Functor.DenseAt, CategoryTheory.Functor.IsDense, CategoryTheory.Functor.isDense_iff_fullyFaithful_restrictedYoneda, CategoryTheory.Functor.isStrongGenerator_of_isDense, CategoryTheory.Presheaf.isLeftKanExtension_along_shrinkYoneda_iff]
  E1: auto
families: []
requires: [V24.C02, V24.C03, V24.C04, V24.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Kan extensions as adjoints and dense functors

### Overview

Let $L : C \to D$ be a functor and let $H$ be a category. Restriction along $L$ is the functor $(D \to H) \to (C \to H)$ that sends $G$ to $L \gg G$. When each functor $C \to H$ has a left Kan extension along $L$, the left Kan extensions form a functor $\mathrm{Lan}_L : (C \to H) \to (D \to H)$, and this functor is left adjoint to the restriction. The right Kan extensions give a right adjoint $\mathrm{Ran}_L$. This section describes these adjunctions and their first consequences: the formula for $\mathrm{Lan}_L$ by colimits, the fact that a left adjoint preserves left Kan extensions, and the unit of $\mathrm{Lan}_L$ along a fully faithful functor.

The second part of the section studies dense functors. A functor $F : C \to D$ is dense when each object $Y$ of $D$ is the colimit of the objects $F(X)$ over $Y$ in the canonical way. In the language of the previous section, the identity functor of $D$ is a pointwise left Kan extension of $F$ along $F$. The Yoneda embedding is dense: each presheaf is a colimit of representable presheaves. This fact gives the universal property of the presheaf category. A functor out of $C$ into a cocomplete category extends in a unique way to a functor on presheaves that preserves colimits. The section needs the Yoneda lemma of Chapter 3, colimits from Chapter 4, and adjunctions and comma categories from Chapter 5.

### The library around it

#### The functors lan and ran

Let `L : C ⥤ D`, and assume `∀ F : C ⥤ H, HasLeftKanExtension L F`. Then `L.lan : (C ⥤ H) ⥤ (D ⥤ H)` sends $F$ to the chosen extension `L.leftKanExtension F`. Its action on a morphism $\varphi : F_1 \to F_2$ is the unique transformation that the universal property of $\mathrm{Lan}_L F_1$ gives for $\varphi$ followed by the unit of $F_2$. The units form a natural transformation `Functor.lanUnit`.

The adjunction is `Functor.lanAdjunction L H : L.lan ⊣ (whiskeringLeft C D H).obj L`. Its bijection on morphisms is the equivalence `homEquivOfIsLeftKanExtension` of the previous section, and `Functor.lanAdjunction_unit` says that its unit is `lanUnit`. The dual is `Functor.ran` with `Functor.ranAdjunction L H : (whiskeringLeft C D H).obj L ⊣ L.ran`. Instances record that `L.lan` is a left adjoint and `L.ran` is a right adjoint.

The pointwise formula holds for the chosen extensions when the pointwise extension exists. The isomorphism `Functor.leftKanExtensionObjIsoColimit L F X` identifies the value at $X$ with the colimit of `CostructuredArrow.proj L X ⋙ F`, and `Functor.ranObjObjIsoLimit` is the dual with a limit over `StructuredArrow X L`. The isomorphism `Functor.lanCompColimIso L : L.lan ⋙ colim ≅ colim` says that the colimit of $\mathrm{Lan}_L F$ is the colimit of $F$. The isomorphism `Functor.leftKanExtensionIsoFiberwiseColimit` writes the extension as a colimit over the fibers of a Grothendieck construction. Chapter 12 describes that construction.

If $L$ is fully faithful and the pointwise extensions exist, then the unit of `lanAdjunction` is an isomorphism, and so is the counit of `ranAdjunction`. Instances state this, and `Functor.coreflective` and `Functor.reflective` are their names in the library. So the restriction along a fully faithful functor has a fully faithful left adjoint and a fully faithful right adjoint.

#### Adjunctions preserve Kan extensions

Let `adj : G₁ ⊣ G₂` with `G₁ : H ⥤ B`. Postcomposition with $G_1$ sends left extensions of $F$ to left extensions of $F \gg G_1$. The functor `Adjunction.leftExtensionPostcompose₂` and its right adjoint `Adjunction.leftExtensionPostCompose₂RightAdjoint` express this. A left adjoint preserves initial objects, so `Adjunction.preservesLeftKanExtension adj F L` gives `G₁.PreservesLeftKanExtension F L`. The dual lemma `Adjunction.preservesRightKanExtension` says that a right adjoint preserves right Kan extensions. Instances apply these results to each functor with the class `IsLeftAdjoint` or `IsRightAdjoint`. This is the Kan extension form of the theorem of Chapter 5 that a left adjoint preserves colimits.

#### Dense functors

Let `F : C ⥤ D`. The extension `LeftExtension.mk (𝟭 D) F.rightUnitor.inv` is the identity functor of $D$ with the identity transformation $F \to F \gg 1_D$. The abbreviation `Functor.DenseAt F Y` is the type `Functor.LeftExtension.IsPointwiseLeftKanExtensionAt` of this extension at $Y$. So a term of `F.DenseAt Y` is a proof, as data, that $Y$ is the colimit of the functor `CostructuredArrow F Y ⥤ D` that sends $(X, g)$ to $F(X)$. The property `Functor.isDenseAt F` is the property of objects $Y$ for which the type is not empty, and `Functor.isDenseAt_iff` unfolds it.

The class `Functor.IsDense F` asks that $F$ is dense at each object. The lemma `Functor.isDense_iff_nonempty_isPointwiseLeftKanExtension` restates the class with the pointwise Kan extension, and an instance gives `F.HasPointwiseLeftKanExtension F`. The isomorphism `Functor.IsDense.leftKanExtensionIso F : F.leftKanExtension F ≅ 𝟭 D` computes the left Kan extension of $F$ along itself. Density is invariant under composition with an equivalence and under isomorphism of functors, by `Functor.IsDense.of_iso`. The lemma `Functor.IsDenseAt.of_final` passes density at $Y$ along a functor $G : C' \to C$ for which the induced functor of comma categories is final.

A dense functor gives a generator. The lemma `Functor.isStrongGenerator_of_isDense` says that the objects $F(X)$ form a strong generator of $D$. A family of objects is a strong generator when a monomorphism into any object $Y$ that each morphism from a member of the family to $Y$ factors through is an isomorphism.

#### The Yoneda embedding is dense

Let $P : C^{op} \to \mathrm{Type}$ be a presheaf. The cocone `Functor.Elements.yonedaCocone P` has vertex $P$ and one leg $\mathrm{yoneda}(X) \to P$ for each element $x \in P(X)$, given by the Yoneda lemma. The definition `Functor.Elements.isColimitYonedaCocone P` proves that this cocone is a colimit over the opposite of the category of elements of $P$. The definition `denseAtYoneda P : yoneda.DenseAt P` deduces that the Yoneda embedding is dense at $P$, and an instance gives the class `Functor.IsDense` for `yoneda`. The definitions `denseAtShrinkYoneda` and `denseAtUliftYoneda` are the forms for the other universe levels of Chapter 3. The module `Mathlib.CategoryTheory.Functor.KanExtension.DenseAtCoyoneda` gives the dual results for the coyoneda embedding, with `denseAtCoyoneda`.

For a full functor $F$, the module `Mathlib.CategoryTheory.Functor.KanExtension.DenseIff` gives a test for density. The lemma `Functor.isDense_iff_fullyFaithful_restrictedYoneda` says that $F$ is dense if and only if the functor `Presheaf.restrictedYoneda F`, which sends $Y$ to the presheaf $X \mapsto (F(X) \to Y)$, is fully faithful. The lemma `Functor.IsDense.of_fullyFaithful_restrictedYoneda` is the direction that needs no fullness.

#### Extensions along the Yoneda embedding

Let $A : C \to \mathcal{E}$ be a functor, let $L$ be a functor from presheaves on $C$ to $\mathcal{E}$, and let $\alpha : A \to \mathrm{yoneda} \gg L$. The lemma `Presheaf.isLeftKanExtension_along_shrinkYoneda_iff` says that $(L, \alpha)$ is a left Kan extension of $A$ along the Yoneda embedding if and only if $\alpha$ is an isomorphism and $L$ preserves colimits. This is the universal property of the presheaf category. The adjunction `Presheaf.restrictedShrinkYonedaAdjunction` has the left Kan extension as its left adjoint and the restricted Yoneda functor of $A$ as its right adjoint. The lemma `Presheaf.isLeftAdjoint_of_preservesColimits` deduces that a functor out of a presheaf category that preserves colimits is a left adjoint.

The module `Mathlib.CategoryTheory.Functor.KanExtension.Yoneda` treats a functor $F : C \to D$. The isomorphism `Presheaf.compShrinkYonedaIsoShrinkYonedaCompLan F` says that the left Kan extension `F.op.lan` along $F^{op}$ sends the presheaf represented by $X$ to the presheaf represented by $F(X)$. An instance states that `F.op.lan` is a left Kan extension of `F ⋙ shrinkYoneda` along the Yoneda embedding of $C$.

| Lean name | Statement |
|---|---|
| `Functor.lanCompColimIso` | the colimit of $\mathrm{Lan}_L F$ is the colimit of $F$ |
| `Functor.ranObjObjIsoLimit` | the value of $\mathrm{Ran}_L F$ at $X$ is a limit over `StructuredArrow X L` |
| `Functor.IsDense.leftKanExtensionIso` | the left Kan extension of a dense functor along itself is the identity |
| `denseAtYoneda` | each presheaf is the canonical colimit of representable presheaves |
| `Presheaf.isLeftAdjoint_of_preservesColimits` | a functor on presheaves that preserves colimits is a left adjoint |

#### Common errors

1. `L.lan` needs a left Kan extension of each functor $C \to H$, as the instance `∀ F, HasLeftKanExtension L F`. A single `HasLeftKanExtension L F` gives `L.leftKanExtension F` but not the functor `L.lan`.
2. `F.DenseAt Y` is a type of data, not a proposition. Use `F.isDenseAt Y`, which is a property, in statements, and use `F.denseAt Y` to get the structure from the class `IsDense`.
3. The test `isDense_iff_fullyFaithful_restrictedYoneda` needs `F.Full` as a hypothesis. Without it, only the direction `IsDense.of_fullyFaithful_restrictedYoneda` holds.

### Exercises

1. (A) Show that the restriction along the functor from $C$ to the terminal category is the constant functor, and deduce the adjunction $\mathrm{colim} \dashv \mathrm{const}$ from `lanAdjunction`.
2. (A) Show that an equivalence of categories is dense.
3. (B) Let $L$ be fully faithful. Show that the unit $F \to L \gg \mathrm{Lan}_L F$ is an isomorphism for each $F$ for which the pointwise extension exists.
4. (B) Prove that each presheaf on $C$ is the colimit of the representable presheaves over it, indexed by the category of elements.
5. (B) Show that the inclusion of the full subcategory of finite sets into the category of sets is dense.
6. (C) Let $A : C \to \mathcal{E}$ with $\mathcal{E}$ cocomplete and $C$ small. Prove that the left Kan extension of $A$ along the Yoneda embedding is left adjoint to the functor $E \mapsto (X \mapsto (A(X) \to E))$.

### Reference

<?reference?>
