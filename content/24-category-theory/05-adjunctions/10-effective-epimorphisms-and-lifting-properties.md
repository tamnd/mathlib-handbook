---
title: Effective epimorphisms and lifting properties
kind: api
modules:
  - Mathlib.CategoryTheory.EffectiveEpi.Basic
  - Mathlib.CategoryTheory.EffectiveEpi.Comp
  - Mathlib.CategoryTheory.EffectiveEpi.Coproduct
  - Mathlib.CategoryTheory.EffectiveEpi.Enough
  - Mathlib.CategoryTheory.EffectiveEpi.Extensive
  - Mathlib.CategoryTheory.EffectiveEpi.Preserves
  - Mathlib.CategoryTheory.ExtremalEpi
  - Mathlib.CategoryTheory.Functor.RegularEpi
  - Mathlib.CategoryTheory.LiftingProperties.Basic
  - Mathlib.CategoryTheory.LiftingProperties.Adjunction
  - Mathlib.CategoryTheory.LiftingProperties.Limits
  - Mathlib.CategoryTheory.LiftingProperties.Over
  - Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
  - Mathlib.CategoryTheory.LiftingProperties.PushoutProduct
explains:
  E2: [CategoryTheory.EffectiveEpi, CategoryTheory.EffectiveEpiFamily, CategoryTheory.EffectiveEpi.desc, CategoryTheory.effectiveEpi_desc_iff_effectiveEpiFamily, CategoryTheory.Functor.PreservesEffectiveEpis, CategoryTheory.Functor.EffectivelyEnough, CategoryTheory.ExtremalEpi, CategoryTheory.HasLiftingProperty, CategoryTheory.Adjunction.hasLiftingProperty_iff, CategoryTheory.IsPushout.hasLiftingProperty]
  E1: auto
lower:
  CategoryTheory.HasLiftingProperty: "a relation between two morphisms that the section uses through its closure lemmas, such as CategoryTheory.IsPushout.hasLiftingProperty and CategoryTheory.Adjunction.hasLiftingProperty_iff; its main use here is the definition of CategoryTheory.StrongEpi"
families: []
requires: [V24.C01, V24.C02, V24.C04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Effective epimorphisms and lifting properties

### Overview

An epimorphism of a general category can be far from a surjection. The inclusion $\mathbb{Z} \to \mathbb{Q}$ is an epimorphism of rings, as Chapter 1 shows. Several stronger notions behave more like surjections. A morphism $f : Y \to X$ is an *effective epimorphism* when $X$ is the quotient of $Y$ by the relation that $f$ defines: a morphism out of $Y$ factors through $f$ when it identifies the pairs that $f$ identifies. A morphism is an *extremal epimorphism* when it does not factor through a proper subobject. In the category of sets, of groups or of topological spaces, the effective epimorphisms are the surjections, the surjective homomorphisms and the quotient maps.

The second topic of the section is lifting. A morphism $i$ has the left lifting property with respect to $p$ when each commutative square with $i$ on the left and $p$ on the right has a diagonal. Strong epimorphisms, model categories and the small object argument are stated with this relation. The section describes the classes of the library, their stability under limits, colimits and adjunctions, and the families of effective epimorphisms that the coherent topology of Volume 25 uses. It needs the pullbacks and coproducts of Chapter 4 and the adjunctions of Section 1.

### The library around it

#### Effective epimorphisms

The structure `EffectiveEpiStruct f`, for `f : Y ⟶ X`, holds the data of the universal property. Its field `EffectiveEpiStruct.desc` takes a morphism `e : Y ⟶ W` with the condition

$$\forall Z\ (g_1, g_2 : Z \to Y),\ g_1 \gg f = g_2 \gg f \implies g_1 \gg e = g_2 \gg e,$$

and gives a morphism $X \to W$. The fields `EffectiveEpiStruct.fac` and `EffectiveEpiStruct.uniq` say that it factors $e$ and that it is unique. The class `EffectiveEpi f` says that such a structure exists. The functions `EffectiveEpi.desc`, `EffectiveEpi.fac` and `EffectiveEpi.uniq` read the structure from the class. The condition quantifies over all pairs of morphisms into $Y$, so it does not need the kernel pair of $f$ to exist. When the kernel pair exists, the condition says that $f$ is the coequalizer of its kernel pair, a regular epimorphism. The library compares the two notions with `regularEpiOfEffectiveEpi`.

Each effective epimorphism is an epimorphism, by `epi_of_effectiveEpi`, and a strong one, by `strongEpi_of_effectiveEpi`. Each isomorphism and each split epimorphism is effective, by `instEffectiveEpiOfIsIso` and `IsSplitEpi.EffectiveEpi`. The module `Mathlib.CategoryTheory.EffectiveEpi.Comp` gives the behaviour under composition: if $g \gg f$ is an effective epimorphism and $g$ is an epimorphism, then $f$ is an effective epimorphism, by `effectiveEpi_of_effectiveEpi_epi_comp`.

#### Effective epimorphic families

A family of morphisms $\pi_a : X_a \to B$ is effective epimorphic, `EffectiveEpiFamily X π`, when $B$ is the quotient of the family in the same sense: a family $e_a : X_a \to W$ that agrees on all pairs $g_1 : Z \to X_{a_1}$ and $g_2 : Z \to X_{a_2}$ with $g_1 \gg \pi_{a_1} = g_2 \gg \pi_{a_2}$ factors through a unique morphism $B \to W$. This is `EffectiveEpiFamily.desc`, with `EffectiveEpiFamily.fac` and `EffectiveEpiFamily.uniq`. A single effective epimorphism is a family with one member, by `effectiveEpi_iff_effectiveEpiFamily`. The open covers of a space are the main example: a family of open embeddings whose images cover the space is effective epimorphic in topological spaces.

The modules `Mathlib.CategoryTheory.EffectiveEpi.Coproduct` and `Mathlib.CategoryTheory.EffectiveEpi.Extensive` relate a family to the single morphism out of the coproduct. If the induced morphism `Sigma.desc π : ∐ X ⟶ B` is effective, the family is effective under a condition on the coproduct, by `effectiveEpiFamilyStructOfEffectiveEpiDesc`. In a finitary pre-extensive category, where finite coproducts are disjoint and stable under pullback, a finite family is effective if and only if the morphism from its coproduct is, by `effectiveEpi_desc_iff_effectiveEpiFamily`. The proof needs extensivity to describe the pairs of morphisms into the coproduct by pairs of morphisms into its summands.

#### Functors and effective epimorphisms

The module `Mathlib.CategoryTheory.EffectiveEpi.Preserves` has the classes `Functor.PreservesEffectiveEpis`, `Functor.PreservesEffectiveEpiFamilies` and `Functor.PreservesFiniteEffectiveEpiFamilies`, and the classes `Functor.ReflectsEffectiveEpis` and `Functor.ReflectsEffectiveEpiFamilies` for reflection. The instance `Functor.map_effectiveEpi` applies the first class. An equivalence preserves and reflects all of them, by `Functor.instPreservesEffectiveEpiFamiliesOfIsEquivalence` and `Functor.instReflectsEffectiveEpiFamiliesOfIsEquivalence`, and the classes are stable under composition. Between finitary pre-extensive categories, a functor that preserves finite coproducts and effective epimorphisms preserves finite effective epimorphic families, by `instPreservesFiniteEffectiveEpiFamiliesOfPreservesEffectiveEpis`.

The module `Mathlib.CategoryTheory.EffectiveEpi.Enough` describes a functor $F : C \to D$ with enough effective presentations. A structure `Functor.EffectivePresentation F X` is an object `p` of $C$ with an effective epimorphism `f : F.obj p ⟶ X`. The class `Functor.EffectivelyEnough F` says that each object of $D$ has one, and `Functor.effectiveEpiOver F X` is a chosen such epimorphism. The inclusion of the projective objects of a category with enough projectives is the model: each object is a quotient of a projective one. The module `Mathlib.CategoryTheory.Functor.RegularEpi` turns an effective epimorphism into a regular one in the target of a functor that preserves effective epimorphisms and pullbacks, by `Functor.regularEpiOfPreserves`.

#### Extremal epimorphisms

A morphism $f : X \to Y$ is an extremal epimorphism, `ExtremalEpi f`, when it is an epimorphism and each factorization $f = p \gg i$ with $i$ a monomorphism has $i$ an isomorphism. This is the field `ExtremalEpi.isIso`. In terms of subobjects, `ExtremalEpi.subobject_eq_top` says that the only subobject of $Y$ through which $f$ factors is $Y$ itself. A strong epimorphism is extremal, by `instExtremalEpiOfStrongEpi`, and in a category with pullbacks the converse holds, by `extremalEpi_iff_strongEpi_of_hasPullbacks`. The constructor `ExtremalEpi.mk_of_hasEqualizers` drops the hypothesis that $f$ is an epimorphism when the category has equalizers, because $f$ factors through the equalizer of any two morphisms that it equalizes, and that equalizer is a monomorphism.

#### Lifting properties

**Definition (Lifting property).** Let $i : A \to B$ and $p : X \to Y$ be morphisms. The morphism $i$ has the *left lifting property* with respect to $p$, and $p$ has the *right lifting property* with respect to $i$, if each commutative square

$$\begin{array}{ccc} A & \xrightarrow{f} & X \\ {\scriptstyle i}\downarrow & & \downarrow{\scriptstyle p} \\ B & \xrightarrow{g} & Y \end{array}$$

has a lift $l : B \to X$ with $i \gg l = f$ and $l \gg p = g$. The lift need not be unique.

The relation lets one class of morphisms be defined from another, as the strong epimorphisms are defined from the monomorphisms. In Lean it is the class `HasLiftingProperty i p`. The square is `CommSq f i p g`, its lift is `CommSq.HasLift`, and `HasLiftingProperty.sq_hasLift` gives the lift. In the category of types, the injections have the left lifting property with respect to the surjections. A strong epimorphism is an epimorphism with the left lifting property with respect to all monomorphisms.

The relation is stable under many constructions:

| Lean name | Statement |
|---|---|
| `HasLiftingProperty.of_left_iso` | an isomorphism lifts against each morphism |
| `HasLiftingProperty.of_comp_left` | the class of morphisms with the left lifting property against $p$ is closed under composition |
| `HasLiftingProperty.iff_op` | $i$ lifts against $p$ if and only if $p^{op}$ lifts against $i^{op}$ |
| `RetractArrow.leftLiftingProperty` | a retract of a morphism with the left lifting property has it |
| `IsPushout.hasLiftingProperty` | a pushout of a morphism with the left lifting property has it |
| `IsPullback.hasLiftingProperty` | a pullback of a morphism with the right lifting property has it |
| `instHasLiftingPropertyMap_1` | a coproduct of morphisms with the left lifting property has it |
| `HasLiftingProperty.over` | a lift in $C$ gives a lift in the slice `Over S` |

The proof for pushouts is short. Let $g$ be the pushout of $f$ along $s$, and take a square with $g$ on the left and $p$ on the right. Compose it with the pushout square to get a square with $f$ on the left. Its lift and the top map of the square agree on $X$, so the pushout property glues them into a morphism out of the pushout, which is the lift. These closure properties are the start of the small object argument: the morphisms with the left lifting property against a class are closed under pushouts, coproducts, transfinite composites and retracts.

#### Lifting properties and adjunctions

An adjunction $G \dashv F$ moves lifting problems across. A square with $G(i)$ on the left and $p$ on the right corresponds, by the adjunction, to a square with $i$ on the left and $F(p)$ on the right, and the lifts correspond too. This is `Adjunction.hasLiftingProperty_iff`: $G(i)$ lifts against $p$ if and only if $i$ lifts against $F(p)$. The bijections of lifts are `CommSq.leftAdjointLiftStructEquiv` and `CommSq.rightAdjointLiftStructEquiv`. So a right adjoint sends the morphisms with the right lifting property against $G(i)$ to the morphisms with the right lifting property against $i$. This is the reason that a Quillen adjunction can be checked on one side.

The module `Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction` does the same for an adjunction of two variables, `F ⊣₂ G`, by `ParametrizedAdjunction.hasLiftingProperty_iff`. The module `Mathlib.CategoryTheory.LiftingProperties.PushoutProduct` applies it to the pushout product of two morphisms in a closed monoidal category: its lemmas say that the pushout product of $f$ and $g$ lifts against $h$ if and only if $g$ lifts against the pullback hom of $f$ and $h$. This is the form of the axiom of a monoidal model category.

#### Common errors

1. `EffectiveEpi f` is a `Prop` class with a hidden choice of structure. The data `EffectiveEpi.desc` is noncomputable, and a proof that needs a computable descent should keep an `EffectiveEpiStruct`.
2. In `HasLiftingProperty i p`, the first argument is the morphism on the left of the square. The order is the reverse of the phrase "$p$ has the right lifting property with respect to $i$".
3. `effectiveEpi_desc_iff_effectiveEpiFamily` needs a finite index type and a finitary pre-extensive category. In a general category, an effective epimorphic family need not give an effective epimorphism from the coproduct.

### Exercises

1. (A) Show that each split epimorphism is an effective epimorphism, from the definition.
2. (A) Show that in the category of types, an injection has the left lifting property with respect to each surjection.
3. (B) Prove that an effective epimorphism that is a monomorphism is an isomorphism.
4. (B) Prove that the class of morphisms with the left lifting property against a fixed $p$ is closed under composition and contains the isomorphisms.
5. (B) Show that in the category of groups, the surjective homomorphisms are effective epimorphisms.
6. (C) Let $G \dashv F$ be an adjunction. Prove `Adjunction.hasLiftingProperty_iff` by building the bijection between the lifts of the two corresponding squares.

### Reference

<?reference?>
