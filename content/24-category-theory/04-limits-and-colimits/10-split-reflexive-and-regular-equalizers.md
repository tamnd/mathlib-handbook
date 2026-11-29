---
title: Split, reflexive and regular equalizers, and strong morphisms
kind: api
modules:
  - Mathlib.CategoryTheory.Limits.Shapes.SplitEqualizer
  - Mathlib.CategoryTheory.Limits.Shapes.SplitCoequalizer
  - Mathlib.CategoryTheory.Limits.Shapes.Reflexive
  - Mathlib.CategoryTheory.Limits.Constructions.Equalizers
  - Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
  - Mathlib.CategoryTheory.Limits.Shapes.KernelPair
  - Mathlib.CategoryTheory.Limits.Shapes.RegularMono
  - Mathlib.CategoryTheory.Limits.Shapes.NormalMono.Basic
  - Mathlib.CategoryTheory.Limits.Shapes.NormalMono.Equalizers
  - Mathlib.CategoryTheory.Limits.Shapes.StrongEpi
  - Mathlib.CategoryTheory.Limits.EpiMono
  - Mathlib.CategoryTheory.Limits.Constructions.EpiMono
explains:
  E2: [CategoryTheory.IsSplitEqualizer, CategoryTheory.IsSplitEqualizer.isEqualizer, CategoryTheory.IsReflexivePair, CategoryTheory.Limits.hasEqualizers_of_hasPullbacks_and_binary_products, CategoryTheory.IsKernelPair, CategoryTheory.RegularMono, CategoryTheory.isRegularEpi_iff_effectiveEpi, CategoryTheory.StrongEpi, CategoryTheory.isIso_of_mono_of_strongEpi, CategoryTheory.mono_iff_isPullback, CategoryTheory.StrongEpiCategory, CategoryTheory.StrongMonoCategory]
  E1: auto
lower:
  CategoryTheory.StrongEpiCategory: "a property of the whole category that only asks CategoryTheory.StrongEpi of each epimorphism; its use is the instance CategoryTheory.balanced_of_strongEpiCategory"
  CategoryTheory.StrongMonoCategory: "the dual of CategoryTheory.StrongEpiCategory, it only asks CategoryTheory.StrongMono of each monomorphism"
families: []
requires: [V24.C01, V24.C02, V24.C03]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Split, reflexive and regular equalizers, and strong morphisms

### Overview

Section 2 defines equalizers and coequalizers. This section explains the special kinds of them that the library uses, and the classes of monomorphisms and epimorphisms that they define.

A *split* equalizer is an equalizer whose universal property follows from equations alone, so every functor preserves it. A *reflexive* pair is a parallel pair with a common section, and a category can have coequalizers of these pairs without all coequalizers. A *regular* monomorphism is a map that is the equalizer of some pair, and a *normal* monomorphism is the kernel of some map. A *strong* epimorphism has the unique lifting property against monomorphisms. A *kernel pair* of $f$ is the pullback of $f$ along itself.

Each class has a dual, and the library gives both. The duals are named by the usual rule: `IsSplitCoequalizer` for `IsSplitEqualizer`, `RegularEpi` for `RegularMono`, `StrongMono` for `StrongEpi`.

### The library around it

#### Split equalizers and split coequalizers

Let $f, g : X \to Y$ and $\iota : W \to X$. A structure `IsSplitEqualizer f g ι` holds two maps `IsSplitEqualizer.leftRetraction` $r : X \to W$ and `IsSplitEqualizer.rightRetraction` $t : Y \to X$, with the equations
$$\iota f = \iota g, \qquad \iota r = 1_W, \qquad g t = 1_X, \qquad f t = r \iota.$$
These are the fields `IsSplitEqualizer.condition`, `IsSplitEqualizer.ι_leftRetraction`, `IsSplitEqualizer.bottom_rightRetraction` and `IsSplitEqualizer.top_rightRetraction`. Composition is written in diagram order, so $\iota f$ means first $\iota$, then $f$.

**Proposition.** If `IsSplitEqualizer f g ι` holds, then $\iota$ is an equalizer of $f$ and $g$.

*Proof.* Let $k : V \to X$ with $k f = k g$. The map $k r : V \to W$ is a lift, because $k r \iota = k f t = k g t = k$. It is unique, because $\iota$ is a split monomorphism: if $m \iota = k$, then $m = m \iota r = k r$. $\square$

The Lean statement is `IsSplitEqualizer.isEqualizer`, and `IsSplitEqualizer.asFork` is the fork. The proof uses only equations of maps, so a functor $F$ sends a split equalizer to a split equalizer, `IsSplitEqualizer.map`, and each functor preserves split equalizers, the instance `preservesSplitEqualizers`. The class `HasSplitEqualizer f g` says that some split equalizer exists, and `Functor.IsSplitPair` says that $F f$ and $F g$ have one. The dual structure `IsSplitCoequalizer` is the input of the Beck monadicity theorem in Chapter 6. The module `Mathlib.CategoryTheory.Limits.Shapes.SplitCoequalizer` has no declarations of its own and imports the split equalizer module.

#### Reflexive pairs

A pair $f, g : A \to B$ is *reflexive* if there is $s : B \to A$ with $s f = 1_B = s g$. The class is `IsReflexivePair f g`, its witness is `IsReflexivePair.common_section`, and it holds for the kernel pair of each map, `IsKernelPair.isReflexivePair`. The index category `WalkingReflexivePair` has the two parallel maps and the section, with the relations `WalkingReflexivePair.reflexion_comp_left` and `WalkingReflexivePair.reflexion_comp_right`. The functor `reflexivePair f g s` is the diagram, and `ofIsReflexivePair f g` chooses the section from the class.

A colimit of a reflexive diagram is a coequalizer of the two maps: the section adds no condition. The isomorphism `reflexiveCoequalizerIsoCoequalizer` states this, `ReflexiveCofork` is the cocone type, and `reflexiveCoforkEquivCofork` identifies the cocones with ordinary coforks. The class `HasReflexiveCoequalizers C` asks for coequalizers of reflexive pairs only, and `hasReflexiveCoequalizer_iff_hasCoequalizer` relates the two notions for one pair. The dual classes are `IsCoreflexivePair` and `HasCoreflexiveEqualizers`.

#### Equalizers from pullbacks and products

The equalizer of $f, g : X \to Y$ is the pullback of $\langle f, g \rangle : X \to Y \times Y$ along the diagonal $Y \to Y \times Y$. So binary products and pullbacks give equalizers, `hasEqualizers_of_hasPullbacks_and_binary_products`, and the preservation statement is `preservesEqualizers_of_preservesPullbacks_and_binaryProducts`. The duals are `hasCoequalizers_of_hasPushouts_and_binary_coproducts` and `preservesCoequalizers_of_preservesPushouts_and_binaryCoproducts`. With Section 8, which builds binary products from a terminal object and pullbacks, this shows that a terminal object and pullbacks give equalizers.

The module `Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers` gives the API for equalizers that a functor preserves. The equivalence `isLimitMapConeForkEquiv` translates a limit of the image cone into a limit of the fork of $G f$ and $G g$. The isomorphism `PreservesEqualizer.iso` compares $G(\mathrm{eq}(f, g))$ with $\mathrm{eq}(G f, G g)$, and `PreservesEqualizer.of_iso_comparison` gives preservation from the comparison map. The coequalizer forms are `PreservesCoequalizer.iso` and `isColimitMapCoconeCoforkEquiv`.

#### Kernel pairs

The proposition `IsKernelPair f a b` says that the square with $a, b : R \to X$ and $f : X \to Y$ on both sides is a pullback. The chosen kernel pair is `IsKernelPair.of_hasPullback`, and `IsKernelPair.lift` is the induced map. A map $f$ is a monomorphism if and only if its kernel pair is trivial. One direction is `IsKernelPair.id_of_mono`: for a monomorphism, $(1_X, 1_X)$ is a kernel pair. The other is `IsKernelPair.mono_of_isIso_fst`. In a kernel pair of a monomorphism, both projections are isomorphisms, `IsKernelPair.isIso_of_mono`. For a regular epimorphism $f$, `IsKernelPair.toCoequalizer` says that $f$ is a coequalizer of its kernel pair.

The module `Mathlib.CategoryTheory.Limits.EpiMono` gives the same facts as statements about squares. A map $f : X \to Y$ is a monomorphism if and only if the square with the two identities of $X$ and two copies of $f$ is a pullback, `mono_iff_isPullback`. Equivalent forms are `mono_iff_isIso_fst` and `mono_iff_fst_eq_snd`, about the chosen pullback of $f$ along itself. The duals are `epi_iff_isPushout`, `epi_iff_isIso_inl` and `epi_iff_inl_eq_inr`.

Since monomorphisms are characterized by a pullback, a functor that preserves pullbacks preserves monomorphisms. The module `Mathlib.CategoryTheory.Limits.Constructions.EpiMono` proves `preserves_mono_of_preservesLimit` and `reflects_mono_of_reflectsLimit`, and the instances `preservesMonomorphisms_of_preservesLimitsOfShape` and `reflectsMonomorphisms_of_reflectsLimitsOfShape`, with the duals for epimorphisms and pushouts.

#### Regular and normal monomorphisms

A structure `RegularMono f` for $f : X \to Y$ holds an object `RegularMono.Z`, two maps `RegularMono.left` and `RegularMono.right` from $Y$ to it, the equation `RegularMono.w`, and a proof `RegularMono.isLimit` that the fork of $f$ is a limit. The class `IsRegularMono f` says that such a structure exists, and `IsRegularMono.getStruct` chooses one. The main facts are:

| Lean name | Statement |
|---|---|
| `RegularMono.mono` | a regular monomorphism is a monomorphism |
| `RegularMono.ofIsSplitMono` | a split monomorphism is regular |
| `RegularMono.strongMono` | a regular monomorphism is strong |
| `isIso_of_regularMono_of_epi` | a regular monomorphism that is an epimorphism is an isomorphism |
| `RegularEpi.effectiveEpi` | a regular epimorphism is an effective epimorphism |
| `isRegularEpi_iff_effectiveEpi` | with a kernel pair, the two notions agree |
| `isRegularMono_op_iff_isRegularEpi` | $f^{\mathrm{op}}$ is a regular monomorphism if and only if $f$ is a regular epimorphism |

The classes `IsRegularMonoCategory C` and `IsRegularEpiCategory C` say that each monomorphism, or each epimorphism, is regular. The morphism properties `MorphismProperty.regularMono` and `MorphismProperty.regularEpi` collect the regular maps.

In a category with zero morphisms, a `NormalMono f` is a map $f$ that is a kernel of some map `NormalMono.g`, with the limit property `NormalMono.isLimit`. A normal monomorphism is regular, `NormalMono.regularMono`, since a kernel of $g$ is an equalizer of $g$ and $0$. The classes `IsNormalMonoCategory` and `IsNormalEpiCategory` say that all monomorphisms or all epimorphisms are normal. An abelian category has both properties, and the module `Mathlib.CategoryTheory.Limits.Shapes.NormalMono.Equalizers` proves the key steps to equalizers in such categories. With finite products and kernels, a normal mono category has equalizers, the instance `NormalMonoCategory.hasEqualizers`, and a map with zero cokernel is an epimorphism, `NormalMonoCategory.epi_of_zero_cokernel`. Pullbacks along normal monomorphisms keep them normal, `normalOfIsPullbackFstOfNormal`.

#### Strong epimorphisms

The class `StrongEpi f` has two fields: `StrongEpi.epi`, and `StrongEpi.llp`, the left lifting property against every monomorphism. So for each commutative square from $f$ to a monomorphism $z$, there is a diagonal filler. The class `StrongMono` is the dual. Strong epimorphisms are closed under composition, `strongEpi_comp`, and the second factor of a strong epimorphism is strong, `strongEpi_of_strongEpi`.

**Proposition.** A monomorphism that is a strong epimorphism is an isomorphism.

*Proof.* Let $f : P \to Q$ be both. The square with top $1_P$, left $f$, right $f$ and bottom $1_Q$ commutes. Since $f$ is a strong epimorphism and $f$ is a monomorphism, there is a filler $d : Q \to P$ with $f d = 1_P$ and $d f = 1_Q$. So $d$ is an inverse of $f$. $\square$

The Lean statement is `isIso_of_mono_of_strongEpi`.

**Definition (Strong epi category).** A category is a *strong epi category* if every epimorphism in it is a strong epimorphism. Dually, it is a *strong mono category* if every monomorphism in it is a strong monomorphism.

The classes are `StrongEpiCategory` and `StrongMonoCategory`, and `strongEpi_of_epi` and `strongMono_of_mono` read them. With the proposition above, a strong epi category is balanced: a map that is a monomorphism and an epimorphism is an isomorphism. This is the instance `balanced_of_strongEpiCategory`. Image factorizations with a strong epimorphism are in Section 2 of Chapter 8.

#### Common errors

1. `RegularMono f` is data, not a proposition. Two terms of it can differ, and a statement that needs only existence should use the class `IsRegularMono f`.
2. `IsKernelPair f a b` is a proposition about a given square. To get a kernel pair, use `IsKernelPair.of_hasPullback`, which needs `HasPullback f f`.
3. Composition in Lean is in diagram order. In `IsSplitEqualizer`, the equation `IsSplitEqualizer.top_rightRetraction` is `f ≫ rightRetraction = leftRetraction ≫ ι`, not the equation in the order of function composition.

### Exercises

1. (A) Show that a split monomorphism $s$ with retraction $r$ is a split equalizer of $1$ and $r s$.
2. (A) Prove that the kernel pair of a map is a reflexive pair, with the diagonal as a common section.
3. (B) Prove `mono_iff_isPullback` from the definition of a monomorphism.
4. (B) Show that each monomorphism of sets is regular, by writing it as the equalizer of two maps to a two-point set.
5. (B) Show that a regular monomorphism is strong.
6. (C) Prove that in the category of rings the inclusion $\mathbb{Z} \to \mathbb{Q}$ is an epimorphism and a monomorphism but not an isomorphism, and conclude that it is not a strong epimorphism.

### Reference

<?reference?>
