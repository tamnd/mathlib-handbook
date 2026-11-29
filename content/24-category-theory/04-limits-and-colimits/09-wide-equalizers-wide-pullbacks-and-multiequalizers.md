---
title: Wide equalizers, wide pullbacks and multiequalizers
kind: api
modules:
  - Mathlib.CategoryTheory.Limits.Shapes.WideEqualizers
  - Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
  - Mathlib.CategoryTheory.Limits.Constructions.WidePullbackOfTerminal
  - Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer
  - Mathlib.CategoryTheory.Limits.Shapes.MultiequalizerPullback
  - Mathlib.CategoryTheory.Limits.Shapes.FiniteMultiequalizer
  - Mathlib.CategoryTheory.Limits.Preserves.Shapes.Multiequalizer
  - Mathlib.CategoryTheory.Limits.Types.Multiequalizer
  - Mathlib.CategoryTheory.Limits.Types.Multicoequalizer
explains:
  E2: [CategoryTheory.Limits.Trident.IsLimit.mk, CategoryTheory.Limits.wideEqualizer, CategoryTheory.Limits.WidePullbackShape, CategoryTheory.Limits.hasWidePullback_of_isTerminal, CategoryTheory.Limits.MulticospanIndex, CategoryTheory.Limits.Multiequalizer.isoEqualizer, CategoryTheory.Limits.Multifork.IsLimit.sectionsEquiv, CategoryTheory.Limits.Types.isColimitOfMulticoequalizerDiagram, CategoryTheory.Limits.WalkingParallelFamily, CategoryTheory.Limits.parallelFamily, CategoryTheory.Limits.Trident, CategoryTheory.Limits.Trident.ι, CategoryTheory.Limits.wideEqualizer.ι_mono]
  E1: auto
lower:
  CategoryTheory.Limits.WalkingParallelFamily: "the index category of CategoryTheory.Limits.wideEqualizer, the generalization of WalkingParallelPair to a family of maps"
  CategoryTheory.Limits.parallelFamily: "the diagram of CategoryTheory.Limits.wideEqualizer, the generalization of parallelPair to a family of maps"
  CategoryTheory.Limits.Trident: "the cone over parallelFamily, the generalization of Fork to a family of maps"
  CategoryTheory.Limits.Trident.ι: "the leg of a Trident to the source, the generalization of Fork.ι; the other leg is determined by it"
  CategoryTheory.Limits.wideEqualizer: "the generalization of CategoryTheory.Limits.equalizer, which Section 2 treats at E3, to a family of parallel maps"
  CategoryTheory.Limits.wideEqualizer.ι_mono: "the form of equalizer.ι_mono for wide equalizers, with the hypothesis that the family is not empty"
families: []
requires: [V24.C01, V24.C02, V24.C03]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Wide equalizers, wide pullbacks and multiequalizers

### Overview

An equalizer has two parallel maps, and a pullback has two maps to a common target. Each shape has a wide form with a family of maps. The *wide equalizer* of a family $f_j : X \to Y$, $j \in J$, is the universal map $e : E \to X$ with $f_j e = f_k e$ for all $j, k$. The *wide pullback* of a family $g_j : Y_j \to B$ is the universal object with maps to each $Y_j$ that agree over $B$. A *multiequalizer* goes further. It takes a family of objects $L_a$, a family of objects $R_b$, and for each $b$ two maps $L_{\mathrm{fst}(b)} \to R_b$ and $L_{\mathrm{snd}(b)} \to R_b$, and it is the universal family of maps to the $L_a$ that agree in each $R_b$. Sheaf conditions are multiequalizers: a section on each open set of a cover, with agreement on each pairwise intersection.

This section explains the shapes `WalkingParallelFamily`, `WidePullbackShape` and `WalkingMulticospan`, their cones `Trident`, `WidePullbackCone` and `Multifork`, and the main comparison results. A multiequalizer is an equalizer of two maps between products, `Multiequalizer.isoEqualizer`. In the category of types, a multiequalizer is a set of compatible families, `Multifork.IsLimit.sectionsEquiv`.

### The library around it

#### Wide equalizers

The index category `WalkingParallelFamily J` has two objects `WalkingParallelFamily.zero` and `WalkingParallelFamily.one`, the identities, and one morphism `WalkingParallelFamily.Hom.line j` from `zero` to `one` for each $j$. The diagram of a family `f : J → (X ⟶ Y)` is `parallelFamily f`. A cone over it is a `Trident f`, a cocone is a `Cotrident f`, and the chosen limit is `wideEqualizer f` with the inclusion `wideEqualizer.ι f` and the lift `wideEqualizer.lift`. The inclusion is a monomorphism, the instance `wideEqualizer.ι_mono`.

**Definition (Wide equalizer).** Let $J$ be a set and $(f_j : X \to Y)_{j \in J}$ a family of parallel morphisms. The *walking parallel family* of $J$ is the category with two objects $0$ and $1$, the identities, and one morphism $l_j : 0 \to 1$ for each $j \in J$. The family defines a functor from it that sends $0$ to $X$, $1$ to $Y$ and $l_j$ to $f_j$. A cone over this functor, a *trident*, is an object $W$ with a map $\iota : W \to X$ such that $f_j \circ \iota = f_k \circ \iota$ for all $j, k$; its leg to $Y$ is $f_j \circ \iota$ for any $j$. A *wide equalizer* is a limit trident. For two maps it is the equalizer of Section 2.

**Proposition.** If $J$ is not empty, the leg $\iota$ of a wide equalizer is a monomorphism.

*Proof.* Let $a, b : V \to E$ with $\iota \circ a = \iota \circ b$. The map $h = \iota \circ a$ equalizes the family, and $a$ and $b$ both factor $h$ through $\iota$. They also agree after the leg to $Y$, which is $f_j \circ \iota$ for some $j \in J$. By the uniqueness of the factorization, $a = b$. $\square$

The proof needs $J$ to be nonempty: for empty $J$ the leg to $Y$ is a second free map, and $\iota$ alone need not be monic. The Lean names are `WalkingParallelFamily`, `parallelFamily f`, `Trident f` with the leg `Trident.ι`, the chosen limit `wideEqualizer f`, and the instance `wideEqualizer.ι_mono`, which has the hypothesis `[Nonempty J]`.

| Lean name | Statement |
|---|---|
| `Trident.ofι` | a trident from a map $\iota : W \to X$ with $f_j \iota = f_k \iota$ |
| `Trident.IsLimit.mk` | a limit from a lift of each trident, its equation, and uniqueness |
| `Trident.IsLimit.lift'` | the lift with its equation, as a subtype |
| `Trident.IsLimit.homIso` | maps $W \to t.\mathrm{pt}$ are the maps $W \to X$ that equalize the family |
| `walkingParallelFamilyEquivWalkingParallelPair` | for $J$ = `WalkingPair`, the shape is the shape of equalizers |
| `hasEqualizers_of_hasWideEqualizers` | wide equalizers give equalizers |

The constructor `Trident.IsLimit.mk` asks for `Nonempty J`. When $J$ is empty, the diagram has no maps, so a cone is a pair of maps to $X$ and to $Y$ and the limit is the product $X \times Y$, not a subobject of $X$. Many lemmas of the module have the hypothesis `[Nonempty J]` for this reason.

#### Wide pullbacks and wide pushouts

The shape `WidePullbackShape J` is the type `Option J`: the term `none` is the base, and each `some j` has one map `WidePullbackShape.Hom.term j` to it. The functor `WidePullbackShape.wideCospan B objs arrows` sends the base to $B$ and `some j` to `objs j`, and the chosen limit is `widePullback B objs arrows`, with the projections `WidePullback.π arrows j`, the base map `WidePullback.base arrows`, and the lift `WidePullback.lift`. The cones are `WidePullbackCone`, built with `WidePullbackCone.mk` and proved universal with `WidePullbackCone.IsLimit.mk`. The dual shape is `WidePushoutShape J` with `widePushout`, `WidePushout.ι` and `WidePushout.head`. The equivalence `widePullbackShapeOpEquiv` identifies the opposite of the wide pullback shape with the wide pushout shape.

A wide pullback over a terminal object is a product, because the agreement over the base is automatic. The module `Mathlib.CategoryTheory.Limits.Constructions.WidePullbackOfTerminal` states this both ways. `WidePullbackCone.toFan` forgets the base, `WidePullbackCone.ofFan` adds the unique map to the base, `WidePullbackCone.isLimitOfFan` transfers the limit property, and `hasWidePullback_of_isTerminal` gives the class.

Wide pullbacks reappear in the theory of the Čech nerve, where the $n$-th object is the wide pullback of $n + 1$ copies of one map. The equivalence `WidePullbackShape.equivalenceOfEquiv` changes the index type along an equivalence of types, and `WidePullbackCone.reindexIsLimitEquiv` moves the limit property along it.

#### Multiequalizers

The shape of a multiequalizer is a structure `MulticospanShape` with two types `MulticospanShape.L` and `MulticospanShape.R` and two maps `MulticospanShape.fst` and `MulticospanShape.snd` from `R` to `L`. The index category is `WalkingMulticospan J`. Its objects are `WalkingMulticospan.left a` and `WalkingMulticospan.right b`, and the only maps that are not identities are `WalkingMulticospan.Hom.fst b` and `WalkingMulticospan.Hom.snd b`, from `left (fst b)` and `left (snd b)` to `right b`. A diagram of this shape in $C$ is a `MulticospanIndex J C`. It has the objects `MulticospanIndex.left a` and `MulticospanIndex.right b` and the two maps `MulticospanIndex.fst b` and `MulticospanIndex.snd b`. The functor of the diagram is `MulticospanIndex.multicospan`.

A cone is a `Multifork I`. Its maps to the left objects are `Multifork.ι K a`, and `Multifork.ofι` builds a multifork from these maps and the equations $\mathrm{fst}_b \circ \iota_{\mathrm{fst}(b)} = \mathrm{snd}_b \circ \iota_{\mathrm{snd}(b)}$. The limit tools are `Multifork.IsLimit.mk`, `Multifork.IsLimit.lift` and `Multifork.IsLimit.hom_ext`. The chosen limit is `multiequalizer I`, with `Multiequalizer.ι I a` and `Multiequalizer.lift`. The shape `MulticospanShape.prod ι` has `L = ι` and `R = ι × ι`, with the two projections as `fst` and `snd`. It is the shape of a cover: the left objects are the pieces and the right objects are the pairwise overlaps.

**Proposition.** Let $I$ be a multicospan index in $C$, and let the products $\prod_a L_a$ and $\prod_b R_b$ exist. Let $p, q : \prod_a L_a \to \prod_b R_b$ be the maps with components $\mathrm{fst}_b \circ \pi_{\mathrm{fst}(b)}$ and $\mathrm{snd}_b \circ \pi_{\mathrm{snd}(b)}$. Then a multifork of $I$ is the same as a fork of $p$ and $q$, and the multiequalizer of $I$ is isomorphic to the equalizer of $p$ and $q$.

*Proof.* A multifork with point $W$ is a family of maps $\iota_a : W \to L_a$ with one equation for each $b$. By the universal property of the product, the family is one map $\iota : W \to \prod_a L_a$. The equations for all $b$ together are one equation of maps to $\prod_b R_b$, and its two sides are $p \iota$ and $q \iota$. This bijection respects maps of cones, so limits correspond. $\square$

In Lean, the two maps are `MulticospanIndex.fstPiMap` and `MulticospanIndex.sndPiMap`. The equivalence of cone categories is `MulticospanIndex.multiforkEquivPiFork`, the passage on objects is `Multifork.toPiFork` and `Multifork.ofPiFork`, and the isomorphism of chosen limits is `Multiequalizer.isoEqualizer`. The map `Multiequalizer.ιPi` to the product is a monomorphism, `Multiequalizer.instMonoιPi`. So a category with products and equalizers has multiequalizers. The duals are `MultispanShape`, `MultispanIndex`, `Multicofork`, `multicoequalizer`, `MultispanIndex.fstSigmaMap` and `Multicoequalizer.isoCoequalizer`.

For a linear order $\iota$, a multispan of shape `MultispanShape.prod ι` has one map for each ordered pair, and half of them are redundant when the diagram is symmetric. The structure `MultispanIndex.SymmStruct` records this symmetry, `MultispanShape.ofLinearOrder ι` is the shape with only the pairs $i < j$, and `Multicofork.isColimitToLinearOrder` shows that the smaller diagram has the same colimit. When $\iota$ has two elements, the smaller diagram is a span, and `Multicofork.IsColimit.isPushout` in `Mathlib.CategoryTheory.Limits.Shapes.MultiequalizerPullback` says that the multicoequalizer is a pushout.

The module `Mathlib.CategoryTheory.Limits.Shapes.FiniteMultiequalizer` gives the instances `WalkingMulticospan.instFintype` and `WalkingMulticospan.instFinCategoryOfLOfDecidableEqR`. So when `J.L` and `J.R` are finite types, the shape is a finite category, and a category with finite limits has the multiequalizers of this shape.

#### Preservation and the category of types

A functor $G$ maps a multicospan index to the index `MulticospanIndex.map I G`, and a multifork to `Multifork.map`. The equivalence `Multifork.isLimitMapEquiv` translates the limit property of the image cone into the limit property of the mapped multifork, and `Multifork.isLimitMapOfPreserves` applies it when $G$ preserves the limit. The isomorphism `MulticospanIndex.multicospanMapIso` compares the two diagrams.

In the category of types, a multiequalizer is the set of compatible families. The type `MulticospanIndex.sections I` has as terms the families $x_a \in L_a$ with $\mathrm{fst}_b(x_{\mathrm{fst}(b)}) = \mathrm{snd}_b(x_{\mathrm{snd}(b)})$ for all $b$. The equivalence `MulticospanIndex.sectionsEquiv` identifies it with the sections of the diagram functor, and `Multifork.IsLimit.sectionsEquiv` identifies it with the point of each limit multifork. The map `Multifork.toSections` sends an element of the point to its family.

For multicoequalizers, the module `Mathlib.CategoryTheory.Limits.Types.Multicoequalizer` gives the criterion `Functor.CoconeTypes.isMulticoequalizer_iff`, an explicit form of the injectivity and surjectivity of the map from the colimit. The main example is a union of sets. Let $X$ be a type, $A \subseteq X$, and let $U_i \subseteq X$ with $A = \bigcup_i U_i$ and $V_{ij} = U_i \cap U_j$; this is the hypothesis `CompleteLattice.MulticoequalizerDiagram A U V`. Then `Types.isColimitOfMulticoequalizerDiagram` says that $A$ is the multicoequalizer of the $U_i$ along the $V_{ij}$. The case of two sets is `Types.isPushout_of_bicartSq`: for $S_4 = S_2 \cup S_3$ and $S_1 = S_2 \cap S_3$, the square of inclusions is a pushout of types.

#### Common errors

1. A `Multifork` has maps to the left objects only. The maps to the right objects are composites, and `Multifork.ι` with an index of type `J.R` does not typecheck. Use `Multifork.app_right_eq_ι_comp_fst`.
2. Many lemmas about tridents need `[Nonempty J]`. Without it, the equation of a trident says nothing, and the lemma does not apply.
3. `Multiequalizer.isoEqualizer` needs the instances `HasProduct I.left` and `HasProduct I.right`. In a category with all products these come from instances, but in a general proof they must be supplied.

### Exercises

1. (A) Show that the wide equalizer of a family with one map $f : X \to Y$ is the identity of $X$.
2. (A) Prove `hasWidePullback_of_isTerminal` for two factors from the description of a product as a pullback over a terminal object.
3. (B) For an open cover $(U_i)$ of a topological space and a presheaf of sets $F$, write the sheaf condition for the cover as the statement that a multifork is a limit.
4. (B) Prove that a category with products and equalizers has wide equalizers.
5. (B) Use `Multifork.IsLimit.sectionsEquiv` to describe the multiequalizer of a diagram of types of shape `MulticospanShape.prod ι`.
6. (C) Prove that a union $A = U_1 \cup U_2$ of two sets is the pushout of $U_1 \leftarrow U_1 \cap U_2 \to U_2$ in the category of types.

### Reference

<?reference?>
