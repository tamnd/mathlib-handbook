---
title: Internal equivalence relations, gluing data and filtrations
kind: api
modules:
  - Mathlib.CategoryTheory.EquivalenceRelation
  - Mathlib.CategoryTheory.GlueData
  - Mathlib.CategoryTheory.Filtration.Basic
explains:
  E2: [CategoryTheory.JointlyMono₂, CategoryTheory.EquivalenceRelation, CategoryTheory.IsKernelPair.equivalenceRelation, CategoryTheory.EffectiveEquivalenceRelation, CategoryTheory.IsUniversallyEffectiveEquivalenceRelationCategory, CategoryTheory.GlueData, CategoryTheory.GlueData.glued, CategoryTheory.GlueData.ι_jointly_surjective, CategoryTheory.Filtration, CategoryTheory.FilteredObject.IsStrictHom, CategoryTheory.GlueData.ι]
  E1: auto
lower:
  CategoryTheory.GlueData.glued: "the multicoequalizer of GlueData.diagram, a colimit of Chapter 4 that the gluing of schemes and spaces in other volumes uses"
  CategoryTheory.GlueData.ι: "the colimit maps of the multicoequalizer GlueData.glued, with the relation GlueData.glue_condition"
families: []
requires: [V24.C01, V24.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Internal equivalence relations, gluing data and filtrations

### Overview

An equivalence relation on a set $X$ is a subset $R$ of $X \times X$. In a category without elements, a subset of $X \times X$ becomes a pair of morphisms $p_1, p_2 : R \to X$ that are jointly monic. Reflexivity, symmetry and transitivity become the existence of certain morphisms into $R$. This gives the internal equivalence relations of a category. The kernel pair of a morphism is the main example, and an equivalence relation is *effective* when it is the kernel pair of its own quotient.

The section also describes two constructions that use pullbacks and colimits together. Gluing data describe an object built from pieces $U_i$ that overlap along subobjects $V_{ij}$. The glued object is a colimit, and the library uses it to glue topological spaces, ringed spaces and schemes. A filtration of an object $X$ is a diagram of subobjects of $X$, and a filtered object is an object with a filtration. The section needs the pullbacks and the pullback squares of Sections 2 and 5, and the multiequalizers of Section 9.

### The library around it

#### Relations as pairs of morphisms

The module `Mathlib.CategoryTheory.EquivalenceRelation` starts with the class `JointlyMono₂ p₁ p₂`. It says that two morphisms $f, g : Y \to R$ are equal when $f \gg p_1 = g \gg p_1$ and $f \gg p_2 = g \gg p_2$. When the product $X \times X$ exists, this is the condition that the morphism $R \to X \times X$ is a monomorphism. The field `JointlyMono₂.right_cancellation` states it. The relation properties are structures on a pair $p_1, p_2 : R \to X$, and each one extends `JointlyMono₂`:

1. `ReflexiveRelation p₁ p₂` has a morphism `r : X ⟶ R` with `r ≫ p₁ = 𝟙 X` and `r ≫ p₂ = 𝟙 X`. In sets, $r(x) = (x, x)$.
2. `SymmetricRelation p₁ p₂` has a morphism `s : R ⟶ R` with `s ≫ p₁ = p₂` and `s ≫ p₂ = p₁`. In sets, $s$ swaps the two coordinates.
3. `TransitiveRelation p₁ p₂` has a limit pullback cone `c` of $p_2$ and $p_1$ and a morphism `t : c.pt ⟶ R`. The point of `c` is the object of composable pairs, and the fields `TransitiveRelation.transitivity₁` and `TransitiveRelation.transitivity₂` say that `t` sends a pair $((x, y), (y, z))$ to $(x, z)$.

The structure `EquivalenceRelation p₁ p₂` extends all three. The fields are data, so the library also has the class `IsEquivalenceRelation p₁ p₂`, which says only that an equivalence relation structure exists. The constructions `ReflexiveRelation.map`, `SymmetricRelation.map` and `TransitiveRelation.map` move a structure along a functor $F$. They need the images `F.map p₁` and `F.map p₂` to be jointly monic, and the last one also needs $F$ to preserve pullbacks.

#### Relations on types

In the category of types, an internal relation is a relation in the usual sense. The type `TypeCat.ROfRel φ` is the subtype of pairs $(x, y)$ with $\varphi(x, y)$, and `TypeCat.p₁OfRel φ` and `TypeCat.p₂OfRel φ` are the two projections. They are jointly monic by `TypeCat.jointlyMono₂`. The library translates in both directions:

| Lean name | Statement |
|---|---|
| `TypeCat.ReflexiveRelation.ofRefl` | a reflexive relation gives an internal reflexive relation |
| `TypeCat.SymmetricRelation.ofSymmetric` | a symmetric relation gives an internal symmetric relation |
| `TypeCat.TransitiveRelation.ofIsTrans` | a transitive relation gives an internal transitive relation |
| `TypeCat.EquivalenceRelation.ofEquivalence` | an equivalence relation gives an internal equivalence relation |
| `TypeCat.refl_of_reflexiveRelation` | an internal reflexive relation gives a reflexive relation |
| `TypeCat.symm_of_symmetricRelation` | an internal symmetric relation gives a symmetric relation |
| `TypeCat.isTrans_of_transitiveRelation` | an internal transitive relation gives a transitive relation |
| `TypeCat.equivalence_of_equivalenceRelation` | an internal equivalence relation gives an equivalence relation |

For the second direction, the relation on $X$ is `TypeCat.Rel.ofPair p₁ p₂`: $x_1$ is related to $x_2$ when some $r$ in $R$ has $p_1(r) = x_1$ and $p_2(r) = x_2$.

#### Kernel pairs and effective relations

Let $f : X \to Y$ be a morphism and let $p_1, p_2 : R \to X$ be a kernel pair of $f$, so that the square with $f$ on both sides is a pullback. Then $p_1, p_2$ is an equivalence relation. This is `IsKernelPair.equivalenceRelation`, and in sets it is the relation "same image under $f$". The proof sketch is direct. The pair is jointly monic because a pullback cone is determined by its two legs. The reflexivity morphism is the lift of the cone $(\mathrm{id}_X, \mathrm{id}_X)$, the symmetry morphism is the lift of $(p_2, p_1)$, and the transitivity morphism is the lift of the two outer legs of a pair of composable elements. Each lift exists because the square is a pullback. The construction also needs a limit pullback cone of $p_2$ and $p_1$ for the transitivity field.

An equivalence relation is effective when it is the kernel pair of a quotient map. The structure `EffectiveEquivalenceRelation p₁ p₂` adds an object `B`, a morphism `π : A ⟶ B`, the property `IsKernelPair π p₁ p₂` and the property `IsPushout p₁ p₂ π π`. So the square is a pullback and a pushout at the same time. Then `EffectiveEquivalenceRelation.isCoequalizer` says that $\pi$ is a coequalizer of $p_1$ and $p_2$, and the instance `instIsRegularEpiπ_1` makes $\pi$ a regular epimorphism. In sets each equivalence relation is effective, with the set of classes as quotient.

The structure `UniversallyEffectiveEquivalenceRelation` also asks that $\pi$ stays an effective epimorphism after each pullback, in the sense of `MorphismProperty.universally`. Effective epimorphisms are the subject of Chapter 5. The class `IsUniversallyEffectiveEquivalenceRelationCategory C` says that each equivalence relation in $C$ is universally effective, by its field `IsUniversallyEffectiveEquivalenceRelationCategory.isUniversallyEffectiveEquivalenceRelation`. This is one of the conditions in the characterization of the categories of sheaves on a site.

#### Gluing data

A topological space can be built from open pieces $U_i$ and identifications of their overlaps. The structure `GlueData C` states this pattern in any category $C$. Its fields are:

1. an index type `GlueData.J` and an object `GlueData.U i` for each index;
2. an object `GlueData.V (i, j)` for each pair, the overlap of $U_i$ with $U_j$ seen from $U_i$, with a monomorphism `GlueData.f i j : V (i, j) ⟶ U i`;
3. transition morphisms `GlueData.t i j : V (i, j) ⟶ V (j, i)`;
4. a morphism `GlueData.t' i j k` between triple overlaps, which are pullbacks of `f i j` and `f i k`.

The conditions are `GlueData.f_id`, which makes `f i i` an isomorphism, `GlueData.t_id`, which makes `t i i` the identity, `GlueData.t_fac`, which says that `t'` restricts `t`, and the cocycle condition `GlueData.cocycle`. The last one says that `t' i j k ≫ t' j k i ≫ t' k i j` is the identity on the triple overlap. From these the library proves `GlueData.t_inv`: the transition morphisms `t i j` and `t j i` are inverse, so each `t i j` is an isomorphism, by the instance `GlueData.t_isIso`.

**Definition (Glued object).** For gluing data $(U_i, V_{ij}, f_{ij}, t_{ij})$, the glued object $X$ is the colimit of the diagram with the two maps $f_{ij}$ and $f_{ji} \circ t_{ij}$ from $V_{ij}$ to $U_i$ and $U_j$. Its colimit maps $\iota_i : U_i \to X$ are the inclusions of the pieces, and $\iota_i \circ f_{ij} = \iota_j \circ f_{ji} \circ t_{ij}$. For open pieces of topological spaces, $X$ is the space glued along the overlaps.

The multispan index `GlueData.diagram` has the objects $V_{ij}$ on the left, the objects $U_i$ on the right, and the two maps $f_{ij}$ and $t_{ij} \gg f_{ji}$ from $V_{ij}$. Its multicoequalizer is `GlueData.glued`, and `GlueData.ι i : D.U i ⟶ D.glued` are the inclusions. The relation `GlueData.glue_condition` says that the two routes from $V_{ij}$ to the glued object agree. The morphism `GlueData.π` from the coproduct `GlueData.sigmaOpens` of the pieces is an epimorphism, by `GlueData.π_epi`.

The structure `GlueData'` asks for the overlaps only for $i \neq j$, which is the form of most examples. The construction `GlueData.ofGlueData'` fills in $V_{ii} = U_i$ and the missing transition morphisms.

#### Functors and gluing

A functor $F : C \to C'$ that preserves the pullbacks of the overlaps sends gluing data to gluing data, by `GlueData.mapGlueData`. The isomorphism `GlueData.diagramIso` compares the image of the diagram with the diagram of the image. When $F$ also preserves the multicoequalizer, `GlueData.gluedIso` is an isomorphism from `F.obj D.glued` to the glued object of the image, and `GlueData.ι_gluedIso_hom` says that it is compatible with the inclusions.

This gives a result about elements. Let $F : C \to \mathrm{Type}$ preserve the glued colimit and the pullbacks of the overlaps. Then each element of `F.obj D.glued` comes from some piece, by `GlueData.ι_jointly_surjective`. For gluing data in types this is `GlueData.types_ι_jointly_surjective`, and `GlueData.types_π_surjective` says that $\pi$ is surjective. The overlaps are also recovered from the glued object. The pullback cone `GlueData.vPullbackCone i j` has point $V_{ij}$ over the two inclusions, and `GlueData.vPullbackConeIsLimitOfMap` proves it a limit when a functor $F$ preserves the gluing, reflects this pullback, and the same cone for the image gluing data is a limit. The topological gluing of Volume 13 uses this to prove that the glued pieces meet along the $V_{ij}$.

#### Filtrations and filtered objects

Let $I$ be a category and $X$ an object of $C$. The structure `Filtration X I` is a functor `I ⥤ MonoOver X` in its field `Filtration.toMonoOver`. So each index $i$ gives a subobject `Filtration.obj F i` of $X$, and each morphism $i \to j$ gives an inclusion of subobjects. Subobjects and the category `MonoOver X` are the subject of Chapter 9. The functor `Filtration.diagram` forgets the inclusions into $X$, and `Filtration.ι` is the natural transformation from it to the constant functor at $X$. Each of its components is a monomorphism, by the instance `Filtration.instMonoAppι`. An increasing filtration of a module by submodules is the case $I = \mathbb{N}$.

The structure `FilteredObject C I` has an object `FilteredObject.X` and a filtration `FilteredObject.filtration` of it. A morphism of `FilteredObject.Hom` has a morphism of the underlying objects and a natural transformation of the filtration diagrams, compatible with the inclusions by `FilteredObject.Hom.comm`. Since the inclusions are monomorphisms, a morphism is determined by its underlying morphism, by `FilteredObject.hom_ext`. The constructors `FilteredObject.homMk` and `FilteredObject.isoMk` take a family of morphisms of the steps, not a natural transformation, and prove the naturality. The functor `FilteredObject.forget` keeps the underlying object.

A morphism $f : F \to G$ is *strict* when each step of $F$ is the inverse image of the step of $G$: the class `FilteredObject.IsStrictHom f` asks that each square from the step $F_i$ to $X$, over $G_i$ to $Y$, is a pullback. The instances `FilteredObject.instIsStrictHomId` and `FilteredObject.instIsStrictHomComp` say that identities and composites of strict morphisms are strict, the second by pasting of pullback squares. The morphism property `FilteredObject.isStrictHom C I` collects the strict morphisms, and it is multiplicative by `FilteredObject.instIsMultiplicativeIsStrictHom`.

#### Common errors

1. `TransitiveRelation p₁ p₂` takes a pullback cone of `p₂` and `p₁`, in this order: the point is the object of pairs whose second coordinate of the first element is the first coordinate of the second element. A cone of `p₁` and `p₂` gives a type error.
2. `IsKernelPair.equivalenceRelation` needs a limit pullback cone as an explicit argument for the transitivity field. The class `IsEquivalenceRelation` is a proposition, and a proof that needs the morphisms `r`, `s` and `t` must use the structure `EquivalenceRelation`.
3. `GlueData.glued` exists only under `HasMulticoequalizer D.diagram`. A lemma about the glued object of the image under a functor needs that the functor preserves this colimit and the pullbacks of the overlaps, which are separate instances.

### Exercises

1. (A) Show that the identity pair `𝟙 X, 𝟙 X` is an internal equivalence relation on $X$ in any category.
2. (A) Show that in the category of types the pair of projections of $X \times X$ is an equivalence relation, and find its quotient.
3. (B) Prove that a kernel pair of a morphism $f$ is jointly monic, and construct the symmetry morphism.
4. (B) Show that an effective equivalence relation in the category of types is the kernel pair of the map to the set of classes.
5. (B) Describe gluing data with two pieces $U_1$ and $U_2$ in the category of sets, and show that the glued set is the pushout of $U_1 \leftarrow V_{12} \to U_2$.
6. (C) Show that a morphism of filtered objects with an isomorphism as underlying morphism is strict if and only if it is an isomorphism of filtered objects.

### Reference

<?reference?>
