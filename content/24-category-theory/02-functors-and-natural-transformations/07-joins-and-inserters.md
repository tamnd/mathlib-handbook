---
title: Joins of categories and inserter categories
kind: api
modules:
  - Mathlib.CategoryTheory.Join.Basic
  - Mathlib.CategoryTheory.Join.Sum
  - Mathlib.CategoryTheory.Join.Opposites
  - Mathlib.CategoryTheory.Join.Final
  - Mathlib.CategoryTheory.Join.Pseudofunctor
  - Mathlib.CategoryTheory.Inserter.Basic
  - Mathlib.CategoryTheory.Inserter.Limits
explains:
  E2: [CategoryTheory.Join, CategoryTheory.Join.edge, CategoryTheory.Join.mkFunctor, CategoryTheory.Join.opEquiv, CategoryTheory.Join.structuredArrowEquiv, CategoryTheory.Inserter, CategoryTheory.Inserter.τ, CategoryTheory.Inserter.isIso_iff, CategoryTheory.Inserter.hasLimitsOfShape, CategoryTheory.Inserter.proj]
  E1: auto
lower:
  CategoryTheory.Inserter.proj: "the forgetful functor of the inserter category CategoryTheory.Inserter, one part of its universal cone"
  CategoryTheory.Inserter.τ: "the universal 2-cell of the inserter category CategoryTheory.Inserter; its naturality is the definition of a morphism of the inserter"
families: []
requires: [V24.C01]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Joins of categories and inserter categories

### Overview

Chapter 1 builds new categories from old ones: the opposite category, the product $C \times D$ and the sum $C \oplus D$. This section describes two more constructions of the same kind. The join $C \star D$ puts $C$ before $D$: it is the sum $C \oplus D$ with one new morphism from each object of $C$ to each object of $D$. The join of a category with the terminal category adds a terminal object, and the join of the terminal category with a category adds an initial object. So the cones of Chapter 4 are functors out of a join. The join of two ordinals as orders is their ordinal sum.

The inserter category of two parallel functors $F, G : C \to D$ has as objects the pairs of an object $X$ of $C$ and a morphism $F(X) \to G(X)$. The algebras of an endofunctor $T$ form the inserter of $T$ and the identity functor. The section describes both constructions, their universal properties as far as the library states them, and their interaction with limits. The section needs the functors and the natural transformations of Sections 1 and 2.

### The library around it

#### The join of two categories

The type `Join C D` is an inductive type with two constructors: `Join.left c` for an object $c$ of $C$ and `Join.right d` for an object $d$ of $D$. The notation `C ⋆ D` stands for it. The type of morphisms `Join.Hom` is defined by cases:

1. from `left c` to `left c'`: the morphisms $c \to c'$ of $C$;
2. from `right d` to `right d'`: the morphisms $d \to d'$ of $D$;
3. from `left c` to `right d`: one morphism, `Join.edge c d`;
4. from `right d` to `left c`: no morphism.

The composition `Join.comp` and the identities `Join.id` follow these cases, and the axioms hold because a composite that passes through the edges is again the unique edge. The functors `Join.inclLeft C D` and `Join.inclRight C D` include $C$ and $D$. Both are fully faithful, by `Join.inclLeftFullyFaithful` and `Join.inclRightFullyFaithful`. The edges form a natural transformation `Join.edgeTransform` between the two functors $C \times D \to C \star D$ that go through the projections and the two inclusions.

The principle `Join.homInduction` proves a statement for each morphism of the join from the three cases of morphisms: those of $C$, those of $D$ and the edges. The lemma `Join.natTrans_ext` says that two natural transformations between functors out of the join are equal when they agree after each inclusion.

#### Functors out of a join

A functor $C \star D \to E$ is a functor $F : C \to E$, a functor $G : D \to E$, and a morphism $F(c) \to G(d)$ for each pair, natural in both variables. The library builds the functor from this data with `Join.mkFunctor F G α`, where `α` is a natural transformation from `Prod.fst C D ⋙ F` to `Prod.snd C D ⋙ G` on $C \times D$. The lemma `Join.mkFunctor_map_edge` says that the edge from $c$ to $d$ goes to the component of $\alpha$ at $(c, d)$. Each functor out of the join is of this form, by `Join.isoMkFunctor`. The isomorphisms `Join.mkFunctorLeft` and `Join.mkFunctorRight` compute the restrictions to $C$ and $D$.

A natural transformation between two functors out of the join is given by its two restrictions, if they are compatible with the edges: this is `Join.mkNatTrans`, and `Join.mkNatIso` is the form for isomorphisms. A cone over a diagram $K : J \to E$ with vertex $X$ is a functor from the join of the terminal category and $J$ to $E$, so these constructors express the cones of Chapter 4 as functors.

#### Functoriality and the sum

The join is functorial in both variables. A pair of functors $F_l : C \to E$ and $F_r : D \to E'$ gives `Join.mapPair F_l F_r : C ⋆ D ⥤ E ⋆ E'`. The isomorphisms `Join.mapPairId` and `Join.mapPairComp` give the functoriality up to isomorphism, and `Join.mapWhiskerLeft` and `Join.mapWhiskerRight` act on natural transformations, with the exchange law `Join.mapWhisker_exchange`. An equivalence on each side gives an equivalence of joins, `Join.mapPairEquiv`, and the instance `Join.isEquivalenceMapPair` says the same for functors.

The module `Mathlib.CategoryTheory.Join.Pseudofunctor` packs this functoriality into the pseudofunctors `Join.pseudofunctorLeft D` and `Join.pseudofunctorRight C` from `Cat` to `Cat`, which send $C$ to $C \star D$ and $D$ to $C \star D$. A pseudofunctor is a functor between bicategories that respects composition up to coherent isomorphism. Chapter 10 treats bicategories.

The module `Mathlib.CategoryTheory.Join.Sum` compares the join with the sum. The functor `Join.fromSum C D : C ⊕ D ⥤ C ⋆ D` is the identity on objects and on the morphisms of $C$ and of $D$. The isomorphisms `Join.inlCompFromSum` and `Join.inrCompFromSum` say that it restricts to the two inclusions.

#### Opposites and final functors

Reversing the arrows of a join reverses the order of the two factors. The equivalence `Join.opEquiv C D : (C ⋆ D)ᵒᵖ ≌ Dᵒᵖ ⋆ Cᵒᵖ` states this. An edge from $c$ to $d$ in the join becomes an edge from $d$ to $c$ in the opposite, which is an edge of $D^{op} \star C^{op}$. The isomorphisms `Join.inclLeftCompOpEquivInverse` and `Join.inclRightCompOpEquivInverse` describe how the inclusions pass through the equivalence.

The module `Mathlib.CategoryTheory.Join.Final` computes two comma categories. For an object $c$ of $C$, `Join.structuredArrowEquiv C D c` identifies the morphisms from `left c` to the image of `Join.inclRight` with $D$ itself: there is exactly one edge from $c$ to each $d$. Dually, `Join.costructuredArrowEquiv` identifies the morphisms from the image of `Join.inclLeft` into `right d` with $C$. A functor is final when its comma categories of this form are connected, and this gives the instance `Join.instFinalInclRightOfIsConnected`: when $D$ is connected, the inclusion of $D$ into the join is final. So a colimit over $C \star D$ is a colimit over $D$ when $D$ is connected. The instance `Join.instInitialInclLeftOfIsConnected` is the dual for limits.

#### Inserter categories

Let $F, G : C \to D$ be two functors. The structure `Inserter F G` has a field `obj` in $C$ and a field `hom : F.obj obj ⟶ G.obj obj`. A morphism of the inserter is a morphism $f$ of $C$ that makes the square commute: `Inserter.comm` says that `F.map f.hom ≫ y.hom = x.hom ≫ G.map f.hom`. Two morphisms are equal when their underlying morphisms are equal, by `Inserter.hom_ext`.

**Definition (Projection and 2-cell of the inserter).** The *projection* $\pi : \mathrm{Ins}(F, G) \to C$ sends an object $(c, h)$, with $h : F(c) \to G(c)$, to $c$, and a morphism to its underlying morphism of $C$. The *universal 2-cell* $\tau : F \circ \pi \to G \circ \pi$ has the component $h$ at $(c, h)$. It is natural: for a morphism $f : (c, h) \to (c', h')$ the naturality square is $h' \circ F(f) = G(f) \circ h$, which is the condition on $f$ in the definition of a morphism of the inserter.

The functor `Inserter.proj F G` forgets the structure morphism, and `Inserter.τ F G` is the natural transformation from `proj ⋙ F` to `proj ⋙ G` whose component at an object is its field `hom`. This pair is universal among a functor $P$ to $C$ with a transformation $P \gg F \to P \gg G$, which is the reason for the name: the inserter inserts a 2-cell between $F$ and $G$. The library states the objects and the morphisms of this universal property, but not yet the universal property as a bicategorical limit.

An isomorphism of the inserter is a morphism whose underlying morphism is an isomorphism, by `Inserter.isIso_iff`. The proof is short. If $f$ has an inverse $g$ in $C$, then $g$ makes the square commute too: compose the square for $f$ with $F(g)$ on the left and $G(g)$ on the right, and cancel. So $g$ is a morphism of the inserter and the inverse of $f$ there. The constructor `Inserter.mkIso` builds an isomorphism from an isomorphism of $C$ and the condition on the squares.

#### Limits in inserters

Limits in an inserter are computed in $C$ when $G$ preserves them. Let $K : J \to \mathrm{Inserter}(F, G)$ be a diagram, and let $L$ be a limit of $K \gg \mathrm{proj}$ in $C$. The maps $F(L) \to F(K_j) \to G(K_j)$ form a cone over $K \gg \mathrm{proj} \gg G$. If $G$ preserves the limit, then $G(L)$ is the limit of this diagram, and the cone gives a morphism $F(L) \to G(L)$. This is the construction `Inserter.coneOfPreserves`, and `Inserter.isLimitConeOfPreserves` proves that it is a limit.

| Lean name | Statement |
|---|---|
| `Inserter.hasLimit` | $K$ has a limit when $K \gg \mathrm{proj}$ has one that $G$ preserves |
| `Inserter.hasLimitsOfShape` | the inserter has limits of shape $J$ when $C$ has them and $G$ preserves them |
| `Inserter.preservesLimitsOfShape_proj` | the projection preserves these limits |
| `Inserter.reflectsLimitsOfShape_proj` | the projection reflects them |
| `Inserter.coconeOfPreserves` | the dual construction for colimits, when $F$ preserves them |
| `Inserter.hasColimitsOfShape` | the inserter has colimits of shape $J$ when $C$ has them and $F$ preserves them |

The asymmetry is the point to remember: limits need $G$ and colimits need $F$. For the algebras of an endofunctor $T$, the inserter of $T$ and the identity, the second functor is the identity. So the forgetful functor of the algebras creates all limits, and the colimits that $T$ preserves. Chapter 6 describes the module `Mathlib.CategoryTheory.Endofunctor.Algebra`, which defines these algebras directly and not as an inserter.

#### Common errors

1. There is no morphism from `Join.right d` to `Join.left c`. A proof by cases on a morphism of the join must treat only the three cases of `Join.homInduction`.
2. The functor `Join.mkFunctor F G α` needs `α` as a natural transformation on $C \times D$, written with `Prod.fst C D ⋙ F` and `Prod.snd C D ⋙ G`, not as a family of morphisms.
3. For limits in `Inserter F G`, the hypothesis is that $G$ preserves the limit, and for colimits that $F$ preserves the colimit. Swapping the two gives an instance search failure.

### Exercises

1. (A) Describe the join of the terminal category with itself, and show that it is the category of the order $0 < 1$.
2. (A) Show that the join of a category $C$ and the terminal category has a terminal object.
3. (B) Show that the functors out of $\mathbf{1} \star J$ into $E$ correspond to the cones over functors $J \to E$.
4. (B) Show that the inserter of a functor $T : C \to C$ and the identity functor of $C$ is the category of $T$-algebras.
5. (B) Prove that the inserter of two functors $F, G : C \to D$ has a terminal object when $C$ has one and $G$ sends it to a terminal object of $D$.
6. (C) Show that the join of two posets, seen as categories, is the poset of their ordinal sum, and deduce that the join is associative up to isomorphism for posets.

### Reference

<?reference?>
