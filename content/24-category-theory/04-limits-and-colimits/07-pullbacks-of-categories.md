---
title: Pullbacks of categories
kind: api
modules:
  - Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
  - Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.CatCospanTransform
explains:
  E2: [CategoryTheory.Limits.CategoricalPullback, CategoryTheory.Limits.CategoricalPullback.functorEquiv, CategoryTheory.Limits.CategoricalPullback.isIso_iff, CategoryTheory.Limits.CatCospanTransform, CategoryTheory.Limits.CategoricalPullback.catCommSq]
  E1: auto
lower:
  CategoryTheory.Limits.CategoricalPullback.catCommSq: "the canonical square of the categorical pullback CategoryTheory.Limits.CategoricalPullback as a CatCommSq; its naturality is the condition on the morphisms of the pullback"
families: []
requires: [V24.C01, V24.C02, V24.C03]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Pullbacks of categories

### Overview

The category `Cat` of small categories has pullbacks, and Section 2 computes them like pullbacks of sets: the pullback of $F : A \to B$ and $G : C \to B$ has the pairs $(a, c)$ with $F(a) = G(c)$. This strict pullback asks for an equality of objects of $B$. Equality of objects is not invariant under equivalence of categories, so the strict pullback does not behave well: replacing $A$ by an equivalent category can change it beyond equivalence.

The *categorical pullback*, also called the pseudo-pullback or iso-comma category, replaces the equality by a chosen isomorphism $F(a) \cong G(c)$. Its universal property is 2-categorical: functors into it correspond, up to natural isomorphism, to pairs of functors with a natural isomorphism between their images in $B$. This section explains the category `CategoricalPullback F G`, its universal property `CategoricalPullback.functorEquiv`, and the morphisms of categorical cospans `CatCospanTransform`, which make the construction functorial.

### The library around it

#### The category of the categorical pullback

Let $F : A \to B$ and $G : C \to B$ be functors. An object of `CategoricalPullback F G` is a triple: an object `fst` of $A$, an object `snd` of $C$, and an isomorphism `iso : F.obj fst ≅ G.obj snd`. The constructor is `CategoricalPullback.mk`, and the three fields are `CategoricalPullback.fst`, `CategoricalPullback.snd` and `CategoricalPullback.iso`. A morphism $x \to y$, the structure `CategoricalPullback.Hom`, is a pair of morphisms $u : x_A \to y_A$ in $A$ and $v : x_C \to y_C$ in $C$ such that the square
$$\begin{array}{ccc} F(x_A) & \xrightarrow{F(u)} & F(y_A) \\ \downarrow{\scriptstyle x.iso} & & \downarrow{\scriptstyle y.iso} \\ G(x_C) & \xrightarrow{G(v)} & G(y_C) \end{array}$$
commutes. The condition is the field `CategoricalPullback.Hom.w`. Composition is composition in each factor, and the lemmas `CategoricalPullback.comp_fst`, `CategoricalPullback.comp_snd`, `CategoricalPullback.id_fst` and `CategoricalPullback.id_snd` say so. Two morphisms are equal when their two components are equal, `CategoricalPullback.hom_ext`.

**Proposition.** A morphism $(u, v)$ of `CategoricalPullback F G` is an isomorphism if and only if $u$ and $v$ are isomorphisms.

*Proof.* If $(u, v)$ has an inverse $(u', v')$, then $u u' = 1$ and $u' u = 1$ in the first factor, and the same holds for $v$. Conversely, if $u$ and $v$ are isomorphisms, the pair $(u^{-1}, v^{-1})$ is a morphism: its square is the inverse of the square of $(u, v)$, and the inverse of a commutative square of isomorphisms commutes. $\square$

The Lean statement is `CategoricalPullback.isIso_iff`, and the instances `CategoricalPullback.instIsIsoFst` and `CategoricalPullback.instIsIsoSnd` give the easy direction for type class search. An isomorphism of objects is built from two isomorphisms and one compatibility with `CategoricalPullback.mkIso`.

#### The projections and the canonical square

The two projections are the functors `CategoricalPullback.π₁ F G` to $A$ and `CategoricalPullback.π₂ F G` to $C$. The square
$$\begin{array}{ccc} A \times_B C & \xrightarrow{\pi_2} & C \\ \downarrow{\scriptstyle \pi_1} & & \downarrow{\scriptstyle G} \\ A & \xrightarrow{F} & B \end{array}$$
does not commute strictly. It commutes up to the natural isomorphism whose component at $x$ is `x.iso`. The instance `CategoricalPullback.catCommSq` records this as a `CatCommSq`, the class of squares of functors that commute up to a chosen isomorphism.

**Proposition (The canonical square).** The components $x.\mathrm{iso} : F(\pi_1 x) \to G(\pi_2 x)$ form a natural isomorphism $F \circ \pi_1 \cong G \circ \pi_2$.

*Proof.* Each component is an isomorphism by the definition of an object. For a morphism $(u, v) : x \to y$, the naturality square is $y.\mathrm{iso} \circ F(u) = G(v) \circ x.\mathrm{iso}$, and this is the condition `CategoricalPullback.Hom.w` on a morphism. $\square$

#### The universal property

Let $X$ be a category. The category `CategoricalPullback.CatCommSqOver F G X` has as objects the triples $(L, R, e)$ with $L : X \to A$, $R : X \to C$ and a natural isomorphism $e : L \circ F \cong R \circ G$, with the fields `CategoricalPullback.CatCommSqOver.fst`, `CategoricalPullback.CatCommSqOver.snd` and `CategoricalPullback.CatCommSqOver.iso`. A morphism is a pair of natural transformations that is compatible with the two isomorphisms. A functor $J : X \to$ `CategoricalPullback F G` gives such a triple, $(J \circ \pi_1, J \circ \pi_2, e)$, and this assignment is the functor `CategoricalPullback.toCatCommSqOver`. Its inverse direction is `CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback`.

**Theorem.** The functor `CategoricalPullback.toCatCommSqOver` is an equivalence of categories
$$\mathrm{Fun}(X, A \times_B C) \simeq \mathrm{CatCommSqOver}(F, G, X).$$

This is `CategoricalPullback.functorEquiv F G X`. It is the form of a 2-categorical limit: a "map" into the categorical pullback is a 2-commutative square, and maps agree up to isomorphism when their squares do. The proof is a direct construction. A triple $(L, R, e)$ gives the functor $x \mapsto (L(x), R(x), e_x)$, and the unit and the counit are built from identity morphisms in each component. Two consequences are used in practice.

1. `CategoricalPullback.mkNatIso` builds a natural isomorphism of two functors $J, K : X \to A \times_B C$ from isomorphisms $J \circ \pi_1 \cong K \circ \pi_1$ and $J \circ \pi_2 \cong K \circ \pi_2$ that are compatible with the squares.
2. `CategoricalPullback.natTrans_ext` says that two natural transformations into the categorical pullback are equal when their two projections are equal.

The category `CatCommSqOver F G X` depends on $X$ and on the cospan. The functors `CategoricalPullback.CatCommSqOver.precompose` and `CategoricalPullback.CatCommSqOver.transform` change $X$ and the cospan, and the isomorphisms `CategoricalPullback.CatCommSqOver.precomposeObjComp` and `CategoricalPullback.CatCommSqOver.transformObjComp` show that they are compatible with composition, up to coherent isomorphism.

#### Morphisms of cospans of categories

A categorical cospan is a pair $F : A \to B$, $G : C \to B$. A morphism from $(F, G)$ to $(F', G')$, the structure `CatCospanTransform F G F' G'` of `Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.CatCospanTransform`, has three functors `CatCospanTransform.left`, `CatCospanTransform.base` and `CatCospanTransform.right`, from $A, B, C$ to $A', B', C'$, and two `CatCommSq` instances `CatCospanTransform.squareLeft` and `CatCospanTransform.squareRight` for the two squares:
$$\begin{array}{ccccc} A & \xrightarrow{F} & B & \xleftarrow{G} & C \\ \downarrow & & \downarrow & & \downarrow \\ A' & \xrightarrow{F'} & B' & \xleftarrow{G'} & C' \end{array}$$
The identity transformation is `CatCospanTransform.id` and the composite is `CatCospanTransform.comp`. A 2-morphism between two transformations, `CatCospanTransformMorphism`, is a triple of natural transformations on the three columns compatible with the squares. These 2-morphisms make `CatCospanTransform F G F' G'` a category, the instance `CatCospanTransform.category`, and an isomorphism of transformations is built with `CatCospanTransform.mkIso`.

The composition of transformations is associative and unital only up to isomorphism. The isomorphisms `CatCospanTransform.associator`, `CatCospanTransform.leftUnitor` and `CatCospanTransform.rightUnitor` express this, with whiskering `CatCospanTransformMorphism.whiskerLeft` and `CatCospanTransformMorphism.whiskerRight`. So the cospans of categories and these transformations behave like a bicategory. The functor `CategoricalPullback.CatCommSqOver.transform` uses a transformation to move a 2-commutative square over one cospan to a square over the other.

#### Common errors

1. `CategoricalPullback F G` is not the strict pullback of `Cat`. An object holds an isomorphism `iso`, not an equality, so a proof must keep track of it in each square.
2. The square of the projections commutes only up to isomorphism. A rewrite with `F.obj (x.fst) = G.obj (x.snd)` is not available; use the instance `CategoricalPullback.catCommSq` and its isomorphism.
3. `CategoricalPullback.functorEquiv` is an equivalence of categories, not an equality of types. Two functors into the categorical pullback with the same projections are isomorphic, but they need not be equal.

### Exercises

1. (A) Describe the categorical pullback of $F : A \to B$ along the identity of $B$, and show that it is equivalent to $A$.
2. (A) Prove from `CategoricalPullback.isIso_iff` that a morphism $(u, v)$ with $u$ and $v$ identities is an isomorphism.
3. (B) Let $B$ be the category with one object and morphism group $G$, and let $A = C$ be the category with one object and only the identity. Compute the categorical pullback of the two inclusions and compare it with the strict pullback.
4. (B) Show that if $F' \simeq F$ by a natural isomorphism, then the categorical pullbacks of $(F, G)$ and $(F', G)$ are equivalent. Explain why the strict pullbacks need not be.
5. (C) Prove that if $G$ is an equivalence of categories, then the projection $\pi_1$ from the categorical pullback of $F$ and $G$ is an equivalence.

### Reference

<?reference?>
