---
title: Pullback cones, chosen pullbacks and the diagonal
kind: api
modules:
  - Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan
  - Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackCone
  - Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
  - Mathlib.CategoryTheory.Limits.Shapes.Pullback.Assoc
  - Mathlib.CategoryTheory.Limits.Shapes.Pullback.ChosenPullback
  - Mathlib.CategoryTheory.Limits.Constructions.Pullbacks
  - Mathlib.CategoryTheory.Limits.Shapes.Diagonal
  - Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equifibered
  - Mathlib.CategoryTheory.Limits.Shapes.Pullback.EquifiberedLimits
explains:
  E2: [CategoryTheory.Limits.PullbackCone.IsLimit.mk, CategoryTheory.Limits.pullbackAssoc, CategoryTheory.Limits.pullback.diagonal, CategoryTheory.Limits.pullback.isIso_diagonal_iff, CategoryTheory.Limits.hasPullbacks_of_hasBinaryProducts_of_hasEqualizers, CategoryTheory.NatTrans.Equifibered]
  E1: auto
families: []
requires: [V24.C01, V24.C02, V24.C03]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Pullback cones, chosen pullbacks and the diagonal

### Overview

Section 2 defines the pullback as a limit of a cospan, and the previous section gives the predicate `IsPullback` for a square. This section explains the layer under both: the index categories `WalkingCospan` and `WalkingSpan`, the diagrams `cospan f g` and `span f g`, the cones `PullbackCone f g` and the tools to prove that a cone is a limit. It then treats the pullbacks along an isomorphism, the associativity of iterated pullbacks, the structure `ChosenPullback` that packs a pullback as data, the construction of pullbacks from products and equalizers, and the diagonal $X \to X \times_Y X$ of a morphism.

The diagonal is the tool of algebraic geometry for the separation axioms: a morphism of schemes is separated when its diagonal is a closed immersion. The categorical part, which this section treats, is the statement that $f$ is a monomorphism if and only if its diagonal is an isomorphism.

### The library around it

#### The walking cospan and its diagrams

The category `WalkingCospan` has three objects `WalkingCospan.left`, `WalkingCospan.right` and `WalkingCospan.one`, and two maps `WalkingCospan.Hom.inl` and `WalkingCospan.Hom.inr` into `one`, besides the identities. A functor out of it is a cospan $X \to Z \leftarrow Y$, and `cospan f g` builds it from $f : X \to Z$ and $g : Y \to Z$. The dual category `WalkingSpan` has the objects `WalkingSpan.zero`, `WalkingSpan.left` and `WalkingSpan.right`, and `span f g` builds the span $X \leftarrow Z \to Y$. Each hom type of the two shapes is a subsingleton, by the instance `WalkingCospan.instSubsingletonHom`.

The simp lemmas `cospan_left`, `cospan_right`, `cospan_one`, `cospan_map_inl` and `cospan_map_inr` compute the diagram on objects and maps. Each functor from the walking cospan is isomorphic to the cospan of its two maps, by `diagramIsoCospan`. An isomorphism of cospans is built from three isomorphisms of objects and two commuting squares with `cospanExt`, or with `cospanIsoMk`. A functor $F$ sends a cospan to a cospan, and `cospanCompIso` identifies `cospan f g ⋙ F` with `cospan (F.map f) (F.map g)`. This isomorphism is the bridge used by every result on the preservation of pullbacks.

#### Pullback cones

A cone over `cospan f g` is a `PullbackCone f g`. It is an abbreviation for `Cone (cospan f g)`, so the whole API of cones applies. The two legs are `PullbackCone.fst` and `PullbackCone.snd`, and `PullbackCone.condition` says that `t.fst ≫ f = t.snd ≫ g`. The leg to the corner `one` is determined: `PullbackCone.condition_one` says that it is `t.fst ≫ f`. To build a cone, use `PullbackCone.mk fst snd eq`. The lemmas `PullbackCone.mk_fst` and `PullbackCone.mk_snd` compute its legs, and `PullbackCone.eta` says that each cone is isomorphic to the cone made from its legs.

A limit structure on a pullback cone has three tools.

| Lean name | Statement |
|---|---|
| `PullbackCone.IsLimit.mk` | a limit from a lift, its two equations, and uniqueness |
| `PullbackCone.isLimitAux` | the same, with the lift given for each cone |
| `PullbackCone.isLimitAux'` | a limit from a lift that comes with its two equations and uniqueness |
| `PullbackCone.IsLimit.lift` | the map from $W$ into the cone point, given $h \circ f = k \circ g$ |
| `PullbackCone.IsLimit.hom_ext` | two maps into a limit point agree when they agree after `fst` and `snd` |
| `PullbackCone.flipIsLimit` | the flipped cone over `cospan g f` is a limit |
| `PullbackCone.mkSelfIsLimit` | the cone made from the legs of a limit is a limit |

The constructor `PullbackCone.IsLimit.mk` is the usual way to prove that a square is a pullback in a concrete category: give the map from a cone, and check two equations and uniqueness. The uniqueness part needs only the two projections, because the third leg is determined. The pushout side has the same names with `PushoutCocone`, `PushoutCocone.inl`, `PushoutCocone.inr`, `PushoutCocone.IsColimit.mk` and `PushoutCocone.IsColimit.desc`. A commutative square `CommSq f g h i` gives the cone `CommSq.cone` and the cocone `CommSq.cocone`.

#### Pullbacks along an isomorphism

If $f : X \to Z$ is an isomorphism, then $Y$ with the maps $g \circ f^{-1}$ and the identity is a pullback of $f$ and $g$. The cone is `pullbackConeOfLeftIso f g` and the proof is `pullbackConeOfLeftIsoIsLimit`. So the pullback exists, `hasPullback_of_left_iso`, and the projection `pullback.snd f g` is an isomorphism, the instance `pullback_snd_iso_of_left_iso`. The right forms and the pushout forms have the expected names, for example `pullback_fst_iso_of_right_iso` and `pushout_inr_iso_of_left_iso`.

#### Associativity

Let $f_1 : X_1 \to Y_1$, $f_2 : X_2 \to Y_1$, $f_3 : X_2 \to Y_2$ and $f_4 : X_3 \to Y_2$. There are two ways to build an object over $X_1, X_2, X_3$. One can first pull back $f_1$ and $f_2$, then pull back $f_3 \circ p_2$ and $f_4$. Or one can first pull back $f_3$ and $f_4$, then pull back $f_1$ and $f_2 \circ q_1$. The isomorphism `pullbackAssoc` identifies the two results:
$$(X_1 \times_{Y_1} X_2) \times_{Y_2} X_3 \cong X_1 \times_{Y_1} (X_2 \times_{Y_2} X_3).$$
The proof is the pasting lemma of the previous section, applied twice: both objects are a limit of the same zigzag diagram $X_1 \to Y_1 \leftarrow X_2 \to Y_2 \leftarrow X_3$. The lemmas `pullbackAssocIsPullback` and `pullbackPullbackLeftIsPullback` give the limit structures, and `pullbackAssoc_hom_fst` and its variants compute the components. The dual is `pushoutAssoc`.

#### Chosen pullbacks

The class `HasPullback f g` asks that a limit exists, and `pullback f g` takes one by choice. Some constructions need to fix a specific pullback, for example a pullback that is given by an explicit formula. The structure `ChosenPullback f₁ f₂` of `Mathlib.CategoryTheory.Limits.Shapes.Pullback.ChosenPullback` holds an object `ChosenPullback.pullback`, two projections `ChosenPullback.p₁` and `ChosenPullback.p₂`, the condition, a proof `ChosenPullback.isLimit` that the cone is a limit, and the map `ChosenPullback.p` to the base. The lemma `ChosenPullback.isPullback` states the square with the predicate of the previous section. The structure `ChosenPullback.LiftStruct` packs a lift into the chosen pullback with its equations, and `ChosenPullback₃` packs a triple fibre product $X_1 \times_S X_2 \times_S X_3$ with the three projections `ChosenPullback₃.p₁₂`, `ChosenPullback₃.p₁₃` and `ChosenPullback₃.p₂₃`.

#### Pullbacks from products and equalizers

The pullback of $f : X \to Z$ and $g : Y \to Z$ is the equalizer of the two maps $f \circ p_1$ and $g \circ p_2$ from $X \times Y$ to $Z$. The module `Mathlib.CategoryTheory.Limits.Constructions.Pullbacks` makes this a theorem: `hasLimit_cospan_of_hasLimit_pair_of_hasLimit_parallelPair` for one cospan, and `hasPullbacks_of_hasBinaryProducts_of_hasEqualizers` for all of them. The dual is `hasPushouts_of_hasBinaryCoproducts_of_hasCoequalizers`. In sets this is the familiar description $X \times_Z Y = \{(x, y) \in X \times Y : f(x) = g(y)\}$.

#### The diagonal of a morphism

Let $f : X \to Y$ and suppose that the pullback of $f$ along itself exists. The object `pullback.diagonalObj f` is $X \times_Y X$, and the diagonal `pullback.diagonal f` is the map $X \to X \times_Y X$ with both projections equal to the identity: `pullback.diagonal_fst` and `pullback.diagonal_snd`. It is a split monomorphism, by the instance `pullback.instIsSplitMonoDiagonal`, with the first projection as a retraction.

**Proposition.** The diagonal of $f$ is an isomorphism if and only if $f$ is a monomorphism.

*Proof.* If $f$ is monic and $a, b : W \to X$ satisfy $f a = f b$, then $a = b$. So the two projections $X \times_Y X \to X$ agree, and the diagonal is an inverse to either of them. Conversely, suppose the diagonal $\delta$ is an isomorphism. Let $a, b : W \to X$ with $f a = f b$, and let $u : W \to X \times_Y X$ be the induced map. Then $u = \delta v$ for $v = \delta^{-1} u$, so $a = p_1 u = v$ and $b = p_2 u = v$. $\square$

In Lean the statement is `pullback.isIso_diagonal_iff`, and the instance `pullback.instIsIsoDiagonalOfMono` gives one direction for type class search. The projections from $X \times_Y X$ form a kernel pair of $f$, `pullback.diagonal_isKernelPair`. The other results of the module compute diagonals of composites and of pullbacks: `pullback.comp_diagonal` and `pullback.diagonal_comp` for a composite, `pullbackDiagonalMapIso` for the pullback of a diagonal along a map, and `pullbackFstFstIso` for an iterated pullback. The dual notion is `pushout.codiagonal`, with `pushout.isIso_codiagonal_iff` for epimorphisms.

#### Equifibered transformations

A natural transformation $\alpha : F \to G$ between functors $J \to C$ is *equifibered* when each naturality square
$$\begin{array}{ccc} F(i) & \to & F(j) \\ \downarrow & & \downarrow \\ G(i) & \to & G(j) \end{array}$$
is a pullback square. The property `NatTrans.Equifibered` is a `MorphismProperty` of the functor category. It holds for every transformation between functors on a discrete category, `NatTrans.Equifibered.of_discrete`, for isomorphisms, `NatTrans.Equifibered.of_isIso`, and it is stable under composition, `NatTrans.Equifibered.comp`, by the pasting lemma. It is stable under whiskering, and the dual `NatTrans.Coequifibered` asks for pushout squares. Equifibered transformations are the input of the van Kampen condition on colimits. The module `Mathlib.CategoryTheory.Limits.Shapes.Pullback.EquifiberedLimits` adds two closure instances: in the over category of a functor $F : C \to D$, the objects $G \to F$ that are equifibered are closed under limits of each shape $J$ when $D$ has coproducts indexed by the hom sets of $C$. The dual instance treats colimits in the under category.

#### Common errors

1. `PullbackCone f g` is an abbreviation for a cone over `cospan f g`. The point of a cone is `t.pt`, not a field of the pullback cone. Rewrite with `PullbackCone.mk_pt` after `PullbackCone.mk`.
2. `pullback.diagonal f` needs `HasPullback f f`. A lemma about the diagonal of a composite needs the instance for each map that appears, and type class search does not always find it from `HasPullbacks C` in a general statement.
3. `ChosenPullback.pullback` and `pullback f g` are different objects. They are isomorphic through `ChosenPullback.isLimit`, but a rewrite does not move from one to the other.

### Exercises

1. (A) Prove with `PullbackCone.IsLimit.mk` that in the category of sets the subset $\{(x, y) : f(x) = g(y)\}$ of $X \times Y$ is a pullback.
2. (A) Show that the pullback of an identity map $1_Z$ along $g : Y \to Z$ is $Y$, and compare with `pullbackConeOfLeftIso`.
3. (B) Prove that the diagonal $X \to X \times_Y X$ is a split monomorphism.
4. (B) Prove `pullback.isIso_diagonal_iff` in the category of sets directly: $f$ is injective if and only if the diagonal of $X \times_Y X$ is all of $X \times_Y X$.
5. (B) Show that a natural transformation between functors from a discrete category is equifibered.
6. (C) Prove the associativity isomorphism of iterated pullbacks from the pasting lemma, without the universal property of the zigzag diagram.

### Reference

<?reference?>
