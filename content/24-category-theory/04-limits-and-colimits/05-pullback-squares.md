---
title: Pullback squares and the pasting lemma
kind: api
modules:
  - Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
  - Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
  - Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.BicartesianSq
  - Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
  - Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
  - Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
  - Mathlib.CategoryTheory.Limits.Preserves.Shapes.Square
  - Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equalizer
  - Mathlib.CategoryTheory.Limits.Shapes.Pullback.Connected
explains:
  E2: [CategoryTheory.IsPullback, CategoryTheory.IsPullback.paste_horiz, CategoryTheory.IsPullback.of_right, CategoryTheory.IsPullback.isIso_fst_of_mono, CategoryTheory.BicartesianSq, CategoryTheory.Limits.isPullback_equalizer_prod, CategoryTheory.Limits.pasteHorizIsPullback, CategoryTheory.Limits.leftSquareIsPullback, CategoryTheory.Limits.pullbackRightPullbackFstIso, CategoryTheory.Limits.pullbackLeftPullbackSndIso]
  E1: auto
lower:
  CategoryTheory.Limits.pasteHorizIsPullback: "the form of the pasting lemma IsPullback.paste_horiz for a PullbackCone with IsLimit data in place of the predicate IsPullback; the section proves the lemma once for both forms"
  CategoryTheory.Limits.leftSquareIsPullback: "the form of IsPullback.of_right, the converse half of the pasting lemma, for a PullbackCone with IsLimit data"
  CategoryTheory.Limits.pullbackRightPullbackFstIso: "a corollary of the pasting lemma pasteHorizIsPullback for the chosen pullbacks, with a proof of three lines"
  CategoryTheory.Limits.pullbackLeftPullbackSndIso: "the vertical form of pullbackRightPullbackFstIso, a corollary of the pasting lemma for the chosen pullbacks"
families: []
requires: [V24.C01, V24.C02, V24.C03]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Pullback squares and the pasting lemma

### Overview

Section 2 builds the chosen pullback `pullback f g` under the class `HasPullback f g`. In practice a proof often meets a square that is a pullback but is not the chosen one: a fibre product of sets written as a subset, a preimage, or an intersection of subobjects. The predicate `IsPullback fst snd f g` says that a given commutative square is a pullback square, with no choice and no class. The dual predicate `IsPushout` says the same for pushouts. Most of the library about fibre products is stated with these two predicates, because they are stable under isomorphism and they compose well.

This section explains the predicate, its relation to `PullbackCone` and `IsLimit`, the pasting lemma for two squares side by side, the squares with an identity or an isomorphism on a side, and the bicartesian squares of a category with zero morphisms. It ends with the bundled squares of `Square C`, the action of a functor on pullback squares, and two small results that link pullbacks to equalizers and to connected limits.

### The library around it

#### The predicate IsPullback

A commutative square
$$\begin{array}{ccc} P & \xrightarrow{\ fst\ } & X \\ {\scriptstyle snd}\downarrow & & \downarrow{\scriptstyle f} \\ Y & \xrightarrow{\ g\ } & Z \end{array}$$
is a *pullback square* if the cone $(P, fst, snd)$ over the cospan $X \to Z \leftarrow Y$ is a limit cone. In the module `Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs` the structure `IsPullback fst snd f g` has two fields: the commutativity `IsPullback.toCommSq`, a `CommSq fst snd f g`, and the proof `IsPullback.isLimit'` that the cone `PullbackCone.mk fst snd _` is a limit, wrapped in `Nonempty`. So `IsPullback` is a `Prop`. The order of the arguments follows the picture: first the top edge, then the left edge, then the right edge, then the bottom edge. The dual `IsPushout f g inl inr` takes the top edge $f : Z \to X$, the left edge $g : Z \to Y$, and then the two maps into $P$.

The predicate and the cone language translate in both directions.

| Lean name | Statement |
|---|---|
| `IsPullback.cone` | the pullback cone of a pullback square |
| `IsPullback.isLimit` | that cone is a limit, as data |
| `IsPullback.of_isLimit` | a limit pullback cone gives a pullback square |
| `IsPullback.of_isLimit'` | a commutative square whose cone is a limit is a pullback square |
| `IsPullback.of_hasPullback` | the chosen pullback square of `HasPullback f g` |
| `IsPullback.hasPullback` | a pullback square gives the instance `HasPullback f g` |
| `IsPullback.isoPullback` | the corner $P$ is isomorphic to `pullback f g` |
| `IsPullback.isoIsPullback` | two pullback squares over the same cospan have isomorphic corners |
| `IsPullback.lift` | the map $W \to P$ from a pair $h, k$ with $h \circ f = k \circ g$ |
| `IsPullback.hom_ext` | two maps into $P$ agree when they agree after `fst` and after `snd` |

The lemmas `IsPullback.lift_fst` and `IsPullback.lift_snd` compute the composites of `IsPullback.lift` with the two projections, and the lemmas `IsPullback.isoPullback_hom_fst` and `IsPullback.isoPullback_inv_snd` do the same for the comparison isomorphism. The transposed square is a pullback square too: `IsPullback.flip` and `IsPullback.flip_iff`. The opposite of a pullback square is a pushout square: `IsPullback.op` and `IsPushout.unop`.

#### The pasting lemma

The module `Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic` holds the calculus of squares. Its main result is the pasting lemma. Take two commutative squares side by side:
$$\begin{array}{ccccc} X_{11} & \xrightarrow{h_{11}} & X_{12} & \xrightarrow{h_{12}} & X_{13} \\ \downarrow{\scriptstyle v_{11}} & & \downarrow{\scriptstyle v_{12}} & & \downarrow{\scriptstyle v_{13}} \\ X_{21} & \xrightarrow{h_{21}} & X_{22} & \xrightarrow{h_{22}} & X_{23} \end{array}$$

**Pasting lemma.** Suppose that the right square is a pullback square. Then the left square is a pullback square if and only if the outer rectangle is a pullback square.

*Proof.* Suppose that the left square is a pullback square. Let $a : W \to X_{13}$ and $b : W \to X_{21}$ with $v_{13} a = h_{22} h_{21} b$. The pair $(a, h_{21} b)$ satisfies the condition of the right square, so it gives $c : W \to X_{12}$ with $h_{12} c = a$ and $v_{12} c = h_{21} b$. The pair $(c, b)$ satisfies the condition of the left square, so it gives $u : W \to X_{11}$ with $h_{11} u = c$ and $v_{11} u = b$. Then $h_{12} h_{11} u = a$ and $v_{11} u = b$. The uniqueness of $u$ follows from the two uniqueness statements in the same order. Conversely, suppose that the outer rectangle is a pullback square. Let $c : W \to X_{12}$ and $b : W \to X_{21}$ with $v_{12} c = h_{21} b$. The pair $(h_{12} c, b)$ satisfies the condition of the outer rectangle and gives $u$ with $h_{12} h_{11} u = h_{12} c$ and $v_{11} u = b$. The two maps $h_{11} u$ and $c$ agree after $h_{12}$ and after $v_{12}$, so they are equal by the uniqueness of the right square. $\square$

In Lean the first half is `IsPullback.paste_horiz`, the second half is `IsPullback.of_right`, and `IsPullback.paste_horiz_iff` is the equivalence. The vertical forms are `IsPullback.paste_vert`, `IsPullback.of_bot` and `IsPullback.paste_vert_iff`. The pushout forms are `IsPushout.paste_horiz`, `IsPushout.of_top` and `IsPushout.paste_vert_iff`, with the left square in the role of the known square. The module `Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting` states the same lemma for cones: `pasteHorizIsPullback` builds a limit from two limits, `leftSquareIsPullback` recovers the left limit, and `pasteHorizIsPullbackEquiv` is the equivalence between the two kinds of limit. For the chosen pullbacks, `pullbackRightPullbackFstIso` identifies the pullback of `pullback.fst f g` along $f'$ with the pullback of $f' \circ f$ and $g$, and the instance `instHasPullbackComp` records that this pullback exists.

**Proposition (Pasting lemma for cones).** Let $t_2$ be a pullback cone over the cospan $(h_{22}, v_{13})$, with apex $X_{12}$ and legs $v_{12}$ and $h_{12}$. Let $t_1$ be a pullback cone over the cospan $(h_{21}, v_{12})$, with apex $X_{11}$ and legs $v_{11}$ and $h_{11}$. Let $t$ be the pasted cone over the cospan $(h_{22} \circ h_{21}, v_{13})$, with the legs $v_{11}$ and $h_{12} \circ h_{11}$. If $t_2$ and $t_1$ are limits, then $t$ is a limit. If $t_2$ and $t$ are limits, then $t_1$ is a limit.

*Proof.* This is the pasting lemma above, read for the squares of the cones $t_1$ and $t_2$. The proof there builds the lift and proves its uniqueness from the two universal properties, and it uses no choice of pullbacks. $\square$

In Lean the first statement is `pasteHorizIsPullback`, which builds the limit structure on the cone `PullbackCone.pasteHoriz`, and the second statement is `leftSquareIsPullback`. They are data, not propositions, so they give the lift as a function.

**Corollary.** Let $f : X \to Z$, $g : Y \to Z$, $f' : W \to X$ and $g' : V \to Y$. Then
$$W \times_X (X \times_Z Y) \cong W \times_Z Y, \qquad (X \times_Z Y) \times_Y V \cong X \times_Z V,$$
where the right sides are the pullbacks of $f \circ f'$ and $g$, and of $f$ and $g \circ g'$. The isomorphisms commute with the projections.

*Proof.* For the first isomorphism, paste the pullback square of $f'$ and the first projection of $X \times_Z Y$ to the left of the pullback square of $f$ and $g$. By the pasting lemma the outer rectangle is a pullback of $f \circ f'$ and $g$. Two limits of the same cospan are isomorphic by a unique isomorphism that commutes with the legs, by Section 1. The second isomorphism is the same argument for two squares on top of each other. $\square$

- `pullbackRightPullbackFstIso`: the isomorphism `pullback f' (pullback.fst f g) ≅ pullback (f' ≫ f) g`, with the lemmas `pullbackRightPullbackFstIso_hom_fst` and its variants for the legs.
- `pullbackLeftPullbackSndIso`: the isomorphism `pullback (pullback.snd f g) g' ≅ pullback f (g' ≫ g)`, built from `pasteVertIsPullback`.
- `pasteHorizIsPullback` and `leftSquareIsPullback`: the two halves of the pasting lemma for cones, combined in `pasteHorizIsPullbackEquiv`. The vertical forms are `pasteVertIsPullback` and `topSquareIsPullback`.

#### Squares with a degenerate side

Many squares are pullback squares for a trivial reason.

| Lean name | Statement |
|---|---|
| `IsPullback.id_horiz` | the square with two identities as horizontal edges is a pullback square |
| `IsPullback.of_horiz_isIso` | a commutative square whose horizontal edges are isomorphisms is a pullback square |
| `IsPullback.of_vert_isIso_mono` | a commutative square with `snd` an isomorphism and $f$ a monomorphism is a pullback square |
| `IsPullback.isIso_fst_of_mono` | in a pullback square of $f$ along itself, `fst` is an isomorphism when $f$ is a monomorphism |
| `IsPullback.of_is_product` | a binary product over a terminal object is a pullback square |
| `IsPullback.mono_fst_of_mono` | the pullback of a monomorphism is a monomorphism |
| `IsPullback.isLimitFork` | a pullback square of the form $(f, f, g, g')$ makes $f$ an equalizer of $g$ and $g'$ |

The lemma `IsPullback.isIso_fst_of_mono` is the statement that $f$ is monic if and only if its kernel pair is trivial. Its proof is short: when $f$ is monic, the square with the two identities of $X$ and two copies of $f$ is a pullback square of $f$ along $f$, so its corner $X$ is isomorphic to $P$ by `IsPullback.isoIsPullback`, and `fst` corresponds to the identity.

#### Functors and pullback squares

A functor that preserves the limit of the cospan sends pullback squares to pullback squares: `IsPullback.map`. A functor that reflects it gives the converse `IsPullback.of_map`, and `IsPullback.map_iff` is the equivalence. In a functor category a square is a pullback square if and only if each component square is one: `IsPullback.app` and `IsPullback.of_forall_isPullback_app`. The criterion `IsPullback.preservesLimit_cospan_iff` says that a functor preserves the limit of a cospan if and only if it sends one, or each, pullback square over it to a pullback square.

#### Bicartesian squares

Let $C$ have zero morphisms and a zero object. A square is *bicartesian* if it is both a pullback square and a pushout square. The structure `BicartesianSq f g h i` extends `IsPullback` with the colimit property, and `BicartesianSq.toIsPushout` and `BicartesianSq.of_isPullback_isPushout` connect it to the two predicates. The basic example is a biproduct: for a bilimit binary bicone $b$ over $X$ and $Y$ the square with the two projections and two zero maps is bicartesian, `BicartesianSq.of_is_biproduct₁`. The lemmas `IsPullback.zero_left`, `IsPullback.zero_top` and their variants give the squares with a zero object in a corner, and `IsPullback.of_hasBinaryBiproduct` gives the square of the inclusions of a biproduct. The module `Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels` adds two results: a pullback square induces an isomorphism of the kernels of its horizontal edges, `isIso_kernel_map_of_isPullback`, and a pushout square induces an isomorphism of cokernels, `isIso_cokernel_map_of_isPushout`.

#### Bundled squares

The category `Square C` has the commutative squares of $C$ as objects, with the four maps $f_{12}, f_{13}, f_{24}, f_{34}$ named by their corners. The module `Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square` defines `Square.IsPullback` and `Square.IsPushout` for such a square, with `Square.isPullback_iff` that links them to `IsPullback`. The module `Mathlib.CategoryTheory.Limits.Preserves.Shapes.Square` adds the action of functors: `Square.IsPullback.map`, `Square.IsPullback.of_map`, and the test by the Yoneda embedding, `Square.isPullback_iff_map_coyoneda_isPullback`. It says that a square is a pullback square if and only if each functor `coyoneda.obj X` sends it to a pullback square of sets.

#### Pullbacks and equalizers

The module `Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equalizer` proves that the equalizer of $f, g : X \to Y$ is the pullback of the diagonal $Y \to Y \times Y$ along $\langle f, g \rangle : X \to Y \times Y$. The statement is `isPullback_equalizer_prod`. The reason is direct: a map $h : W \to X$ factors through the diagonal after $\langle f, g \rangle$ exactly when $f h = g h$. The dual is `isPushout_coequalizer_coprod`, and `equalizerPullbackMapIso` compares the equalizer of a pair over a base with an equalizer of pullbacks. The module `Mathlib.CategoryTheory.Limits.Shapes.Pullback.Connected` has one result and its dual: for a natural transformation $\alpha : F \to G$ between diagrams of a connected shape, `isLimitOfIsPullbackOfIsConnected` builds a limit cone of $F$ from a limit cone of $G$ when each naturality square of the comparison is a pullback square.

#### Common errors

1. The order of the arguments of `IsPullback` is top, left, right, bottom, and the order of `IsPushout` is the same reading of the square. A wrong order gives a statement about the transposed square. Use `IsPullback.flip` to repair it.
2. `IsPullback.isLimit` is data, extracted from a `Prop` with choice. Two calls give limits that are equal only up to the unique isomorphism. State a lemma with `IsPullback.lift` and `IsPullback.hom_ext` rather than with the limit cone.
3. The pasting lemma needs the right square, the known one, to be a pullback square. Without it, `IsPullback.of_right` does not apply, and the left square of an outer pullback need not be a pullback.

### Exercises

1. (A) Prove from `IsPullback.id_horiz` and `IsPullback.flip` that the square with two identities as vertical edges is a pullback square.
2. (A) In the category of sets, describe the pullback of an inclusion $A \subseteq Z$ along a map $g : Y \to Z$ and check the square with `IsPullback.of_isLimit`.
3. (B) Use the pasting lemma to prove that the pullback of $g \circ f$ along $h$ is the pullback of $f$ along the pullback of $g$ along $h$.
4. (B) Prove that a morphism $f$ is a monomorphism if and only if the square $(1, 1, f, f)$ is a pullback square.
5. (B) Prove that the equalizer of $f, g : X \to Y$ is the pullback of the diagonal of $Y$ along $\langle f, g \rangle$, as in `isPullback_equalizer_prod`.
6. (C) Give two commutative squares side by side in the category of sets such that the outer rectangle and the left square are pullback squares, but the right square is not.

### Reference

<?reference?>
