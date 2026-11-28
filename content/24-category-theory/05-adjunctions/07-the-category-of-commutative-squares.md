---
title: The category of commutative squares
kind: api
modules:
  - Mathlib.CategoryTheory.Square
explains:
  E2: [CategoryTheory.Square, CategoryTheory.Square.Hom, CategoryTheory.Square.commSq, CategoryTheory.Square.flipEquivalence, CategoryTheory.Square.arrowArrowEquivalence, CategoryTheory.Square.arrowArrowEquivalence', CategoryTheory.Square.opEquivalence, CategoryTheory.Square.isoMk, CategoryTheory.Functor.mapSquare]
  E1: auto
families: []
requires: [V24.C01, V24.C02, V24.C04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The category of commutative squares

### Overview

Section 5 states the commutativity of a square as a proposition, `CategoryTheory.CommSq`, about four given morphisms. Some constructions need the squares themselves as the objects of a category: a functor that sends an object to a pullback square, a natural family of Mayer and Vietoris squares in sheaf theory, or a morphism of squares in homotopy theory. The module `Mathlib.CategoryTheory.Square` bundles a commutative square into a structure and makes the squares of $C$ into a category $\mathrm{Sq}(C)$.

The category $\mathrm{Sq}(C)$ is the functor category $\mathrm{Fun}(\mathbf{2} \times \mathbf{2}, C)$ in another form, where $\mathbf{2}$ is the category $\{0 \to 1\}$. The module does not use this form. It identifies $\mathrm{Sq}(C)$ in two ways with the category of arrows of the category of arrows of $C$, it gives the symmetry that exchanges the two corners, and it gives the passage to the opposite category.

### The library around it

#### Squares and their morphisms

The objects of a square are numbered as follows:
$$\begin{array}{ccc} X_1 & \xrightarrow{f_{12}} & X_2 \\ {\scriptstyle f_{13}} \downarrow & & \downarrow {\scriptstyle f_{24}} \\ X_3 & \xrightarrow{f_{34}} & X_4 \end{array}$$

The structure `CategoryTheory.Square C` has the four objects `CategoryTheory.Square.X₁` to `CategoryTheory.Square.X₄`, the four morphisms `CategoryTheory.Square.f₁₂`, `CategoryTheory.Square.f₁₃`, `CategoryTheory.Square.f₂₄` and `CategoryTheory.Square.f₃₄`, and the equation `CategoryTheory.Square.fac`, $f_{12} \gg f_{24} = f_{13} \gg f_{34}$, in diagram order. The lemma `CategoryTheory.Square.commSq` turns a square into the proposition `CommSq sq.f₁₂ sq.f₁₃ sq.f₂₄ sq.f₃₄` of Section 5, so that the results there apply.

A morphism $\varphi : S \to S'$ of squares is a family of four morphisms $\tau_i : X_i \to X'_i$ such that the four faces of the cube commute:
$$\tau_1 \gg f'_{12} = f_{12} \gg \tau_2, \quad \tau_1 \gg f'_{13} = f_{13} \gg \tau_3, \quad \tau_2 \gg f'_{24} = f_{24} \gg \tau_4, \quad \tau_3 \gg f'_{34} = f_{34} \gg \tau_4.$$
The structure is `CategoryTheory.Square.Hom`, with the fields `CategoryTheory.Square.Hom.τ₁` to `CategoryTheory.Square.Hom.τ₄` and the equations `CategoryTheory.Square.Hom.comm₁₂`, `CategoryTheory.Square.Hom.comm₁₃`, `CategoryTheory.Square.Hom.comm₂₄` and `CategoryTheory.Square.Hom.comm₃₄`. The identity and the composite are computed at each corner, and the instance is `CategoryTheory.Square.category`. The lemma `CategoryTheory.Square.hom_ext` says that two morphisms with the same four components are equal.

The four functors `CategoryTheory.Square.evaluation₁` to `CategoryTheory.Square.evaluation₄` send a square to one of its corners.

**Proposition.** A morphism $\varphi$ of squares is an isomorphism if each component $\tau_i$ is an isomorphism. The inverse has the components $\tau_i^{-1}$.

*Proof.* It is enough to check that the family $(\tau_i^{-1})$ is a morphism of squares, because the composites with $\varphi$ are the identities at each corner. Take the face $\tau_1 \gg f'_{12} = f_{12} \gg \tau_2$. Compose with $\tau_1^{-1}$ on the left and with $\tau_2^{-1}$ on the right. This gives $f'_{12} \gg \tau_2^{-1} = \tau_1^{-1} \gg f_{12}$, which is the face of the inverse. The other three faces are the same. $\square$

The function `CategoryTheory.Square.isoMk` builds the isomorphism from four isomorphisms $e_i$ and the four equations of the faces. The proof above is the proof of its fields.

#### Functors and natural transformations act on squares

A functor $F : C \to D$ preserves commutative squares, because it preserves composites. The function `CategoryTheory.Square.map sq F` gives the image of a square, and `CategoryTheory.Functor.mapSquare F` is the functor $\mathrm{Sq}(C) \to \mathrm{Sq}(D)$. The functor `CategoryTheory.Square.mapFunctor` takes $F$ to this functor, so that it is itself a functor of $F$. A natural transformation $\alpha : F \to G$ gives a morphism of squares from $F(S)$ to $G(S)$ at each square $S$, with the components $\alpha_{X_i}$. The naturality of $\alpha$ gives the faces. This is `CategoryTheory.NatTrans.mapSquare`.

#### Flip and the two views as arrows of arrows

The *flip* of a square exchanges $X_2$ and $X_3$. It keeps $X_1$ and $X_4$, and it reads the square along the other diagonal: $f_{12}$ and $f_{13}$ change places, and so do $f_{24}$ and $f_{34}$. The equation of the flipped square is the equation of the square read from right to left. The function is `CategoryTheory.Square.flip`, the functor is `CategoryTheory.Square.flipFunctor`, and `CategoryTheory.Square.flipEquivalence` says that flip is an equivalence of $\mathrm{Sq}(C)$ with itself. Its unit and counit are identities, because the flip of the flip is the original square on the nose.

A commutative square is a morphism in the arrow category $\mathrm{Arr}(C)$ of Section 5. There are two ways to see it so.

**Theorem.** The category of commutative squares is equivalent to the category $\mathrm{Arr}(\mathrm{Arr}(C))$ in two ways:
1. a square is a morphism from the vertical arrow $f_{13}$ to the vertical arrow $f_{24}$, with the horizontal maps as components;
2. a square is a morphism from the horizontal arrow $f_{12}$ to the horizontal arrow $f_{34}$, with the vertical maps as components.

*Proof.* In the first view, a morphism $f_{13} \to f_{24}$ of $\mathrm{Arr}(C)$ is a pair $(f_{12}, f_{34})$ with $f_{12} \gg f_{24} = f_{13} \gg f_{34}$. This is exactly the data and the equation of a square. A morphism of squares is a pair of morphisms of arrows, one at $f_{13}$ with the components $(\tau_1, \tau_3)$, and one at $f_{24}$ with the components $(\tau_2, \tau_4)$, and the four faces are the conditions that make the pair a commutative square in $\mathrm{Arr}(C)$. So the two functors are inverse, up to identities. The second view is the first after a flip. $\square$

The first view is `CategoryTheory.Square.arrowArrowEquivalence`, with the functors `CategoryTheory.Square.toArrowArrowFunctor` and `CategoryTheory.Square.fromArrowArrowFunctor`. The second view is `CategoryTheory.Square.arrowArrowEquivalence'`, with the primed functors `CategoryTheory.Square.toArrowArrowFunctor'` and `CategoryTheory.Square.fromArrowArrowFunctor'`. The first view is the one to use when a square is a morphism between two maps that are its vertical sides, such as a map of fibrations.

#### Squares in the opposite category

The function `CategoryTheory.Square.op` sends a square of $C$ to a square of $C^{\mathrm{op}}$. The arrows are reversed, so the corner $X_4$ becomes the first corner and $X_1$ becomes the last, while $X_2$ and $X_3$ stay in place:
$$\begin{array}{ccc} X_4 & \xrightarrow{f_{24}^{\mathrm{op}}} & X_2 \\ \downarrow {\scriptstyle f_{34}^{\mathrm{op}}} & & \downarrow {\scriptstyle f_{12}^{\mathrm{op}}} \\ X_3 & \xrightarrow{f_{13}^{\mathrm{op}}} & X_1 \end{array}$$
The function `CategoryTheory.Square.unop` goes back. The functors `CategoryTheory.Square.opFunctor` and `CategoryTheory.Square.unopFunctor` extend these to morphisms, and `CategoryTheory.Square.opEquivalence` is the equivalence of $\mathrm{Sq}(C)^{\mathrm{op}}$ with $\mathrm{Sq}(C^{\mathrm{op}})$. Under it, a pullback square of $C$ goes to a pushout square of $C^{\mathrm{op}}$, which is how a result about pullbacks gives the dual result about pushouts.

#### Common errors

1. `CategoryTheory.Square` is data, and `CategoryTheory.CommSq` is a proposition. A lemma about `CommSq` applies to `sq.commSq`, not to the square `sq`.
2. The equation `CategoryTheory.Square.fac` is in diagram order: $f_{12} \gg f_{24} = f_{13} \gg f_{34}$, that is, $f_{24} \circ f_{12} = f_{34} \circ f_{13}$.
3. `CategoryTheory.Square.op` moves $X_1$ and $X_4$, not $X_2$ and $X_3$. A proof that reads a corner of the opposite square must use `CategoryTheory.Square.op_X₁`, which is the old $X_4$.

### Exercises

1. (A) Show that the identity morphism of an object $X$ gives a square with all four corners equal to $X$, and that this defines a functor $C \to \mathrm{Sq}(C)$.
2. (A) Prove that the flip of the flip of a square is the original square.
3. (B) Show that a functor $F$ with an inverse equivalence gives an equivalence $\mathrm{Sq}(C) \simeq \mathrm{Sq}(D)$.
4. (B) Describe the morphisms of squares from the square with $X_1 = X_2 = X_3 = X_4 = X$ and identity maps to a given square $S$.
5. (B) Show that the functor of `CategoryTheory.Square.arrowArrowEquivalence` followed by the inverse of `CategoryTheory.Square.arrowArrowEquivalence'` is the flip, up to isomorphism.
6. (C) Prove that $\mathrm{Sq}(C)$ is equivalent to the functor category $\mathrm{Fun}(\mathbf{2} \times \mathbf{2}, C)$.

### Reference

<?reference?>
