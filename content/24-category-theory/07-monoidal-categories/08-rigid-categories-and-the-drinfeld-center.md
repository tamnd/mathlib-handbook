---
title: Rigid categories and the Drinfeld center
kind: api
modules:
  - Mathlib.CategoryTheory.Monoidal.Rigid.Basic
  - Mathlib.CategoryTheory.Monoidal.Rigid.Braided
  - Mathlib.CategoryTheory.Monoidal.Rigid.Functor
  - Mathlib.CategoryTheory.Monoidal.Rigid.FunctorCategory
  - Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
  - Mathlib.CategoryTheory.Monoidal.Center
explains:
  E2: [CategoryTheory.HasRightDual, CategoryTheory.rightAdjointMate, CategoryTheory.rightDualIso, CategoryTheory.monoidalClosedOfLeftRigidCategory, CategoryTheory.BraidedCategory.exactPairing_swap, CategoryTheory.rightDualFunctor, CategoryTheory.HalfBraiding, CategoryTheory.Center]
  E1: auto
lower:
  CategoryTheory.HasRightDual: "the choice of a right dual for one object, a direct use of ExactPairing, which Section 16 treats in full"
families: []
requires: [V24.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Rigid categories and the Drinfeld center

### Overview

A finite-dimensional vector space $V$ has a dual $V^* = \mathrm{Hom}(V, k)$, and two maps relate them: the evaluation $V^* \otimes V \to k$ and the coevaluation $k \to V \otimes V^*$, $1 \mapsto \sum_i e_i \otimes e^i$ for a basis $(e_i)$ and its dual basis $(e^i)$. Two equations, the *zigzag identities*, hold between them. A monoidal category in which each object has a dual of this kind is *rigid*. The categories of finite-dimensional representations of a group and of finite-dimensional modules over a Hopf algebra are rigid.

The *Drinfeld center* of a monoidal category $C$ is a braided monoidal category built from $C$. Its objects are objects $X$ of $C$ with a natural family of isomorphisms $X \otimes U \cong U \otimes X$, a *half-braiding*, compatible with the tensor product. It is the categorical analogue of the center of a ring, and every braided category maps into its own center. This section gives duals, the rigid classes and the center as the library states them.

### The library around it

#### Exact pairings and duals

Let $C$ be a monoidal category and let $X$ and $Y$ be objects. The class `CategoryTheory.ExactPairing X Y` holds a coevaluation $\eta : \mathbb{1} \to X \otimes Y$ and an evaluation $\varepsilon : Y \otimes X \to \mathbb{1}$ with the two zigzag identities
$$(\varepsilon \otimes \mathrm{id}_Y) \circ \alpha^{-1} \circ (\mathrm{id}_Y \otimes \eta) = \lambda^{-1}_Y \circ \rho_Y, \qquad (\mathrm{id}_X \otimes \varepsilon) \circ \alpha \circ (\eta \otimes \mathrm{id}_X) = \rho^{-1}_X \circ \lambda_X.$$
The maps are `CategoryTheory.ExactPairing.coevaluation` and `CategoryTheory.ExactPairing.evaluation`, with the notation `η_ X Y` and `ε_ X Y`, and the identities are `CategoryTheory.ExactPairing.coevaluation_evaluation` and `CategoryTheory.ExactPairing.evaluation_coevaluation`. In an exact pairing of $X$ and $Y$, the object $Y$ is the *right dual* of $X$ and $X$ is the *left dual* of $Y$. For a vector space, $(V, V^*)$ is an exact pairing. Section 16 of this chapter treats exact pairings in full, with examples and the proofs of the first theorems.

**Definition (Right dual).** An object $X$ *has a right dual* when an object $X^\vee$ and an exact pairing of $X$ and $X^\vee$ are given.

::: mathlib
`CategoryTheory.HasRightDual` · `Mathlib.CategoryTheory.Monoidal.Rigid.Basic`

The class `HasRightDual X` has the field `HasRightDual.rightDual` and an instance of `ExactPairing` for $X$ and this object. The library writes the right dual with a postfix notation.

<?decl CategoryTheory.HasRightDual?>
:::

The class `CategoryTheory.HasLeftDual X` chooses an object ${}^\vee X$ and an exact pairing of ${}^\vee X$ and $X$, with a prefix notation; Section 16 gives its definition. The left dual of $X^\vee$ is $X$, by definition.

**Proposition.** Right duals are unique up to a unique isomorphism compatible with the pairings.

*Proof.* Let $(X, Y_1)$ and $(X, Y_2)$ be exact pairings. The map $Y_1 \to Y_2$ is
$$Y_1 \cong Y_1 \otimes \mathbb{1} \xrightarrow{\mathrm{id} \otimes \eta_2} Y_1 \otimes X \otimes Y_2 \xrightarrow{\varepsilon_1 \otimes \mathrm{id}} \mathbb{1} \otimes Y_2 \cong Y_2,$$
and the map $Y_2 \to Y_1$ is the same with the indices exchanged. The composite $Y_1 \to Y_1$ is, after the interchange law, a composite in which a zigzag for the pairing $(X, Y_2)$ appears in the middle. That zigzag is an identity, and what is left is the zigzag of $(X, Y_1)$, so the composite is the identity. $\square$

The isomorphism is `CategoryTheory.rightDualIso`, and the left form is `CategoryTheory.leftDualIso`. The unit is its own dual, by `CategoryTheory.exactPairingUnit`. If $(X_1, Y_1)$ and $(X_2, Y_2)$ are exact pairings, then so is $(X_1 \otimes X_2, Y_2 \otimes Y_1)$, by `CategoryTheory.ExactPairing.tensor`; note the reversed order. So $(X \otimes Y)^\vee \cong Y^\vee \otimes X^\vee$, by `CategoryTheory.rightDualTensorIso`.

#### Mates and adjunctions

A morphism $f : X \to Y$ between objects with right duals has a *right adjoint mate* $f^\vee : Y^\vee \to X^\vee$, the composite
$$Y^\vee \to Y^\vee \otimes X \otimes X^\vee \xrightarrow{\mathrm{id} \otimes f \otimes \mathrm{id}} Y^\vee \otimes Y \otimes X^\vee \to X^\vee.$$
This is `CategoryTheory.rightAdjointMate`, which uses the same postfix notation. For vector spaces it is the transpose. It reverses composition, by `CategoryTheory.comp_rightAdjointMate`, and keeps identities, by `CategoryTheory.rightAdjointMate_id`. So the duals give a functor from $C$ to the opposite of $C$ with the reversed tensor product: `CategoryTheory.rightDualFunctor C` is a functor `C ⥤ (Cᵒᵖ)ᴹᵒᵖ` that sends $X$ to $X^\vee$ and $f$ to $f^\vee$. The left form is `CategoryTheory.leftDualFunctor`, with `CategoryTheory.leftAdjointMate`.

An exact pairing of $Y$ and $Y'$ gives bijections
$$\mathrm{Hom}(Y' \otimes X, Z) \cong \mathrm{Hom}(X, Y \otimes Z), \qquad \mathrm{Hom}(X \otimes Y, Z) \cong \mathrm{Hom}(X, Z \otimes Y'),$$
by `CategoryTheory.tensorLeftHomEquiv` and `CategoryTheory.tensorRightHomEquiv`. They are adjunctions: `CategoryTheory.tensorLeftAdjunction Y Y'` says that $Y' \otimes -$ is left adjoint to $Y \otimes -$, and `CategoryTheory.tensorRightAdjunction` is the form on the right. So an object with a left dual is closed, with internal hom ${}^\vee Y \otimes -$, by `CategoryTheory.closedOfHasLeftDual`.

#### Rigid categories

The class `CategoryTheory.RightRigidCategory C` says that each object has a right dual, and `CategoryTheory.LeftRigidCategory C` says that each object has a left dual. The class `CategoryTheory.RigidCategory C` extends both. Section 16 of this chapter gives these definitions with examples, and proves that a left rigid category is closed. A left rigid category is monoidal closed, by `CategoryTheory.monoidalClosedOfLeftRigidCategory`. This is a definition and not an instance. The docstring gives two reasons: it would give a second closed structure on functor categories, and in examples such as finite-dimensional vector spaces the internal hom is better defined as the space of linear maps than as ${}^\vee X \otimes Y$.

In a braided category, the braiding turns an exact pairing of $X$ and $Y$ into one of $Y$ and $X$, with the coevaluation $\eta$ followed by the inverse braiding and the evaluation preceded by the braiding. This is `CategoryTheory.BraidedCategory.exactPairing_swap`. So in a braided category a right dual is a left dual. The definitions `CategoryTheory.BraidedCategory.hasLeftDualOfHasRightDual`, `CategoryTheory.BraidedCategory.leftRigidCategoryOfRightRigidCategory` and `CategoryTheory.BraidedCategory.rigidCategoryOfRightRigidCategory` give the consequences.

Rigid structures move along functors. Let $F : C \to D$ be a faithful monoidal functor and let $\eta$ and $\varepsilon$ be candidate maps for a pairing of $X$ and $Y$. If $F$ sends them to the maps of an exact pairing of $F X$ and $F Y$, then the zigzag identities hold in $C$, because $F$ is faithful. This is `CategoryTheory.ExactPairing.ofFaithful`; when $F$ is also full, the maps come from $F$ by `CategoryTheory.ExactPairing.ofFullyFaithful`. For a monoidal equivalence $F$, the duals in $D$ give duals in $C$, by `CategoryTheory.hasRightDualOfEquivalence`, and the rigid classes move back, by `CategoryTheory.leftRigidCategoryOfEquivalence`, `CategoryTheory.rightRigidCategoryOfEquivalence` and `CategoryTheory.rigidCategoryOfEquivalence`.

For a groupoid $C$ and a right rigid $D$, the functor category `C ⥤ D` with the pointwise structure of Section 5 is right rigid, by `CategoryTheory.Monoidal.rightRigidFunctorCategory`. The dual of $F$ sends $X$ to $F(X)^\vee$ and a map $f$ to $F(f^{-1})^\vee$; the inverse is needed because the mate reverses the direction. The left and the two-sided forms are `CategoryTheory.Monoidal.leftRigidFunctorCategory` and `CategoryTheory.Monoidal.rigidFunctorCategory`.

#### The Drinfeld center

Let $C$ be a monoidal category and $X$ an object. A *half-braiding* on $X$ is the structure `CategoryTheory.HalfBraiding X`: a family of isomorphisms $\beta_U : X \otimes U \cong U \otimes X$, natural in $U$, such that $\beta_{U \otimes U'}$ is the composite of $\beta_U \otimes \mathrm{id}_{U'}$ and $\mathrm{id}_U \otimes \beta_{U'}$ with the associators. The fields are `CategoryTheory.HalfBraiding.β`, `CategoryTheory.HalfBraiding.naturality` and `CategoryTheory.HalfBraiding.monoidal`.

The *Drinfeld center* `CategoryTheory.Center C` is the type of pairs of an object and a half-braiding on it. A morphism, the structure `CategoryTheory.Center.Hom`, is a morphism $f$ of the underlying objects that commutes with the half-braidings: $\beta'_U \circ (f \otimes \mathrm{id}_U) = (\mathrm{id}_U \otimes f) \circ \beta_U$. A morphism of the center is an isomorphism when its underlying morphism is, by `CategoryTheory.Center.isIso_of_f_isIso` and `CategoryTheory.Center.isoMk`.

**Theorem.** The Drinfeld center is a braided monoidal category. The tensor product of $(X, \beta)$ and $(Y, \gamma)$ is $X \otimes Y$ with the half-braiding
$$X \otimes Y \otimes U \xrightarrow{\mathrm{id} \otimes \gamma_U} X \otimes U \otimes Y \xrightarrow{\beta_U \otimes \mathrm{id}} U \otimes X \otimes Y,$$
the unit is $\mathbb{1}$ with the unitors, and the braiding of $(X, \beta)$ and $(Y, \gamma)$ is $\beta_Y$.

The tensor product is `CategoryTheory.Center.tensorObj`, and the instances are `CategoryTheory.Center.instMonoidalCategory` and `CategoryTheory.Center.braidedCategoryCenter`. The braiding $\beta_Y$ is a morphism of the center because of the monoidal condition on $\beta$, and the hexagon axioms are the monoidal conditions on the half-braidings. The docstring says that the proofs use the monoidal composition `⊗≫` and the coherence tactic, so that the associators can be ignored.

The forgetful functor `CategoryTheory.Center.forget C` is strict monoidal, with identity structure maps, and reflects isomorphisms. When $C$ is braided, each object has the half-braiding given by the braiding, `CategoryTheory.Center.ofBraidedObj`, and this gives a monoidal functor `CategoryTheory.Center.ofBraided C` from $C$ into its center. For a monoid viewed as a discrete monoidal category, the Drinfeld center is the discrete category on the center of the monoid (Exercise 6), and this explains the name.

#### Common errors

1. In `CategoryTheory.ExactPairing X Y` the coevaluation goes into $X \otimes Y$ and the evaluation goes out of $Y \otimes X$. So $Y$ is the right dual of $X$. Some books use the other names; check the order of the factors.
2. `CategoryTheory.rightAdjointMate` reverses the direction: for $f : X \to Y$ it gives $f^\vee : Y^\vee \to X^\vee$, and the mate of $f \circ g$ is $g^\vee \circ f^\vee$.
3. `CategoryTheory.monoidalClosedOfLeftRigidCategory` is not an instance. A rigid category with another closed structure, such as finite-dimensional vector spaces, has its own internal hom, and the two are isomorphic but not equal.

### Exercises

1. (A) Check the two zigzag identities for $V$ and $V^*$ in finite-dimensional vector spaces with a basis.
2. (A) Show that $(\mathbb{1}, \mathbb{1})$ with the unitors is an exact pairing.
3. (B) Prove that the right adjoint mate of the identity is the identity, using one zigzag identity.
4. (B) Show that the right adjoint mate of a linear map $f : V \to W$ of finite-dimensional vector spaces is the transpose $W^* \to V^*$.
5. (B) In a braided category, show that the braiding $\beta_{X, Y}$ is a morphism in the Drinfeld center from `CategoryTheory.Center.ofBraidedObj X ⊗ CategoryTheory.Center.ofBraidedObj Y` to the reversed product.
6. (C) For a monoid $M$ viewed as a discrete monoidal category, describe the half-braidings on an object $m$ and show that the Drinfeld center is the discrete category on the center of $M$.

### Reference

<?reference?>
