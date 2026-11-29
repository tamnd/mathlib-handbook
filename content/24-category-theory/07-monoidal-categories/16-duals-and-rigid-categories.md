---
title: Duals and rigid categories
kind: theory
modules:
  - Mathlib.CategoryTheory.Monoidal.Rigid.Basic
explains:
  E3: [CategoryTheory.ExactPairing, CategoryTheory.RigidCategory]
  E2: [CategoryTheory.HasLeftDual, CategoryTheory.LeftRigidCategory, CategoryTheory.RightRigidCategory, CategoryTheory.comp_rightAdjointMate]
  E1: auto
lower:
  CategoryTheory.HasLeftDual: "the choice of a left dual for one object, the mirror form of HasRightDual and a direct use of ExactPairing"
  CategoryTheory.LeftRigidCategory: "one half of the definition of RigidCategory, which has the E3 treatment in the same section"
  CategoryTheory.RightRigidCategory: "the other half of the definition of RigidCategory, which has the E3 treatment in the same section"
  CategoryTheory.comp_rightAdjointMate: "the functoriality of the mate, a lemma for rightDualFunctor with a short proof from the hom bijection of an exact pairing"
families: []
requires: [V07, V24.C03, V24.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Duals and rigid categories

### Overview

A finite-dimensional vector space $V$ and its dual $V^*$ are related by two linear maps, the evaluation $V^* \otimes V \to k$ and the coevaluation $k \to V \otimes V^*$, and by two equations between them. The equations use only composition and tensor products of morphisms, so they make sense in each monoidal category. An object with a partner of this kind has a *dual*, and a monoidal category in which each object has a dual is *rigid*. Finite-dimensional vector spaces, finite-dimensional representations of a group and the discrete category of a group are rigid. Sets with the cartesian product are not rigid: there, only a one-element set has a dual.

This section defines exact pairings, duals and rigid categories, and proves their first properties. A dual is unique up to isomorphism. A morphism $f : X \to Y$ has a *mate* $f^\vee : Y^\vee \to X^\vee$, and the mate reverses composition, as the transpose of a linear map does. An exact pairing makes the tensor product with an object into a functor with a right adjoint, so a left rigid category is monoidal closed, with the internal hom ${}^\vee X \otimes Z$. Section 8 gives the API of the same files and the Drinfeld center.

The unit of a monoidal category $C$ is $\mathbb{1}$. The formulas of this section do not show the associators and the unitors. By Mac Lane's coherence theorem (Section 1), each formula has one meaning when they are put back. Each proof uses the *interchange law* $(g \otimes \mathrm{id}) \circ (\mathrm{id} \otimes f) = g \otimes f = (\mathrm{id} \otimes f) \circ (g \otimes \mathrm{id})$, which follows from the functoriality of $\otimes$.

### Definitions

**Definition (Exact pairing).** Let $C$ be a monoidal category and let $X$ and $Y$ be objects of $C$. An *exact pairing* of $X$ and $Y$ is a pair of morphisms, the *coevaluation* $\eta : \mathbb{1} \to X \otimes Y$ and the *evaluation* $\varepsilon : Y \otimes X \to \mathbb{1}$, that satisfy the two *zigzag identities*
$$(\varepsilon \otimes \mathrm{id}_Y) \circ (\mathrm{id}_Y \otimes \eta) = \mathrm{id}_Y, \qquad (\mathrm{id}_X \otimes \varepsilon) \circ (\eta \otimes \mathrm{id}_X) = \mathrm{id}_X.$$
The first identity is about a composite $Y \to Y \otimes X \otimes Y \to Y$, and the second is about a composite $X \to X \otimes Y \otimes X \to X$. In an exact pairing of $X$ and $Y$, the object $Y$ is a *right dual* of $X$, and $X$ is a *left dual* of $Y$.

::: mathlib
`CategoryTheory.ExactPairing` · `Mathlib.CategoryTheory.Monoidal.Rigid.Basic`

The class `ExactPairing X Y` has the fields `ExactPairing.coevaluation` and `ExactPairing.evaluation`, with the notation `η_ X Y` and `ε_ X Y`. The zigzag identities are `ExactPairing.coevaluation_evaluation` and `ExactPairing.evaluation_coevaluation`, stated with the associators and the unitors of the whiskered form of Section 1.

<?decl CategoryTheory.ExactPairing?>
:::

**Definition (Duals).** An object $X$ *has a right dual* when an object $X^\vee$ and an exact pairing of $X$ and $X^\vee$ are given. It *has a left dual* when an object ${}^\vee X$ and an exact pairing of ${}^\vee X$ and $X$ are given. The duals are data and not a property, but the first theorem below shows that two choices are isomorphic. The evaluation and the coevaluation of $X$ are $\varepsilon_X : X^\vee \otimes X \to \mathbb{1}$ and $\eta_X : \mathbb{1} \to X \otimes X^\vee$.

**Definition (Rigid category).** A monoidal category is *right rigid* when each object has a right dual, *left rigid* when each object has a left dual, and *rigid* when it is right rigid and left rigid.

::: mathlib
`CategoryTheory.RigidCategory` · `Mathlib.CategoryTheory.Monoidal.Rigid.Basic`

The class `RigidCategory C` extends `RightRigidCategory C` and `LeftRigidCategory C`. Their fields `RightRigidCategory.rightDual` and `LeftRigidCategory.leftDual` are instances that give a right and a left dual of each object, so instance search finds the duals of all objects.

<?decl CategoryTheory.RigidCategory?>
:::

**Definition (Mate).** Let $f : X \to Y$ be a morphism between objects with right duals. The *right adjoint mate* of $f$ is the composite
$$f^\vee = (\varepsilon_Y \otimes \mathrm{id}_{X^\vee}) \circ (\mathrm{id}_{Y^\vee} \otimes f \otimes \mathrm{id}_{X^\vee}) \circ (\mathrm{id}_{Y^\vee} \otimes \eta_X) : Y^\vee \to X^\vee.$$
The *left adjoint mate* ${}^\vee f : {}^\vee Y \to {}^\vee X$ has the same definition with each tensor product in the reverse order.

### Theorems and proofs

**Lemma (Hom bijection).** Let $\eta$ and $\varepsilon$ be an exact pairing of $X$ and $Y$. For all objects $W$ and $Z$, the maps
$$\Phi : \mathrm{Hom}(W, Z \otimes Y) \to \mathrm{Hom}(W \otimes X, Z), \qquad \Phi(h) = (\mathrm{id}_Z \otimes \varepsilon) \circ (h \otimes \mathrm{id}_X),$$
$$\Psi : \mathrm{Hom}(W \otimes X, Z) \to \mathrm{Hom}(W, Z \otimes Y), \qquad \Psi(k) = (k \otimes \mathrm{id}_Y) \circ (\mathrm{id}_W \otimes \eta),$$
are inverse bijections, and they are natural in $W$ and in $Z$.

*Proof.* Let $h : W \to Z \otimes Y$. Then $\Psi(\Phi(h)) = (\mathrm{id}_Z \otimes \varepsilon \otimes \mathrm{id}_Y) \circ (h \otimes \mathrm{id}_{X \otimes Y}) \circ (\mathrm{id}_W \otimes \eta)$. By the interchange law, $(h \otimes \mathrm{id}_{X \otimes Y}) \circ (\mathrm{id}_W \otimes \eta) = (\mathrm{id}_{Z \otimes Y} \otimes \eta) \circ h$. So $\Psi(\Phi(h)) = (\mathrm{id}_Z \otimes ((\varepsilon \otimes \mathrm{id}_Y) \circ (\mathrm{id}_Y \otimes \eta))) \circ h$, and this is $h$ by the first zigzag identity. Let $k : W \otimes X \to Z$. Then $\Phi(\Psi(k)) = (\mathrm{id}_Z \otimes \varepsilon) \circ (k \otimes \mathrm{id}_{Y \otimes X}) \circ (\mathrm{id}_W \otimes \eta \otimes \mathrm{id}_X)$. By the interchange law, $(\mathrm{id}_Z \otimes \varepsilon) \circ (k \otimes \mathrm{id}_{Y \otimes X}) = k \circ (\mathrm{id}_{W \otimes X} \otimes \varepsilon)$. So $\Phi(\Psi(k)) = k \circ (\mathrm{id}_W \otimes ((\mathrm{id}_X \otimes \varepsilon) \circ (\eta \otimes \mathrm{id}_X)))$, and this is $k$ by the second zigzag identity. For naturality, let $u : W' \to W$ and $v : Z \to Z'$. Then $\Phi((v \otimes \mathrm{id}_Y) \circ h \circ u) = v \circ \Phi(h) \circ (u \otimes \mathrm{id}_X)$, by the interchange law and the functoriality of $\otimes$. $\square$

**Theorem (Duals are unique).** Let $(\eta_1, \varepsilon_1)$ be an exact pairing of $X$ and $Y_1$, and let $(\eta_2, \varepsilon_2)$ be an exact pairing of $X$ and $Y_2$. Then the morphism
$$\varphi = (\varepsilon_1 \otimes \mathrm{id}_{Y_2}) \circ (\mathrm{id}_{Y_1} \otimes \eta_2) : Y_1 \to Y_2$$
is an isomorphism. The same holds for left duals.

*Proof.* Apply the lemma with $Z = \mathbb{1}$, so that $Z \otimes Y_i = Y_i$. For each $i$, it gives a bijection $\Phi_i : \mathrm{Hom}(W, Y_i) \to \mathrm{Hom}(W \otimes X, \mathbb{1})$, natural in $W$, with the inverse $\Psi_i$. So $\Psi_2 \circ \Phi_1$ is a natural isomorphism from $\mathrm{Hom}(-, Y_1)$ to $\mathrm{Hom}(-, Y_2)$. The Yoneda embedding is fully faithful (Chapter 3, Section 1), so this natural isomorphism is composition with a unique morphism $Y_1 \to Y_2$, namely its value at $\mathrm{id}_{Y_1}$. By the corollary on the detection of isomorphisms in the same section, that morphism is an isomorphism. Its value is $\Psi_2(\Phi_1(\mathrm{id}_{Y_1})) = \Psi_2(\varepsilon_1) = (\varepsilon_1 \otimes \mathrm{id}_{Y_2}) \circ (\mathrm{id}_{Y_1} \otimes \eta_2) = \varphi$. For left duals, use the mirror form of the lemma from the proof of the theorem on left rigid categories. $\square$

**Theorem (The mate is functorial).** For objects $X$, $Y$ and $Z$ with right duals and morphisms $f : X \to Y$ and $g : Y \to Z$,
$$\mathrm{id}_X^\vee = \mathrm{id}_{X^\vee}, \qquad (g \circ f)^\vee = f^\vee \circ g^\vee.$$

*Proof.* Apply the lemma to the pairing of $X$ and $X^\vee$ with $Z = \mathbb{1}$. It says that the map $\Phi_X(h) = \varepsilon_X \circ (h \otimes \mathrm{id}_X)$ from $\mathrm{Hom}(W, X^\vee)$ to $\mathrm{Hom}(W \otimes X, \mathbb{1})$ is a bijection with the inverse $\Psi_X(k) = (k \otimes \mathrm{id}_{X^\vee}) \circ (\mathrm{id}_W \otimes \eta_X)$. The definition of the mate says that $f^\vee = \Psi_X(\varepsilon_Y \circ (\mathrm{id}_{Y^\vee} \otimes f))$, so
$$\varepsilon_X \circ (f^\vee \otimes \mathrm{id}_X) = \varepsilon_Y \circ (\mathrm{id}_{Y^\vee} \otimes f). \quad (*)$$
For $f = \mathrm{id}_X$, this gives $\mathrm{id}_X^\vee = \Psi_X(\varepsilon_X) = \Psi_X(\Phi_X(\mathrm{id}_{X^\vee})) = \mathrm{id}_{X^\vee}$. For the composite, apply $\Phi_X$ to $f^\vee \circ g^\vee$:
$$\varepsilon_X \circ (f^\vee \otimes \mathrm{id}_X) \circ (g^\vee \otimes \mathrm{id}_X) = \varepsilon_Y \circ (\mathrm{id}_{Y^\vee} \otimes f) \circ (g^\vee \otimes \mathrm{id}_X) = \varepsilon_Y \circ (g^\vee \otimes \mathrm{id}_Y) \circ (\mathrm{id}_{Z^\vee} \otimes f).$$
The first step is $(*)$ for $f$, and the second is the interchange law. By $(*)$ for $g$, the right side is $\varepsilon_Z \circ (\mathrm{id}_{Z^\vee} \otimes g) \circ (\mathrm{id}_{Z^\vee} \otimes f) = \varepsilon_Z \circ (\mathrm{id}_{Z^\vee} \otimes (g \circ f))$. By $(*)$ for $g \circ f$, this is $\Phi_X((g \circ f)^\vee)$. So $\Phi_X(f^\vee \circ g^\vee) = \Phi_X((g \circ f)^\vee)$, and $\Phi_X$ is injective. $\square$

**Theorem (Left rigid categories are closed).** Let $X$ have a left dual ${}^\vee X$. For all objects $W$ and $Z$ there is a bijection
$$\mathrm{Hom}(X \otimes W, Z) \cong \mathrm{Hom}(W, {}^\vee X \otimes Z),$$
natural in $W$ and $Z$. So the functor $X \otimes -$ is left adjoint to ${}^\vee X \otimes -$. A left rigid category is monoidal closed, with the internal hom ${}^\vee X \otimes Z$ from $X$ to $Z$.

*Proof.* Let $\eta : \mathbb{1} \to {}^\vee X \otimes X$ and $\varepsilon : X \otimes {}^\vee X \to \mathbb{1}$ be the pairing. Its zigzag identities are $(\varepsilon \otimes \mathrm{id}_X) \circ (\mathrm{id}_X \otimes \eta) = \mathrm{id}_X$ and $(\mathrm{id}_{{}^\vee X} \otimes \varepsilon) \circ (\eta \otimes \mathrm{id}_{{}^\vee X}) = \mathrm{id}_{{}^\vee X}$. Put $\Phi(h) = (\varepsilon \otimes \mathrm{id}_Z) \circ (\mathrm{id}_X \otimes h)$ for $h : W \to {}^\vee X \otimes Z$, and $\Psi(k) = (\mathrm{id}_{{}^\vee X} \otimes k) \circ (\eta \otimes \mathrm{id}_W)$ for $k : X \otimes W \to Z$. By the interchange law, $\Phi(\Psi(k)) = k \circ (((\varepsilon \otimes \mathrm{id}_X) \circ (\mathrm{id}_X \otimes \eta)) \otimes \mathrm{id}_W)$, which is $k$ by the first identity. In the same way, $\Psi(\Phi(h)) = (((\mathrm{id}_{{}^\vee X} \otimes \varepsilon) \circ (\eta \otimes \mathrm{id}_{{}^\vee X})) \otimes \mathrm{id}_Z) \circ h$, which is $h$ by the second identity. Naturality is the interchange law, as in the lemma. By the theorem on the two forms of an adjunction (Chapter 5, Section 1), a bijection of hom sets that is natural in both variables is an adjunction. If each object has a left dual, each functor $X \otimes -$ has a right adjoint, and this is the definition of a monoidal closed category in Section 2. $\square$

### Examples

**Example (Finite-dimensional vector spaces).** Let $k$ be a field and $V$ a vector space with a basis $e_1, \dots, e_n$, and let $e^1, \dots, e^n$ be the dual basis of $V^* = \mathrm{Hom}(V, k)$. Put $\eta(1) = \sum_i e_i \otimes e^i$ and $\varepsilon(\phi \otimes v) = \phi(v)$. The first zigzag identity sends $\phi \in V^*$ to $\sum_i \phi(e_i) e^i$, which is $\phi$ because both sides take the value $\phi(e_j)$ at $e_j$. The second sends $v$ to $\sum_i e^i(v) e_i = v$. So $V^*$ is a right dual of $V$. The maps $1 \mapsto \sum_i e^i \otimes e_i$ and $v \otimes \phi \mapsto \phi(v)$ are an exact pairing of $V^*$ and $V$ by the same computation, so $V^*$ is also a left dual. Hence finite-dimensional vector spaces form a rigid category. The element $\sum_i e_i \otimes e^i$ does not depend on the basis: it corresponds to $\mathrm{id}_V$ under the isomorphism $V \otimes V^* \cong \mathrm{Hom}(V, V)$ that sends $v \otimes \phi$ to the map $x \mapsto \phi(x) v$. By the theorem on unique duals, each right dual of $V$ is isomorphic to $V^*$.

**Counterexample (Infinite dimension).** Let $V$ and $W$ be vector spaces with an exact pairing of $V$ and $W$ in the category of all vector spaces. The element $\eta(1)$ is a finite sum $\sum_{i=1}^n v_i \otimes w_i$. The second zigzag identity says that $v = \sum_i \varepsilon(w_i \otimes v) v_i$ for each $v \in V$. So $v_1, \dots, v_n$ span $V$, and $V$ is finite-dimensional. The category of all vector spaces is not rigid.

**Example (The discrete category of a group).** Let $M$ be a monoid, and let $C$ be the discrete category whose objects are the elements of $M$, with $m \otimes n = mn$ and $\mathbb{1} = 1$. The only morphisms are identities. So a morphism $\mathbb{1} \to m \otimes n$ exists if and only if $mn = 1$, and a morphism $n \otimes m \to \mathbb{1}$ exists if and only if $nm = 1$. All diagrams in a discrete category commute, so the zigzag identities hold. Hence an exact pairing of $m$ and $n$ exists if and only if $n$ is a two-sided inverse of $m$. The category $C$ is rigid if and only if $M$ is a group, and then $m^\vee = {}^\vee m = m^{-1}$. Here the theorem on unique duals is the uniqueness of inverses. In Mathlib this monoidal category is `CategoryTheory.Discrete.monoidal`.

**Counterexample (Sets).** Take sets with the cartesian product, so that $\mathbb{1}$ is a one-element set. Let $\eta$ and $\varepsilon$ be an exact pairing of $X$ and $Y$. Then $\eta$ picks an element $(x_0, y_0)$ of $X \times Y$, and $\varepsilon$ is the unique map to $\mathbb{1}$. The second zigzag identity sends $x$ to $(x_0, y_0, x)$ and then to $x_0$. It is the identity of $X$ only if $X = \{x_0\}$. So only one-element sets have right duals, and sets do not form a rigid category. Exercise 5 extends this to each cartesian monoidal category.

### The library around it

The files `Mathlib.CategoryTheory.Monoidal.Rigid.Basic`, `Mathlib.CategoryTheory.Monoidal.Rigid.Braided` and the other files of the folder have the API that Section 8 describes. The names of this section are the following.

- `CategoryTheory.HasLeftDual`: the class of an object $X$ with a chosen left dual, with the field `HasLeftDual.leftDual` and an instance of an exact pairing of the left dual and $X$.
- `CategoryTheory.RightRigidCategory`: the class of a monoidal category in which each object has a right dual, given by the instance `RightRigidCategory.rightDual`.
- `CategoryTheory.LeftRigidCategory`: the class of a monoidal category in which each object has a left dual, given by the instance `LeftRigidCategory.leftDual`.
- `CategoryTheory.comp_rightAdjointMate`: the mate of $g \circ f$ is $f^\vee \circ g^\vee$, the second part of the theorem on functoriality.

The right dual of an object has the object as a left dual, by the instance `CategoryTheory.hasLeftDualRightDual`; this is the definition of a left dual read backward. The mates are `CategoryTheory.rightAdjointMate` and `CategoryTheory.leftAdjointMate`, with `CategoryTheory.rightAdjointMate_id`, `CategoryTheory.leftAdjointMate_id` and `CategoryTheory.comp_leftAdjointMate`. The isomorphisms of the theorem on unique duals are `CategoryTheory.rightDualIso` and `CategoryTheory.leftDualIso`. The hom bijection of the lemma is `CategoryTheory.tensorRightHomEquiv`, and its mirror form is `CategoryTheory.tensorLeftHomEquiv`. The adjunctions are `CategoryTheory.tensorRightAdjunction` and `CategoryTheory.tensorLeftAdjunction`, an object with a left dual is closed by `CategoryTheory.closedOfHasLeftDual`, and a left rigid category is monoidal closed by `CategoryTheory.monoidalClosedOfLeftRigidCategory`. That last name is a definition and not an instance, for the reasons that Section 8 gives. The unit is its own dual, by `CategoryTheory.exactPairingUnit`, and exact pairings of $X_1$ and $Y_1$ and of $X_2$ and $Y_2$ give an exact pairing of $X_1 \otimes X_2$ and $Y_2 \otimes Y_1$, by `CategoryTheory.ExactPairing.tensor` (Exercise 3).

For examples, `FGModuleCat.rightRigidCategory` makes the finite-dimensional vector spaces over a field a right rigid category, and `Action.instRigidCategory` makes the representations of a group in a rigid category rigid. In a braided category a right dual is a left dual, by `CategoryTheory.BraidedCategory.exactPairing_swap` (Exercise 7).

### Exercises

1. (A) Show that $\mathbb{1}$ with the unitors is an exact pairing of $\mathbb{1}$ and $\mathbb{1}$, and that $f \mapsto f^\vee$ sends isomorphisms to isomorphisms.
2. (A) Let $X$ have a right dual. Use the lemma to give a bijection $\mathrm{Hom}(X, Y) \cong \mathrm{Hom}(\mathbb{1}, Y \otimes X^\vee)$. For finite-dimensional vector spaces, compare it with the isomorphism $\mathrm{Hom}(V, W) \cong W \otimes V^*$.
3. (B) Let $(\eta_1, \varepsilon_1)$ be an exact pairing of $X_1$ and $Y_1$, and $(\eta_2, \varepsilon_2)$ one of $X_2$ and $Y_2$. Show that $(\mathrm{id}_{X_1} \otimes \eta_2 \otimes \mathrm{id}_{Y_1}) \circ \eta_1$ and $\varepsilon_2 \circ (\mathrm{id}_{Y_2} \otimes \varepsilon_1 \otimes \mathrm{id}_{X_2})$ are an exact pairing of $X_1 \otimes X_2$ and $Y_2 \otimes Y_1$. Conclude that $(X_1 \otimes X_2)^\vee \cong X_2^\vee \otimes X_1^\vee$.
4. (B) Show that the morphism $\varphi$ of the theorem on unique duals satisfies $(\mathrm{id}_X \otimes \varphi) \circ \eta_1 = \eta_2$ and $\varepsilon_2 \circ (\varphi \otimes \mathrm{id}_X) = \varepsilon_1$, and that it is the only morphism with the first property.
5. (B) Show that in a cartesian monoidal category (Section 6) an object with a right dual is terminal.
6. (B) Let $X$ have a right dual. Show that the functor $X^\vee \otimes -$ is left adjoint to $X \otimes -$. Conclude that $X \otimes -$ preserves all limits that exist.
7. (B) Let $C$ be braided with the braiding $\beta$, and let $\eta$ and $\varepsilon$ be an exact pairing of $X$ and $Y$. Show that $\beta^{-1}_{Y, X} \circ \eta$ and $\varepsilon \circ \beta_{X, Y}$ are an exact pairing of $Y$ and $X$. Conclude that a right rigid braided category is rigid.
8. (C) Let $R$ be a commutative ring. Show that an $R$-module $M$ with a right dual in the category of $R$-modules is finitely generated. Then show that $M$ is a direct summand of a module $R^n$, so that $M$ is projective.

### Notes and history

Rigid categories are also called autonomous categories, and a symmetric rigid category is also called compact closed. The zigzag identities have the same form as the triangle identities of an adjunction in Chapter 5, and the name of the mate comes from this. In the bicategory with one object built from a monoidal category, an exact pairing is an adjunction. Rigid categories are the base of the theory of tensor categories and of the categories of representations of quantum groups, where the duals give traces and dimensions of objects.

### Reference

<?reference?>
