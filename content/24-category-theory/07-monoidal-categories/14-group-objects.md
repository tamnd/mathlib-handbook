---
title: Group objects
kind: api
modules:
  - Mathlib.CategoryTheory.Monoidal.Grp
  - Mathlib.CategoryTheory.Monoidal.CommGrp_
  - Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
  - Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
  - Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits
  - Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
  - Mathlib.CategoryTheory.Monoidal.Internal.Types.CommGrp_
  - Mathlib.CategoryTheory.Monoidal.Cartesian.Normal
  - Mathlib.CategoryTheory.Monoidal.Cartesian.ShrinkYoneda
explains:
  E2: [CategoryTheory.GrpObj, CategoryTheory.Grp, CategoryTheory.GrpObj.isPullback, CategoryTheory.GrpObj.inv_hom, CategoryTheory.Functor.mapGrp, CategoryTheory.yonedaGrp, CategoryTheory.CommGrp, grpTypeEquivalenceGrp, CategoryTheory.IsMonHom.Normal, CategoryTheory.shrinkYonedaMon, CategoryTheory.IsMonHom.normal_iff_normal_monoidHom]
  E1: auto
lower:
  CategoryTheory.IsMonHom.Normal: "the internal form of a normal subgroup for group objects, used in the theory of group schemes; normal_iff_normal_monoidHom reduces it to Subgroup.Normal"
  CategoryTheory.IsMonHom.normal_iff_normal_monoidHom: "the Yoneda reduction of IsMonHom.Normal to Subgroup.Normal for the groups of points Hom(X, G), a tool for group schemes"
families: []
requires: [V24.C03, V24.C04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Group objects

### Overview

A group object in a cartesian monoidal category $C$ is a monoid object $G$ with an inverse map $\iota : G \to G$ such that $g \cdot \iota(g) = 1$ and $\iota(g) \cdot g = 1$, in the sense of the generalized elements of Section 12. Group objects in sets are groups. Group objects in topological spaces are topological groups. Group objects in smooth manifolds are Lie groups, and group objects in schemes over $S$ are group schemes over $S$.

The inverse needs the diagonal $G \to G \times G$, so the theory needs a cartesian monoidal category. This section collects the definitions, the fact that maps of monoid objects respect inverses, the Yoneda description of group objects, limits of group objects, the comparison with ordinary groups, and normal subgroup objects.

### The library around it

#### The definition

Let $C$ be a cartesian monoidal category. The class `CategoryTheory.GrpObj X` extends `CategoryTheory.MonObj X` with the inverse `CategoryTheory.GrpObj.inv`, written $\iota$, and two axioms:
$$\langle \iota, \mathrm{id} \rangle \gg \mu = (X \to \mathbb{1}) \gg \eta, \qquad \langle \mathrm{id}, \iota \rangle \gg \mu = (X \to \mathbb{1}) \gg \eta.$$
The additive version is `CategoryTheory.AddGrpObj`. The unit object is a group object by `CategoryTheory.GrpObj.instTensorUnit`, and the product of two group objects is a group object by `CategoryTheory.GrpObj.tensorObj.instTensorObj`, with the inverse given by `CategoryTheory.GrpObj.tensorObj.inv_def`.

The bundled category `CategoryTheory.Grp C` has a group object as an object and a map of monoid objects as a map. It is a full subcategory of `CategoryTheory.Mon C`, by the inclusion `CategoryTheory.Grp.forget₂Mon` and the fully faithful structure `CategoryTheory.Grp.fullyFaithfulForget₂Mon`. The trivial group is a zero object, by `CategoryTheory.Grp.isZero_trivial`. The category is cartesian monoidal with the products of the underlying objects, by `CategoryTheory.Grp.instCartesianMonoidalCategory`.

#### Maps of monoid objects respect inverses

For ordinary groups, a monoid map is automatically a group map. The same is true for group objects, and the library proves it from a diagram fact.

**Proposition.** Let $G$ be a group object. The square with the maps $\mu \otimes G$ and $(G \otimes \mu)$ after the associator from $G \otimes G \otimes G$ to $G \otimes G$, and $\mu$ from $G \otimes G$ to $G$ on both sides, is a pullback.

*Proof.* In terms of generalized elements, a pair of points $(a, b)$ and $(c, d)$ of $G \times G$ with $ab = cd$ must come from a unique triple. The triple is $(a, a^{-1}c, d)$: then $(a \cdot a^{-1}c, d) = (c, d)$ and $(a, a^{-1}c \cdot d) = (a, b)$, because $a^{-1}cd = a^{-1}ab = b$. Uniqueness holds because the first and last coordinates are fixed and the middle one is $a^{-1}c$. $\square$

This is `CategoryTheory.GrpObj.isPullback`. The docstring says that a monoid object whose associativity square is a pullback is a group object, but that this converse is not in the file. From the proposition, `CategoryTheory.GrpObj.inv_hom` says that for a map of monoid objects $f$ between group objects, $\iota \gg f = f \gg \iota$. Two group structures with the same monoid structure are equal, by `CategoryTheory.GrpObj.ext`. Conversely, `CategoryTheory.GrpObj.ofInvertible` makes a monoid object into a group object when each generalized element $X \to G$ is invertible in the monoid $\mathrm{Hom}(X, G)$.

For a monoidal functor $F$ between cartesian monoidal categories, `CategoryTheory.Functor.mapGrp` is the functor from `CategoryTheory.Grp C` to `CategoryTheory.Grp D` that applies $F$ to the object and the structure maps. It is compatible with composition and identities, by `CategoryTheory.Functor.mapGrpCompIso` and `CategoryTheory.Functor.mapGrpIdIso`. An adjunction or an equivalence of such functors gives an adjunction or an equivalence of the categories of group objects.

#### Group objects by Yoneda

For a group object $G$, the monoid $\mathrm{Hom}(X, G)$ of Section 12 is a group, with the inverse of $f$ equal to $f \gg \iota$. The instance is `CategoryTheory.Hom.group`, and the formula is `CategoryTheory.Hom.inv_def`.

**Theorem.** The functor `CategoryTheory.yonedaGrp`, from `CategoryTheory.Grp C` to presheaves of groups on $C$, is fully faithful. Its essential image is the presheaves of groups whose underlying presheaf of sets is representable.

The proof is the proof of Section 12 with the inverse added. The full and faithful structure is `CategoryTheory.yonedaGrpFullyFaithful`, the image is `CategoryTheory.essImage_yonedaGrp`, and the group object from a representation is `CategoryTheory.GrpObj.ofRepresentableBy`. The rules for the composition of generalized elements with inverses are `CategoryTheory.GrpObj.comp_inv` and `CategoryTheory.GrpObj.inv_comp`.

The module `Mathlib.CategoryTheory.Monoidal.Cartesian.ShrinkYoneda` treats a locally small category whose hom types live in a larger universe than needed. The functors `CategoryTheory.shrinkYonedaMon` and `CategoryTheory.shrinkYonedaGrp` are the Yoneda functors to presheaves of monoids and of groups with values in the smaller universe.

#### Limits of group objects

**Theorem.** If $C$ has limits of shape $J$, then `CategoryTheory.Grp C` has limits of shape $J$, and the forgetful functors to `CategoryTheory.Mon C` and to $C$ create them.

*Proof sketch.* Take the limit $L$ in `CategoryTheory.Mon C`, from Section 12. To make $L$ a group object it is enough, by `CategoryTheory.GrpObj.ofInvertible`, that each generalized element $X \to L$ is invertible. The shrunk Yoneda functor preserves limits, so $\mathrm{Hom}(X, L)$ is the limit of the monoids $\mathrm{Hom}(X, F(j))$. Each of these is a group, and a limit of groups computed in monoids is a group. $\square$

The group object is `CategoryTheory.Grp.limitAux` in `Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits`.

#### Commutative group objects

Let $C$ be cartesian and braided. The structure `CategoryTheory.CommGrp C` bundles an object with a group structure and a commutativity proof, and the abbreviation `CategoryTheory.CommGrpObj` is the pair of the two classes. The inclusions are `CategoryTheory.CommGrp.forget₂Grp` and `CategoryTheory.CommGrp.forget₂CommMon`, both fully faithful. For a commutative group object $A$, the maps from any group object $G$ to $A$ form a commutative group, and the functor `CategoryTheory.yonedaCommGrpGrp` records this as a functor from `CategoryTheory.CommGrp C` to presheaves of commutative groups on `CategoryTheory.Grp C`.

#### Group objects in types

In the category of types, a group object is a group: the instance `GrpTypeEquivalenceGrp.grpGroup` and the equivalence `grpTypeEquivalenceGrp` between `CategoryTheory.Grp (Type u)` and `GrpCat`. The commutative version is `commGrpTypeEquivalenceCommGrp`. Both equivalences are compatible with the forgetful functors to types.

#### Normal subgroup objects

The conjugation map `CategoryTheory.GrpObj.conj` from $G \otimes G$ to $G$ is $(g, h) \mapsto g h g^{-1}$.

**Definition (Normal subgroup object).** A map $\varphi : H \to G$ of group objects is normal when it is a monomorphism, a map of monoid objects, and the composite of $G \otimes \varphi$ with conjugation factors through $\varphi$. The class is `CategoryTheory.IsMonHom.Normal`.

**Proposition.** A mono map of monoid objects $\varphi : H \to G$ is normal if and only if, for each object $X$, the image of $\mathrm{Hom}(X, H)$ in $\mathrm{Hom}(X, G)$ is a normal subgroup.

*Proof.* Suppose that $\psi : G \otimes H \to H$ satisfies $\psi \gg \varphi = (G \otimes \varphi) \gg \mathrm{conj}$. For $g : X \to G$ and $h : X \to H$, the element $g \, (h \gg \varphi) \, g^{-1}$ of $\mathrm{Hom}(X, G)$ is $(g, h) \gg \psi \gg \varphi$, so it is in the image. Conversely, suppose that each image is normal. For each $X$, $g$ and $h$ there is an $h'(g, h) : X \to H$ with $h'(g, h) \gg \varphi = g \, (h \gg \varphi) \, g^{-1}$, and it is unique because $\varphi$ is mono. The uniqueness makes $h'$ natural in $X$, so by the Yoneda lemma it comes from one map $\psi : G \otimes H \to H$. The equation for $\psi$ holds on each $X$, so it holds by the Yoneda lemma. $\square$

::: mathlib
`CategoryTheory.IsMonHom.normal_iff_normal_monoidHom` · `Mathlib.CategoryTheory.Monoidal.Cartesian.Normal`

The hypotheses `[IsMonHom φ]` and `[Mono φ]` are instance arguments. The image is the range of the group homomorphism `CategoryTheory.IsMonHom.monoidHom φ X`, and normality is `Subgroup.Normal`.

<?decl CategoryTheory.IsMonHom.normal_iff_normal_monoidHom?>
:::

The result is `CategoryTheory.IsMonHom.normal_iff_normal_monoidHom`. The docstring says that this predicate is used in the study of group schemes. In a braided category each mono map into a commutative group object is normal.

#### Common errors

1. `CategoryTheory.GrpObj` needs a cartesian monoidal category. In a general monoidal category, such as abelian groups with the tensor product, there is no diagonal and the inverse axioms cannot be stated.
2. A map in `CategoryTheory.Grp C` has two layers: the field hom of $f$ is a map in `CategoryTheory.Mon C`, and its own field hom is a map in $C$. Use `CategoryTheory.Grp.homMk` to build a map from a map of the underlying objects with an instance of `CategoryTheory.IsMonHom`.
3. The equivalence with ordinary groups is `grpTypeEquivalenceGrp`, at the root namespace. It is not a name under `CategoryTheory.Grp`.

### Exercises

1. (A) Show from the axioms that the inverse of a group object satisfies $\iota \gg \iota = \mathrm{id}$.
2. (A) Show that the product of two group objects is a group object in which the inverse is $\iota \times \iota$.
3. (B) Show directly with generalized elements that a map of monoid objects between group objects commutes with the inverses.
4. (B) Show that in the category of topological spaces the group objects are the topological groups.
5. (B) Show that the kernel of a map of group objects, the pullback of the unit, is a normal subgroup object.
6. (C) Prove that a monoid object whose associativity square is a pullback has a unique inverse map that makes it a group object.

### Reference

<?reference?>
