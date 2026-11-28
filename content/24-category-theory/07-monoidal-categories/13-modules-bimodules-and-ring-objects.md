---
title: Modules, bimodules and ring objects
kind: api
modules:
  - Mathlib.CategoryTheory.Monoidal.Mod
  - Mathlib.CategoryTheory.Monoidal.Bimod
  - Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
  - Mathlib.CategoryTheory.Monoidal.Internal.Module
  - Mathlib.CategoryTheory.Monoidal.Ring
  - Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
explains:
  E2: [CategoryTheory.ModObj, CategoryTheory.IsModHom, CategoryTheory.Mod, CategoryTheory.Mod.comap, Bimod, Bimod.tensorBimod, Bimod.monBicategory, ModuleCat.monModuleEquivalenceAlgebra, CategoryTheory.RingObj, CategoryTheory.yonedaRing]
  E1: auto
families: []
requires: [V24.C04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Modules, bimodules and ring objects

### Overview

A monoid object $A$ in a monoidal category can act on other objects, as a ring acts on its modules. This section collects the library on module objects, on bimodule objects and on ring objects.

A module object over $A$ is an object $X$ with an action $A \otimes X \to X$ that is associative and unital. The library states this more generally: $A$ lives in a monoidal category $C$ that acts on a category $D$, as in Section 9, and $X$ lives in $D$. A bimodule object has a left and a right action that commute. When coequalizers exist and the tensor product preserves them, bimodules can be tensored over the middle monoid, and the monoid objects, bimodules and bimodule maps form a bicategory.

Two more modules connect the theory to algebra. Monoid objects in the category of $R$-modules are $R$-algebras. In a cartesian monoidal category, a ring object is an object with an internal commutative group structure and an internal monoid structure that distributes over it; its hom sets are rings.

### The library around it

#### Module objects

Let $C$ be a monoidal category with a left action on a category $D$, and let $M$ be a monoid object of $C$. The class `CategoryTheory.ModObj M X` holds a map `CategoryTheory.ModObj.smul`, written $\gamma : M \odot X \to X$, with the axioms
$$(\eta \odot X) \gg \gamma = \lambda_X, \qquad (\mu \odot X) \gg \gamma = \alpha \gg (M \odot \gamma) \gg \gamma.$$
These are the two laws of a monoid action. The additive version is `CategoryTheory.AddModObj`, generated from the same source. The instance `CategoryTheory.ModObj.regular` makes $M$ a module over itself with $\gamma = \mu$, for the self action of $C$.

A map $f : X \to Y$ of module objects satisfies $\gamma_X \gg f = (M \odot f) \gg \gamma_Y$; the class is `CategoryTheory.IsModHom`. The bundled category is `CategoryTheory.Mod D M`, with the forgetful functor `CategoryTheory.Mod.forget` to $D$ and the regular module `CategoryTheory.Mod.regular`.

A map of monoid objects $f : A \to B$ gives restriction of scalars: a $B$-module $X$ becomes an $A$-module with the action $(f \odot X) \gg \gamma$. The construction on objects is `CategoryTheory.Mod.scalarRestriction`, and the functor is `CategoryTheory.Mod.comap` from `CategoryTheory.Mod D B` to `CategoryTheory.Mod D A`.

**Example.** In the category of abelian groups with the tensor product, a monoid object is a ring $R$ and a module object over it is a left $R$-module. Restriction of scalars along a ring map is the usual restriction.

#### Module objects in cartesian categories

Let $C$ be cartesian monoidal and let $M$ act on $X$. For each object $Z$, the monoid $\mathrm{Hom}(Z, M)$ of Section 12 acts on the set $\mathrm{Hom}(Z, X)$ by $m \cdot x = \langle m, x \rangle \gg \gamma$. This is the instance `CategoryTheory.Hom.mulAction`. A map of module objects gives a map of these actions, by `CategoryTheory.IsModHom.mulActionHom`. Each object is a module over each monoid by the trivial action through the projection, by `CategoryTheory.Mod.trivialAction`. The map `CategoryTheory.ModObj.leftSMul` is $(m, x) \mapsto (m \cdot x, x)$, from $M \times X$ to $X \times X$; it is the starting point for orbit and quotient constructions.

#### Bimodule objects

Let $C$ be monoidal and let $A$ and $B$ be monoid objects. The structure `Bimod A B` holds an object $X$ with a left action $A \otimes X \to X$, a right action $X \otimes B \to X$, the unit and associativity laws for each, and the middle associativity law
$$(\mathrm{actLeft} \otimes B) \gg \mathrm{actRight} = \alpha \gg (A \otimes \mathrm{actRight}) \gg \mathrm{actLeft}.$$
The regular bimodule `Bimod.regular A` is $A$ with the two actions given by $\mu$.

Let $P$ be a bimodule from $R$ to $S$ and $Q$ one from $S$ to $T$. Their tensor product is the coequalizer
$$P \otimes S \otimes Q \rightrightarrows P \otimes Q \to P \otimes_S Q$$
of the right action of $S$ on $P$ and the left action of $S$ on $Q$. This object is `Bimod.TensorBimod.X P Q`.

**Theorem.** Let $C$ have coequalizers, and let each functor $X \otimes -$ and $- \otimes X$ preserve colimits. Then the tensor product over the middle monoid makes a bimodule `Bimod.tensorBimod P Q` from $R$ to $T$. The associativity and unit isomorphisms `Bimod.associatorBimod`, `Bimod.leftUnitorBimod` and `Bimod.rightUnitorBimod` make the monoid objects of $C$ a bicategory, `Bimod.monBicategory`.

*Proof sketch.* The left action of $R$ on $P \otimes_S Q$ comes from $R \otimes P \otimes Q \to P \otimes Q$, because $R \otimes -$ preserves the coequalizer and the left action commutes with the two maps. The right action is similar. For the associator, $(P \otimes_S Q) \otimes_T L$ and $P \otimes_S (Q \otimes_T L)$ are both quotients of $P \otimes Q \otimes L$ by the same relations, because the tensor product preserves coequalizers in each variable. For the unitors, the coequalizer of $R \otimes R \otimes P \rightrightarrows R \otimes P$ is $P$, with the action as the quotient map. $\square$

`Bimod.monBicategory` is a definition, not an instance. Chapter 10 has the general theory of bicategories.

**Example.** For $C$ the category of abelian groups, the bicategory has rings as objects, bimodules as 1-morphisms and bimodule maps as 2-morphisms. The composition of 1-morphisms is the tensor product over the middle ring. This is the Morita bicategory.

#### Monoid objects in modules

Let $R$ be a commutative ring. A monoid object in the category of $R$-modules is an $R$-module $A$ with a bilinear associative multiplication and a unit, so it is an $R$-algebra.

**Theorem.** There is an equivalence `ModuleCat.monModuleEquivalenceAlgebra` between `CategoryTheory.Mon (ModuleCat R)` and `AlgCat R`. Its composite with the forgetful functors to $R$-modules is isomorphic to the forgetful functor, by `ModuleCat.monModuleEquivalenceAlgebraForget`.

The ring structure on a monoid object is `ModuleCat.MonModuleEquivalenceAlgebra.MonObj.toRing`, and the algebra structure is a scoped instance. The functor in the other direction is `ModuleCat.MonModuleEquivalenceAlgebra.inverse`.

#### Ring objects

Let $C$ be cartesian monoidal. The class `CategoryTheory.RingObj R` holds an internal group structure on $R$ for the addition, with commutative addition, and an internal monoid structure for the multiplication. The axioms `CategoryTheory.RingObj.mul_add` and `CategoryTheory.RingObj.add_mul` say that the multiplication distributes over the addition; they are stated with the diagonal maps `CategoryTheory.CartesianMonoidalCategory.lift`. The class `CategoryTheory.CommRingObj` adds that the multiplication is commutative. A map that respects both structures satisfies `CategoryTheory.IsRingHom`.

For each object $X$, the set $\mathrm{Hom}(X, R)$ is a ring, by `CategoryTheory.Hom.ring`, and a commutative ring when $R$ is commutative, by `CategoryTheory.Hom.commRing`. The bundled categories are `CategoryTheory.RingObjCat C` and `CategoryTheory.CommRingObjCat C`, with the forgetful functors `CategoryTheory.RingObjCat.forget` to $C$ and `CategoryTheory.RingObjCat.forget₂Mon` to the monoid objects.

The module `Mathlib.CategoryTheory.Monoidal.Cartesian.Ring` builds the Yoneda functor `CategoryTheory.yonedaRing` from `CategoryTheory.RingObjCat C` to presheaves of rings, with the value `CategoryTheory.yonedaRingObj R` at $R$, and the commutative versions `CategoryTheory.yonedaCommRingObj` and `CategoryTheory.yonedaCommRing`.

**Example.** In the category of schemes over a base $S$, the affine line $\mathbb{A}^1_S$ is a commutative ring object. Its ring of maps from $X$ is the ring of global functions on $X$.

#### Common errors

1. `CategoryTheory.ModObj` takes the action of $C$ on $D$ as an instance argument. For a module object in $C$ itself, Lean uses the self action `CategoryTheory.MonoidalCategory.selfLeftAction`; the action map is then $M \otimes X \to X$.
2. `Bimod` and its operations are at the root namespace, not in the namespace CategoryTheory. Write `Bimod.tensorBimod`, with no prefix.
3. The bicategory `Bimod.monBicategory` needs coequalizers and the preservation of colimits by tensor products on both sides. Without them the tensor product of bimodules is not defined.

### Exercises

1. (A) Show that the regular module of a monoid object satisfies the two module axioms, using the associativity and the unit laws of the monoid.
2. (A) In the category of sets, describe a module object over a monoid $M$ and a map of module objects.
3. (B) Show that restriction of scalars along the identity of a monoid object is the identity functor of `CategoryTheory.Mod D M`.
4. (B) For rings $R$ and $S$ and the regular bimodule $R$, show that $R \otimes_R P \cong P$ for a bimodule $P$ from $R$ to $S$.
5. (B) Show that in the category of sets a ring object is a ring.
6. (C) Prove that the tensor product of bimodules over the trivial monoid $\mathbb{1}$ is the tensor product of the underlying objects.

### Reference

<?reference?>
