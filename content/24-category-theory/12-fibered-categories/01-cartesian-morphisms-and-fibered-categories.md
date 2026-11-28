---
title: Cartesian morphisms and fibered categories
kind: api
modules:
  - Mathlib.CategoryTheory.FiberedCategory.HomLift
  - Mathlib.CategoryTheory.FiberedCategory.Cartesian
  - Mathlib.CategoryTheory.FiberedCategory.Cocartesian
  - Mathlib.CategoryTheory.FiberedCategory.Fibered
  - Mathlib.CategoryTheory.FiberedCategory.Fiber
  - Mathlib.CategoryTheory.FiberedCategory.HasFibers
explains:
  E2: [CategoryTheory.Functor.IsHomLift, CategoryTheory.Functor.IsCartesian, CategoryTheory.Functor.IsStronglyCartesian, CategoryTheory.Functor.IsCocartesian, CategoryTheory.Functor.IsPreFibered, CategoryTheory.Functor.IsFibered, CategoryTheory.Functor.IsPreFibered.pullbackObj, CategoryTheory.Functor.Fiber, CategoryTheory.Functor.Fiber.fiberInclusion, HasFibers]
  E1: auto
families: []
requires: [V24.C01, V24.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Cartesian morphisms and fibered categories

### Overview

Let $p : \mathcal{X} \to \mathcal{S}$ be a functor. Think of $\mathcal{S}$ as a base category, for example a category of schemes or of topological spaces, and of an object $a$ of $\mathcal{X}$ with $p(a) = S$ as a structure over $S$, for example a sheaf or a vector bundle on $S$. A morphism $\varphi : a \to b$ of $\mathcal{X}$ lies over the morphism $p(\varphi)$ of the base. The fiber of $p$ over $S$ is the category of the objects over $S$ and the morphisms over the identity of $S$.

A morphism $\varphi : a \to b$ over $f : R \to S$ is cartesian when it behaves like a pullback: each morphism into $b$ over $f$ factors through $\varphi$ in a unique way by a morphism over the identity of $R$. The functor $p$ is a fibered category when each morphism $f : R \to p(b)$ has a cartesian lift with target $b$ and cartesian morphisms are closed under composition. Then $b$ has a pullback $f^* b$ in the fiber over $R$, which is unique up to a unique isomorphism. Fibered categories are the setting of descent theory and of stacks. Inverse images of sheaves, pullbacks of vector bundles and the codomain functor of a category with pullbacks are examples.

This section describes the predicate of lying over a morphism, cartesian and strongly cartesian morphisms, their duals, fibered categories with their chosen pullbacks, and the two descriptions of fibers in the library. The section needs only categories and functors from Chapters 1 and 2.

### The library around it

#### Morphisms over a morphism

Let `p : 𝒳 ⥤ 𝒮`, `f : R ⟶ S` in the base and `φ : a ⟶ b` in `𝒳`. The class `Functor.IsHomLift p f φ` says that $\varphi$ lies over $f$. It is an inductive class with one constructor: `p.map φ` is lifted by `φ`. So `IsHomLift p f φ` holds exactly when $p(a) = R$, $p(b) = S$, and $p(\varphi)$ is $f$ after these identifications. The definition avoids an equation between morphisms of different types. The lemmas `IsHomLift.domain_eq` and `IsHomLift.codomain_eq` give $p(a) = R$ and $p(b) = S$, and `IsHomLift.fac` writes $f$ as $p(\varphi)$ between two `eqToHom` morphisms. The constructor `IsHomLift.of_fac` goes the other way, and `IsHomLift.of_commSq` takes a commutative square.

Instances close the predicate under the operations of a category. Identities lie over identities, the composite of $\varphi$ over $f$ and $\psi$ over $g$ lies over $f \gg g$ by `IsHomLift.comp`, and composition with identities and with `eqToHom` morphisms does not change the predicate. For isomorphisms, `IsHomLift.isoOfIsoLift` turns an isomorphism of `𝒳` over $f$ into an isomorphism of the base, and `IsHomLift.isIso_of_lift_isIso` says that $f$ is an isomorphism when $\varphi$ is one.

#### Cartesian morphisms

The class `Functor.IsCartesian p f φ` says that $\varphi$ lies over $f$ and that each $\varphi' : a' \to b$ over $f$ factors as $\chi \gg \varphi$ for a unique $\chi : a' \to a$ over the identity of $R$. The factorization is `IsCartesian.map p f φ φ'`, with `IsCartesian.fac` for the equation and `IsCartesian.map_uniq` for the uniqueness. The source of a cartesian lift is unique up to isomorphism: `IsCartesian.domainUniqueUpToIso p f φ φ'` is an isomorphism $a' \cong a$ over the identity, for two cartesian morphisms $\varphi$ and $\varphi'$ over $f$ with target $b$.

The class `Functor.IsStronglyCartesian p f φ` asks for more. Each $\varphi' : a' \to b$ over a composite $g \gg f$ factors as $\chi \gg \varphi$ for a unique $\chi$ over $g$. The factorization is `IsStronglyCartesian.map`. A strongly cartesian morphism is cartesian, by an instance. Strongly cartesian morphisms compose, by `IsStronglyCartesian.comp`, and satisfy a cancellation law, `IsStronglyCartesian.of_comp`. An isomorphism over $f$ is strongly cartesian, and a strongly cartesian morphism over an isomorphism is an isomorphism, by `IsStronglyCartesian.isIso_of_base_isIso`.

The module `Mathlib.CategoryTheory.FiberedCategory.Cocartesian` gives the dual notions. The class `Functor.IsCocartesian p f φ` asks that each $\varphi' : a \to b'$ over $f$ factors as $\varphi \gg \chi$ for a unique $\chi$ over the identity of $S$, and `Functor.IsStronglyCocartesian` is the strong form. The results have the same names in the namespaces `IsCocartesian` and `IsStronglyCocartesian`, such as `IsCocartesian.codomainUniqueUpToIso`.

#### Fibered categories

The class `Functor.IsPreFibered p` asks that each morphism $f : R \to p(a)$ of the base has a cartesian lift with target $a$. The class `Functor.IsFibered p` extends it and asks that the composite of two cartesian morphisms is cartesian. In a fibered category each cartesian morphism is strongly cartesian, by the instance `Functor.IsFibered.isStronglyCartesian_of_isCartesian`. Conversely, `Functor.IsFibered.of_exists_isStronglyCartesian` proves that $p$ is fibered when each morphism has a strongly cartesian lift. This is the usual definition of a fibered category in the literature.

A prefibered category has chosen pullbacks. For `ha : p.obj a = S` and `f : R ⟶ S`, the object `Functor.IsPreFibered.pullbackObj ha f` is a choice of $f^* a$, and `Functor.IsPreFibered.pullbackMap ha f : pullbackObj ha f ⟶ a` is a cartesian morphism over $f$. The lemma `Functor.IsPreFibered.pullbackObj_proj` says that the chosen object lies over $R$. In a fibered category the pullbacks compose up to isomorphism: `Functor.IsFibered.pullbackPullbackIso` identifies $(g \gg f)^* a$ with $g^* (f^* a)$. The choices are made with the axiom of choice, so these isomorphisms are not equalities, and a fibered category is not a functor from $\mathcal{S}^{op}$ to categories without more work. Chapter 10 describes the pseudofunctors that make this precise.

#### Fibers

The library has two descriptions of the fiber over $S$. The intrinsic one is `Functor.Fiber p S`, the subtype of the objects $a$ with $p(a) = S$, with the morphisms of $\mathcal{X}$ that lie over the identity of $S$. The functor `Functor.Fiber.fiberInclusion` includes it into $\mathcal{X}$. It is faithful, and `Functor.Fiber.fiberInclusionCompIsoConst` says that its composite with $p$ is the constant functor at $S$. The constructors `Functor.Fiber.mk` and `Functor.Fiber.homMk` build objects and morphisms of the fiber. A functor $F : C \to \mathcal{X}$ whose composite with $p$ is constant at $S$ factors through the fiber, by `Functor.Fiber.inducedFunctor`.

The intrinsic fiber uses an equality of objects of the base, which is often not the natural definition. In the Grothendieck construction of a pseudofunctor $F$, the fiber over $S$ should be the category $F(S)$ itself. The class `HasFibers p` gives this freedom. It has, for each $S$, a category `HasFibers.Fib p S` and a functor `HasFibers.ι S : Fib p S ⥤ 𝒳` whose composite with $p$ is equal to the constant functor, such that the induced functor `HasFibers.inducedFunctor p S` to `Fiber p S` is an equivalence. The definition `HasFibers.canonical p` takes the intrinsic fibers. In a prefibered category, `HasFibers.mkPullback f ha` is a pullback in `Fib p R`, and `HasFibers.fiber_factorization` factors each morphism $\varphi$ over $f$ as a morphism in the fiber followed by a strongly cartesian morphism.

| Lean name | Statement |
|---|---|
| `IsHomLift.fac` | a morphism over $f$ maps to $f$ up to the identifications of the objects |
| `IsCartesian.map_uniq` | the factorization through a cartesian morphism is unique |
| `IsStronglyCartesian.comp` | strongly cartesian morphisms are closed under composition |
| `Functor.IsFibered.of_exists_isStronglyCartesian` | strongly cartesian lifts of all morphisms make $p$ fibered |
| `HasFibers.fiber_factorization` | each morphism factors as a morphism in a fiber and a cartesian morphism |

#### Common errors

1. `IsHomLift p f φ` is a class, not an equation `p.map φ = f`. When the types of the objects differ, use `IsHomLift.fac` or `IsHomLift.fac'`, and do not rewrite with an equality of morphisms.
2. A cartesian morphism need not be strongly cartesian when $p$ is only prefibered. The instance that gives `IsStronglyCartesian` from `IsCartesian` needs `IsFibered p`.
3. `HasFibers.Fib p S` is only equivalent to `Fiber p S`, not equal to it. Pass between the two with `HasFibers.inducedFunctor` and the class `IsEquivalence` of that functor.

### Exercises

1. (A) Let $C$ have pullbacks, and let $p : \mathrm{Arrow}(C) \to C$ send a morphism to its codomain. Show that a morphism of arrows is cartesian if and only if its square is a pullback square.
2. (A) Show that an isomorphism over $f$ is cartesian.
3. (B) Prove that two cartesian morphisms over the same $f$ with the same target have isomorphic sources, by an isomorphism over the identity.
4. (B) Show that a functor $p$ that is an isomorphism of categories is fibered, and show that each of its fibers has exactly one object and only the identity morphism.
5. (B) Let $p$ be fibered. Prove that each cartesian morphism is strongly cartesian.
6. (C) Let $p$ be fibered and let $f : R \to S$. Construct a pullback functor $f^* : \mathrm{Fiber}(p, S) \to \mathrm{Fiber}(p, R)$ from the chosen pullbacks, and show that $(g \gg f)^*$ is isomorphic to $f^* \gg g^*$.

### Reference

<?reference?>
