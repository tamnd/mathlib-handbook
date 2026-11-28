---
title: The category of categories and of quivers
kind: api
modules:
  - Mathlib.CategoryTheory.Category.Cat.Adjunction
  - Mathlib.CategoryTheory.Category.Cat.AsSmall
  - Mathlib.CategoryTheory.Category.Cat.CartesianClosed
  - Mathlib.CategoryTheory.Category.Cat.Colimit
  - Mathlib.CategoryTheory.Category.Cat.Limit
  - Mathlib.CategoryTheory.Category.Cat.Op
  - Mathlib.CategoryTheory.Category.Cat.Terminal
  - Mathlib.CategoryTheory.Category.Quiv
  - Mathlib.CategoryTheory.Category.ReflQuiv
explains:
  E2: [CategoryTheory.Cat.instHasLimits, CategoryTheory.Cat.instHasColimits, CategoryTheory.Cat.isTerminalDiscretePUnit, CategoryTheory.Cat.cartesianClosed, CategoryTheory.Cat.connectedComponentsTypeToCatAdj, CategoryTheory.Cat.typeToCatObjectsAdj, CategoryTheory.Cat.opEquivalence, CategoryTheory.Quiv.adj, CategoryTheory.Quiv.pathsEquiv, CategoryTheory.ReflQuiv.adj]
  E1: auto
families: []
requires: [V24.C01, V24.C02, V24.C04, V24.C05, V24.C07]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The category of categories and of quivers

### Overview

Chapter 2 defines `Cat`, the category whose objects are the categories of a fixed universe and whose morphisms are the functors. This section is the API of `Cat` as a category: its limits and colimits, its cartesian closed structure, its terminal object, the functor that takes the opposite category, and the adjunctions between `Cat` and the category of types. The section also covers the categories `Quiv` of quivers and `ReflQuiv` of reflexive quivers, and the free category on a quiver as a left adjoint.

The natural transformations between functors make `Cat` a bicategory, and this is the first example of the next sections. Here only the functors matter. The universe levels are important: `Cat.{v, u}` holds the categories with objects in `Type u` and morphisms in `Type v`, and it is itself a category with objects in `Type (max u v + 1)`.

### The library around it

#### Limits and colimits in Cat

**Proposition.** The category `Cat` has all small limits, and the functor `Cat.objects` that takes the type of objects preserves them.

*Proof sketch.* Let $F : J \to \mathrm{Cat}$ be a diagram. The objects of the limit category are the limit of the types of objects, that is the families $(x_j)$ with $F(u)(x_j) = x_k$ for each $u : j \to k$. For two such families $x$ and $y$, the morphisms from $x$ to $y$ are the limit of the diagram of sets $j \mapsto \mathrm{Hom}(x_j, y_j)$, and composition is componentwise. The projections are functors, and a cone over $F$ gives a functor into this category by the universal property of the limits of sets. $\square$

The construction is in the namespace `Cat.HasLimits`: `Cat.HasLimits.limitConeX` is the limit category, `Cat.HasLimits.homDiagram` is the diagram of Hom sets, and `Cat.HasLimits.limitConeIsLimit` proves the universal property. The instances are `Cat.instHasLimits` and `Cat.instPreservesLimitsObjects`. The terminal object is the category with one object and one morphism: `Cat.isTerminalDiscretePUnit` says that `Discrete PUnit` is terminal, and `Cat.isTerminalOfUniqueOfIsDiscrete` gives the same for any discrete category with one object.

Colimits in `Cat` are harder, because the morphisms of a colimit are composites of morphisms from different categories of the diagram. The module `Mathlib.CategoryTheory.Category.Cat.Colimit` has one declaration, `Cat.instHasColimits`. It does not build the colimit by hand. The nerve functor makes `Cat` a reflective subcategory of the category of simplicial sets, so a colimit in `Cat` is the homotopy category of the colimit of the nerves.

#### Cartesian closed structure

The product of two categories $C \times D$ is their product in `Cat`, and the functor category $C \Rightarrow E$ is an exponential object:
$$\mathrm{Hom}_{\mathrm{Cat}}(C \times D, E) \cong \mathrm{Hom}_{\mathrm{Cat}}(C, D \Rightarrow E).$$
So `Cat` is cartesian closed, `Cat.cartesianClosed`, with the internal hom functor `Cat.exp C`. The isomorphisms of categories `curryingIso` and `flippingIso` express currying and the exchange of the two arguments of a functor of two variables inside `Cat`. The bifunctors of Chapter 2 use the same currying as an equivalence of functor categories.

#### Opposites and size

The functor `Cat.opFunctor` sends a category to its opposite. On a functor $F : C \to D$ it gives $F^{\mathrm{op}} : C^{\mathrm{op}} \to D^{\mathrm{op}}$, so it is covariant. Taking the opposite twice gives back the category up to isomorphism, `Cat.opFunctorInvolutive`, and `Cat.opEquivalence` is the equivalence of `Cat` with itself. The functor `Cat.asSmallFunctor` sends a category to its small model `AsSmall C`, and moves the categories of `Cat.{v, u}` to a universe where objects and morphisms have the same level.

#### Categories and types

There are four functors between categories and types: `Cat.connectedComponents` takes the type of connected components, `typeToCat` sends a type to the discrete category, `Cat.objects` takes the type of objects, and `Codiscrete.functorToCat` sends a type to the codiscrete category.

**Proposition.** These functors form a chain of adjunctions
$$\pi_0 \dashv \mathrm{disc} \dashv \mathrm{ob} \dashv \mathrm{codisc}.$$

*Proof.* A functor from a discrete category $\mathrm{disc}(X)$ to $C$ is the same as a function from $X$ to the objects of $C$, so $\mathrm{disc} \dashv \mathrm{ob}$. A functor from $C$ to a discrete category is constant on each connected component, because each morphism goes to an identity, so it is the same as a function from $\pi_0(C)$, and $\pi_0 \dashv \mathrm{disc}$. A functor into a codiscrete category is the same as a function on objects, since each pair of objects has exactly one morphism, so $\mathrm{ob} \dashv \mathrm{codisc}$. $\square$

The adjunctions are `Cat.connectedComponentsTypeToCatAdj`, `Cat.typeToCatObjectsAdj` and `Codiscrete.adj`. The middle part $\pi_0 \dashv \mathrm{disc} \dashv \mathrm{ob}$ is an adjoint triple in the sense of Chapter 5, with a fully faithful middle functor.

#### Quivers and the free category

A quiver is a type of vertices with a type of arrows between each two vertices, as in Chapter 1, and a prefunctor is a map of quivers. The category `Quiv` has quivers as objects and prefunctors as morphisms, with `Quiv.of` to make an object from a type with a `Quiver` instance. Each category is a quiver, and the functor `Quiv.forget : Cat ⥤ Quiv` forgets the composition. The functor `Cat.free : Quiv ⥤ Cat` sends a quiver $V$ to the path category `Paths V`, whose morphisms are the finite paths of arrows.

**Proposition.** The free category is left adjoint to the forgetful functor from categories to quivers.

*Proof sketch.* A functor from `Paths V` to a category $C$ is fixed by its values on the arrows of $V$, since each path is a composite of arrows, and each prefunctor from $V$ to $C$ extends to paths by composition. This is the bijection `Quiv.pathsEquiv : (Paths V ⥤ C) ≃ (V ⥤q C)`, and it is natural. $\square$

The adjunction is `Quiv.adj`, and `Quiv.lift` extends a prefunctor to a functor. On maps, `Cat.freeMap` sends a prefunctor to the functor on paths, with `Cat.freeMapIdIso` and `Cat.freeMapCompIso` for identities and composites. The isomorphisms `Quiv.isoOfEquiv` and `Quiv.equivOfIso` compare isomorphisms of quivers with equivalences of vertices and arrows.

A *reflexive quiver* has a chosen loop `ReflQuiver.id X` at each vertex, and a map of reflexive quivers keeps these loops. The category of reflexive quivers is `ReflQuiv`, with the forgetful functors `ReflQuiv.forget : Cat ⥤ ReflQuiv` and `ReflQuiv.forgetToQuiv : ReflQuiv ⥤ Quiv`, both faithful. The free category on a reflexive quiver, `Cat.FreeRefl V`, is the path category with the chosen loops identified with the empty paths: it is a quotient of `Paths V` by the relation `Cat.FreeReflRel`. The functor `Cat.freeRefl` is left adjoint to `ReflQuiv.forget`, `ReflQuiv.adj`, and `Cat.FreeRefl.lift` extends a map of reflexive quivers to a functor. Mathlib uses reflexive quivers to build the homotopy category of a simplicial set, from its vertices, edges and degenerate edges.

#### Common errors

1. `Cat.opFunctor` is a covariant functor from `Cat` to `Cat`. It does not send a functor $F : C \to D$ to a functor from $D^{\mathrm{op}}$ to $C^{\mathrm{op}}$.
2. A morphism of `Cat` is a functor, and two functors are equal only in rare cases. Most statements about `Cat` use isomorphisms of functors, and the bicategory structure of the next sections is the right setting for them.
3. `Quiv.forget` remembers only the arrows, not the composition, so `Cat.free` applied to the quiver of a category is a much larger category than the category itself.

### Exercises

1. (A) Show that the product of two categories in `Cat` has the pairs of objects as objects and the pairs of morphisms as morphisms.
2. (A) Use `Cat.typeToCatObjectsAdj` to show that `Cat.objects` preserves limits, and compare with `Cat.instPreservesLimitsObjects`.
3. (B) Show that $\pi_0$ preserves binary products, although a left adjoint need not preserve products.
4. (B) Compute the free category on the quiver with one vertex and one loop, and show that it is the monoid $\mathbb{N}$ seen as a category.
5. (B) Compute the free category on the reflexive quiver with one vertex and only the chosen loop, and show that it is the terminal category.
6. (C) Let $[1]$ be the category with two objects $0, 1$ and one arrow $0 \to 1$. Compute the pushout in `Cat` of $[1] \leftarrow [0] \rightarrow [1]$, where the left map picks the object $1$ and the right map picks the object $0$, and show that it has a morphism that is in neither copy of $[1]$.

### Reference

<?reference?>
