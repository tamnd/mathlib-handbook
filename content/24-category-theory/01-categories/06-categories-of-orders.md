---
title: Categories of orders
kind: api
modules:
  - Mathlib.Order.Category.BddOrd
  - Mathlib.Order.Category.LinOrd
  - Mathlib.Order.Category.NonemptyFinLinOrd
  - Mathlib.Order.Category.FinPartOrd
  - Mathlib.Order.Category.PartOrdEmb
  - Mathlib.Order.Category.OmegaCompletePartialOrder
explains:
  E2: [BddOrd, LinOrd, NonemptyFinLinOrd, NonemptyFinLinOrd.mono_iff_injective, NonemptyFinLinOrd.epi_iff_surjective, FinPartOrd, PartOrdEmb, PartOrdEmb.isColimitOfPredicateSet, ωCPO, ωCPO.instHasLimits]
  E1: auto
lower:
  ωCPO: "one of the concrete categories of orders of this section, the bundled form of the class OmegaCompletePartialOrder of Volume 4; its main result is ωCPO.instHasLimits"
families: []
requires: [V04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Categories of orders

### Overview

The previous section treats the categories of lattices. This section treats the categories of orders with less structure: bounded orders, linear orders, nonempty finite linear orders, finite partial orders, partial orders with order embeddings, and the $\omega$-complete partial orders of domain theory. The files follow the pattern of the previous section: a structure of objects with a constructor, a wrapper of morphisms, a concrete category, an isomorphism built from an order isomorphism, and a duality.

Three of these categories have more than the pattern. The category of nonempty finite linear orders is the simplex category of algebraic topology in another form, and the file computes its monomorphisms and epimorphisms. The category of partial orders with embeddings has filtered colimits. The category of $\omega$-complete partial orders has all limits.

### The library around it

#### Bounded orders, linear orders and finite partial orders

The table lists the objects and the morphisms.

| Lean name | Objects | Morphisms |
|---|---|---|
| `BddOrd` | partial orders with a top and a bottom | `BoundedOrderHom` |
| `LinOrd` | linear orders | monotone maps `α →o β` |
| `NonemptyFinLinOrd` | nonempty finite linear orders | monotone maps |
| `FinPartOrd` | finite partial orders | monotone maps |
| `PartOrdEmb` | partial orders | order embeddings `α ↪o β` |
| `ωCPO` | $\omega$-complete partial orders | $\omega$-continuous maps |

Each category has a duality: `BddOrd.dual`, `LinOrd.dual`, `NonemptyFinLinOrd.dual`, `FinPartOrd.dual` and `PartOrdEmb.dual` reverse the order, and the matching equivalence, such as `LinOrd.dualEquiv`, is an equivalence of the category with itself. The forgetful functors are instances of `CategoryTheory.HasForget₂`. The instance `BddOrd.hasForgetToPartOrd` forgets the bounds, and `BddOrd.hasForgetToBipointed` keeps only the two points $\bot$ and $\top$ of a bounded order, as an object of the category `Bipointed` of types with two chosen points. The instance `LinOrd.hasForgetToLat` sees a linear order as a lattice, with $\max$ and $\min$ as join and meet: a monotone map between linear orders preserves $\max$ and $\min$, so it is a lattice homomorphism. The instance `FinPartOrd.hasForgetToFintype` forgets a finite partial order to its finite type in `FintypeCat`.

#### Nonempty finite linear orders

A nonempty finite linear order with $n + 1$ elements is isomorphic to $\{0 < 1 < \dots < n\}$, so up to equivalence the category `NonemptyFinLinOrd` is the simplex category $\Delta$ of algebraic topology. Volume 27 uses $\Delta$ to define simplicial sets. The constructor `NonemptyFinLinOrd.of` takes a nonempty type with `Fintype` and `LinearOrder` instances. The instance `NonemptyFinLinOrd.instBoundedOrderCarrier` gives each object a top and a bottom, its largest and least elements.

**Theorem.** In $\mathbf{NonemptyFinLinOrd}$, a morphism is a monomorphism if and only if it is injective, and an epimorphism if and only if it is surjective. Each epimorphism is split.

*Proof.* An injective or a surjective map is a monomorphism or an epimorphism, because the forgetful functor to sets is faithful. Let $f : A \to B$ be a monomorphism and suppose $f(a) = f(a')$. The two maps from the one-point order $\{*\}$ that pick $a$ and $a'$ are monotone and have the same composite with $f$, so $a = a'$. Let $f$ be an epimorphism and suppose $b \in B$ is not in the image. Let $\{0 < 1\}$ be the two-point order and define $g, h : B \to \{0 < 1\}$ by $g(x) = 1$ for $x \ge b$ and $h(x) = 1$ for $x > b$. Both are monotone and they differ at $b$. For $y = f(a)$ in the image, $y \neq b$, so $y \ge b$ if and only if $y > b$, and $g \circ f = h \circ f$. This contradicts the epimorphism. For the last claim, a surjective monotone map $f$ has the section $b \mapsto \min f^{-1}(b)$, which is monotone because $f$ is. $\square$

The two characterizations are `NonemptyFinLinOrd.mono_iff_injective` and `NonemptyFinLinOrd.epi_iff_surjective`. The instance `NonemptyFinLinOrd.instSplitEpiCategory` says that each epimorphism is split, and `NonemptyFinLinOrd.instHasStrongEpiMonoFactorisations` says that each morphism factors as a strong epimorphism followed by a monomorphism, through its image. The definition `Fin.homSucc` is the morphism from $i$ to $i + 1$ in the preorder category `Fin (n + 1)`.

#### Partial orders with order embeddings

The category `PartOrdEmb` has the partial orders as objects and the order embeddings as morphisms. An order embedding is an injective map $f$ with $f(a) \le f(b)$ if and only if $a \le b$. The equivalence `PartOrdEmb.orderIsoEquivIso` identifies the isomorphisms of the category with the order isomorphisms, and `PartOrdEmb.instReflectsIsomorphismsForgetOrderEmbeddingCarrier` says that a morphism that is a bijection of sets is an isomorphism. This fails in `PartOrd`: the identity map from a discrete order on two points to the order $\{0 < 1\}$ is a bijective monotone map, but not an isomorphism.

**Theorem.** The category $\mathbf{PartOrdEmb}$ has filtered colimits, and the forgetful functor to sets preserves and reflects them.

Let $F : J \to \mathbf{PartOrdEmb}$ be a filtered diagram. Take the colimit $X$ of the underlying sets. Two elements of $X$ come from one object $F(j)$, because $J$ is filtered. Order them as they are ordered in $F(j)$. The order does not depend on $j$, because the transition maps are embeddings. The construction is `PartOrdEmb.Limits.CoconePt` with the order `PartOrdEmb.Limits.instPartialOrderCoconePt`, and `PartOrdEmb.Limits.isColimitCocone` proves the universal property. The instances `PartOrdEmb.Limits.instHasFilteredColimitsOfSize` and `PartOrdEmb.Limits.instPreservesFilteredColimitsOfSizeForgetOrderEmbeddingCarrier` state the result. The theorem `PartOrdEmb.isColimitOfPredicateSet` is a useful special case: if a partial order $\alpha$ is the directed union of a family of subsets, then $\alpha$ is the colimit of these subsets with the induced orders.

#### Omega complete partial orders

**Definition (The category of $\omega$-complete partial orders).** An $\omega$-complete partial order is a partial order in which each increasing sequence $x_0 \le x_1 \le \dots$ has a least upper bound, and an $\omega$-continuous map is a monotone map that preserves these suprema. The category $\omega\mathbf{CPO}$ has these orders as objects and these maps as morphisms. It is the setting of the fixed points of domain theory, and Volume 4 defines the class `OmegaCompletePartialOrder`.

::: mathlib
`ωCPO` · `Mathlib.Order.Category.OmegaCompletePartialOrder`

A structure with the carrier type and an instance of `OmegaCompletePartialOrder`, built by `ωCPO.of`. The morphisms are the continuous homomorphisms `OmegaCompletePartialOrder.ContinuousHom`, and the category is a `LargeCategory`.

<?decl ωCPO?>
:::

**Theorem.** The category $\omega\mathbf{CPO}$ has all small limits.

*Proof.* By Chapter 4, it is enough to build products and equalizers. The product of a family is the product of the sets with the pointwise order, and the supremum of a sequence is taken in each coordinate. The equalizer of $f, g : X \to Y$ is the subset $\{x \mid f(x) = g(x)\}$. It is closed under the suprema of sequences, because $f$ and $g$ preserve them. In both cases the universal property holds on the underlying sets, and the maps that it gives are continuous. $\square$

The product is `ωCPO.HasProducts.product` with `ωCPO.HasProducts.isProduct`, the equalizer is `ωCPO.HasEqualizers.equalizer` with `ωCPO.HasEqualizers.isEqualizer`, and the instance `ωCPO.instHasLimits` combines them.

#### Common errors

1. `BddOrd` asks morphisms to preserve $\top$ and $\bot$. A monotone map between bounded orders is a morphism of `PartOrd`, not of `BddOrd`, unless it preserves both bounds.
2. In `PartOrdEmb` a bijective morphism is an isomorphism, but in `PartOrd` it need not be. Results about `PartOrd` that use this fact do not transfer.
3. `NonemptyFinLinOrd` is not the simplex category of Volume 27, `SimplexCategory`, but it is equivalent to it. The objects of the simplex category are the natural numbers, and a proof must move along the equivalence.

### Exercises

1. (A) Show that a monotone map between linear orders preserves $\max$ and $\min$.
2. (A) Give an example of a bijective monotone map between finite partial orders that is not an isomorphism of `FinPartOrd`.
3. (B) Prove that each nonempty finite linear order is isomorphic to `Fin (n + 1)` for a unique $n$.
4. (B) Show that the section $b \mapsto \min f^{-1}(b)$ of a surjective monotone map is monotone.
5. (B) Prove that the equalizer of two $\omega$-continuous maps is closed under the suprema of increasing sequences.
6. (C) Prove that $\mathbb{N}$, with its usual order, is the colimit in `PartOrdEmb` of the finite orders $\{0, \dots, n\}$, with the help of `PartOrdEmb.isColimitOfPredicateSet`.

### Reference

<?reference?>
