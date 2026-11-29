---
title: Open neighbourhoods of a point
kind: theory
modules:
  - Mathlib.Topology.Category.TopCat.OpenNhds
explains:
  E3: []
  E2: [IsOpenMap.functorNhds, IsOpenMap.adjunctionNhds, Topology.IsInducing.functorNhds, Topology.IsInducing.adjunctionNhds, Topology.IsOpenEmbedding.functorNhds, Topology.IsOpenEmbedding.adjunctionNhds]
  E1: auto
lower:
  IsOpenMap.functorNhds: "the restriction to neighbourhoods of a point of IsOpenMap.functor"
  IsOpenMap.adjunctionNhds: "the restriction to neighbourhoods of a point of IsOpenMap.adjunction"
  Topology.IsInducing.functorNhds: "the restriction to neighbourhoods of a point of Topology.IsInducing.functor"
  Topology.IsInducing.adjunctionNhds: "the restriction to neighbourhoods of a point of Topology.IsInducing.adjunction"
  Topology.IsOpenEmbedding.functorNhds: "an abbreviation for IsOpenMap.functorNhds of an open embedding"
  Topology.IsOpenEmbedding.adjunctionNhds: "an abbreviation for IsOpenMap.adjunctionNhds of an open embedding"
families: []
requires: [V13.C01, V24.C02, V24.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Open neighbourhoods of a point

### Overview

The stalk of a presheaf $F$ on a space $X$ at a point $x$ is the colimit of $F(U)$ over the open sets $U$ that contain $x$. These open sets form a category $\mathcal{N}(x)$, and Section 1 of this chapter defines it. A continuous map $f : X \to Y$ gives a functor $f^{-1} : \mathcal{N}(f(x)) \to \mathcal{N}(x)$, and a comparison of stalks along $f$ starts from this functor. This section asks when $f^{-1}$ has an adjoint. An open map gives a left adjoint, the image $U \mapsto f(U)$. An inducing map gives a right adjoint, which sends $U$ to the largest open set of $Y$ whose inverse image is $U$. An open embedding is both, so $f^{-1}$ has adjoints on the two sides. The section proves these facts on paper and names the Mathlib declarations. All categories here are preorders, so each proof reduces to a statement about the inclusion of sets.

### Definitions

The notation is that of Section 1. For a space $X$, $\mathcal{O}(X)$ is the lattice of open sets, with one morphism $U \to V$ when $U \subseteq V$. For $x \in X$, $\mathcal{N}(x)$ is the full subcategory of the open sets that contain $x$. A functor between two preorders is a monotone map, and an adjunction $L \dashv R$ between two preorders is the condition $L(a) \leq b$ if and only if $a \leq R(b)$ for all objects $a$ and $b$.

**Definition (Inverse image of neighbourhoods).** Let $f : X \to Y$ be continuous and let $x \in X$. For $V \in \mathcal{N}(f(x))$, the set $f^{-1}(V)$ is open and contains $x$. The monotone map $V \mapsto f^{-1}(V)$ is a functor $\mathcal{N}(f(x)) \to \mathcal{N}(x)$. In Mathlib this functor is `TopologicalSpace.OpenNhds.map f x`, and it is the restriction of `TopologicalSpace.Opens.map f`.

**Definition (Image of neighbourhoods under an open map).** Let $f : X \to Y$ be an open map and let $x \in X$. For $U \in \mathcal{N}(x)$, the set $f(U)$ is open and contains $f(x)$. The monotone map $U \mapsto f(U)$ is a functor $f_! : \mathcal{N}(x) \to \mathcal{N}(f(x))$. It is the restriction of the functor $\mathcal{O}(X) \to \mathcal{O}(Y)$ of Section 1, and it moves a neighbourhood of $x$ forward along $f$.

::: mathlib
`IsOpenMap.functorNhds` · `Mathlib.Topology.Category.TopCat.OpenNhds`

For `h : IsOpenMap f` and `x : X`, the functor `h.functorNhds x : OpenNhds x ⥤ OpenNhds (f x)` sends `U` to `h.functor.obj U`, with the proof that `f x` is in the image. The map `f` is a morphism of `TopCat`, so the function is `ConcreteCategory.hom f`.

<?decl IsOpenMap.functorNhds?>
:::

**Definition (Largest open set over an open set).** Let $f : X \to Y$ be inducing: the open sets of $X$ are exactly the sets $f^{-1}(V)$ with $V$ open in $Y$. For $U \in \mathcal{O}(X)$, let $f_*(U)$ be the union of all open sets $V \subseteq Y$ with $f^{-1}(V) = U$. For $x \in X$ the map $U \mapsto f_*(U)$ restricts to a functor $f_* : \mathcal{N}(x) \to \mathcal{N}(f(x))$, by the lemma below. The open set $f_*(U)$ is the largest extension of $U$ to $Y$, so this functor moves a neighbourhood forward without the hypothesis that $f$ is open.

::: mathlib
`Topology.IsInducing.functorNhds` · `Mathlib.Topology.Category.TopCat.OpenNhds`

For `h : IsInducing f`, the functor `h.functorNhds x` sends `U` to `h.functor.obj U`. On objects, `Topology.IsInducing.functor` is `Topology.IsInducing.functorObj`, the supremum of the open sets `s` with `(Opens.map f).obj s = U`. The proof that `f x` lies in it is `Topology.IsInducing.mem_functorObj_iff`.

<?decl Topology.IsInducing.functorNhds?>
:::

**Definition (Open embeddings).** An open embedding $f : X \to Y$ is an open map and is inducing. Then both functors $f_!$ and $f_*$ exist on $\mathcal{N}(x)$. For an open embedding, the handbook and Mathlib use the image functor $f_!$ by default.

::: mathlib
`Topology.IsOpenEmbedding.functorNhds` · `Mathlib.Topology.Category.TopCat.OpenNhds`

This is an `abbrev` for `h.isOpenMap.functorNhds x`. The source comment says that the abbreviation is there so that dot notation on an open embedding does not find `Topology.IsInducing.functorNhds`. The two functors differ in general, as the example of this section shows.

<?decl Topology.IsOpenEmbedding.functorNhds?>
:::

### Theorems and proofs

**Lemma (The largest open set over $U$).** Let $f : X \to Y$ be inducing and let $U \in \mathcal{O}(X)$. Then $f^{-1}(f_*(U)) = U$. For each open $V \subseteq Y$, $V \subseteq f_*(U)$ if and only if $f^{-1}(V) \subseteq U$. For each $x \in X$, $f(x) \in f_*(U)$ if and only if $x \in U$.

*Proof.* Because $f$ is inducing, an open $W \subseteq Y$ with $f^{-1}(W) = U$ exists, so the union that defines $f_*(U)$ is not empty. The inverse image commutes with unions, so $f^{-1}(f_*(U))$ is a union of copies of $U$ and equals $U$. If $V \subseteq f_*(U)$, then $f^{-1}(V) \subseteq f^{-1}(f_*(U)) = U$. Conversely, let $f^{-1}(V) \subseteq U$ and let $W$ be as above. Then $V \cup W$ is open and $f^{-1}(V \cup W) = f^{-1}(V) \cup U = U$, so $V \subseteq V \cup W \subseteq f_*(U)$. The last statement follows from the first, because $f(x) \in f_*(U)$ if and only if $x \in f^{-1}(f_*(U)) = U$. $\square$

In Mathlib the three statements are `Topology.IsInducing.map_functorObj`, `Topology.IsInducing.le_functorObj_iff` and `Topology.IsInducing.mem_functorObj_iff`. The first two together say that $f^{-1}$ and $f_*$ form a Galois insertion, `Topology.IsInducing.opensGI`.

**Proposition (Open maps give a left adjoint).** Let $f : X \to Y$ be an open map and $x \in X$. Then $f_! \dashv f^{-1}$ as functors between $\mathcal{N}(x)$ and $\mathcal{N}(f(x))$. The unit is $U \subseteq f^{-1}(f(U))$ and the counit is $f(f^{-1}(V)) \subseteq V$.

*Proof.* Both categories are preorders, so it is enough to show $f(U) \subseteq V$ if and only if $U \subseteq f^{-1}(V)$, for $U \in \mathcal{N}(x)$ and $V \in \mathcal{N}(f(x))$. If $f(U) \subseteq V$ and $u \in U$, then $f(u) \in V$, so $u \in f^{-1}(V)$. If $U \subseteq f^{-1}(V)$, then each point $f(u)$ with $u \in U$ is in $V$. The two inclusions of the unit and the counit are the cases $V = f(U)$ and $U = f^{-1}(V)$. $\square$

::: mathlib
`IsOpenMap.adjunctionNhds` · `Mathlib.Topology.Category.TopCat.OpenNhds`

The adjunction `h.functorNhds x ⊣ OpenNhds.map f x` is given by its unit and counit, each a `homOfLE`. It is the restriction of `IsOpenMap.adjunction` of Section 1 to the neighbourhoods of `x`.

<?decl IsOpenMap.adjunctionNhds?>
:::

**Proposition (Inducing maps give a right adjoint).** Let $f : X \to Y$ be inducing and $x \in X$. Then $f^{-1} \dashv f_*$ as functors between $\mathcal{N}(f(x))$ and $\mathcal{N}(x)$.

*Proof.* The lemma shows that $f_*(U)$ contains $f(x)$ when $U$ contains $x$, so $f_*$ is a functor $\mathcal{N}(x) \to \mathcal{N}(f(x))$. For $V \in \mathcal{N}(f(x))$ and $U \in \mathcal{N}(x)$, the lemma gives $f^{-1}(V) \subseteq U$ if and only if $V \subseteq f_*(U)$. This is the adjunction condition for preorders. $\square$

::: mathlib
`Topology.IsInducing.adjunctionNhds` · `Mathlib.Topology.Category.TopCat.OpenNhds`

The adjunction is `OpenNhds.map f x ⊣ h.functorNhds x`. Its unit and counit come from those of `Topology.IsInducing.adjunction` on all open sets. Note the direction: here the inverse image is the left adjoint.

<?decl Topology.IsInducing.adjunctionNhds?>
:::

**Corollary (Open embeddings).** Let $f : X \to Y$ be an open embedding and $x \in X$. Then $f_! \dashv f^{-1} \dashv f_*$ on the neighbourhoods of $x$ and $f(x)$. For each $U \in \mathcal{N}(x)$, $f_!(U) \subseteq f_*(U)$, and $f^{-1}(f_!(U)) = U$.

*Proof.* An open embedding is open and inducing, so the two propositions give the two adjunctions. The map $f$ is injective, so $f^{-1}(f(U)) = U$. Then the lemma, applied to $V = f(U)$, gives $f(U) \subseteq f_*(U)$. $\square$

::: mathlib
`Topology.IsOpenEmbedding.adjunctionNhds` · `Mathlib.Topology.Category.TopCat.OpenNhds`

This is an `abbrev` for `h.isOpenMap.adjunctionNhds x`, the adjunction $f_! \dashv f^{-1}$. The source comment says that the abbreviation avoids `Topology.IsInducing.adjunctionNhds`, which goes in the other direction.

<?decl Topology.IsOpenEmbedding.adjunctionNhds?>
:::

### Examples

**Example (An open interval in the line).** Let $f : (0, 1) \to \mathbb{R}$ be the inclusion, an open embedding, and let $x = 1/2$. Take $U = (0, 1)$, the top object of $\mathcal{N}(x)$. Then $f_!(U) = (0, 1)$. The open sets $V \subseteq \mathbb{R}$ with $V \cap (0, 1) = (0, 1)$ are the open sets that contain $(0, 1)$, and their union is $\mathbb{R}$. So $f_*(U) = \mathbb{R}$, and $f_!(U) \neq f_*(U)$. Next take $U = (1/4, 3/4)$. An open $V$ with $V \cap (0, 1) = U$ can contain points outside $[0, 1]$. It cannot contain $0$ or $1$, because a neighbourhood of $0$ meets $(0, 1/4]$. So $f_*(U) = (-\infty, 0) \cup (1/4, 3/4) \cup (1, \infty)$. The image functor keeps the set small, and $f_*$ adds all the points far from $X$.

**Example (A subspace that is not open).** Let $f : \{0\} \to \mathbb{R}$ be the inclusion of a point. It is inducing but not open, because $\{0\}$ is not open in $\mathbb{R}$. The only object of $\mathcal{N}(0)$ in $\{0\}$ is $U = \{0\}$, and every open $V \ni 0$ has $f^{-1}(V) = U$. So $f_*(U) = \mathbb{R}$. The functor $f^{-1} : \mathcal{N}(0) \to \mathcal{N}(0)$ sends every neighbourhood of $0$ in $\mathbb{R}$ to the point. It has the right adjoint $f_*$, but no left adjoint. Suppose that $L$ is a left adjoint. Then $L(U) \subseteq V$ if and only if $U \subseteq f^{-1}(V)$, and the second inclusion is true for every $V$. So $L(U)$ is an open set that contains $0$ and lies in every open $V \ni 0$. Then $L(U) \subseteq \{0\}$, but $\{0\}$ is not open in $\mathbb{R}$.

**Example (A projection).** Let $p : \mathbb{R}^2 \to \mathbb{R}$ be the first projection, an open map, and $x = (0, 0)$. For the open disk $U$ of radius $r$ about $x$, $p_!(U) = (-r, r)$. The unit of the adjunction is $U \subseteq p^{-1}((-r, r)) = (-r, r) \times \mathbb{R}$, a strict inclusion. The map $p$ is not inducing, because the open disk is not of the form $p^{-1}(V)$.

### The library around it

- `TopologicalSpace.OpenNhds.inclusion`: the functor $\mathcal{N}(x) \to \mathcal{O}(X)$ that forgets the point.
- `TopologicalSpace.OpenNhds.inclusionMapIso`: the inverse image of neighbourhoods commutes with the forgetful functors to the open sets.
- `TopologicalSpace.OpenNhds.isOpenEmbedding`: the inclusion of a neighbourhood $U$ into $X$ is an open embedding.
- `Topology.IsInducing.opensGI`: the Galois insertion between $f^{-1}$ and $f_*$ on all open sets.
- `TopCat.Presheaf.stalk`: the stalk of a presheaf, a colimit over the opposite of `OpenNhds x`.

The adjunction $f_! \dashv f^{-1}$ is the tool that compares the stalk of a presheaf on $Y$ at $f(x)$ with the stalk of its inverse image at $x$ when $f$ is an open embedding. The stalks belong to the sheaf theory of the algebraic geometry volume.

### Exercises

1. (A) Let $f : X \to Y$ be an open map and $x \in X$. Show that $f_!$ preserves binary meets in $\mathcal{N}(x)$ when $f$ is injective, and give an example where it does not preserve them.
2. (A) Let $f : X \to Y$ be inducing. Show that $f_*(X)$ is the largest open set of $Y$ that contains $f(X)$, and that it is the union of the open sets $V$ with $f(X) \subseteq V$.
3. (B) Let $f : X \to Y$ be inducing and $U \in \mathcal{O}(X)$. Show that $f_*(U)$ is the interior of $Y \setminus f(X \setminus U)$. Check the formula on the first example of this section.
4. (B) Show that a left adjoint between preorders preserves all joins that exist. Use this to show that $f_!$ sends the union of two neighbourhoods of $x$ to the union of their images.
5. (B) Let $f : X \to Y$ and $g : Y \to Z$ be open maps. Show that $(g \circ f)_! = g_! \circ f_!$ on $\mathcal{N}(x)$, and that the adjunction for $g \circ f$ is the composite of the two adjunctions.
6. (C) Let $f : X \to Y$ be inducing. Show that $f^{-1} : \mathcal{N}(f(x)) \to \mathcal{N}(x)$ is surjective on objects, and that $f_*$ is a section of it. Deduce that $f^{-1} \circ f_*$ is the identity functor of $\mathcal{N}(x)$.

### Notes and history

The open sets of a space as a category, and the image and inverse image functors along a map, are the base of sheaf theory and of the theory of locales. The adjunction between the image along an open map and the inverse image is the reason that the restriction of a sheaf to an open subset has a simple description. The Mathlib Author of `TopCat.OpenNhds` is Kim Morrison.

### Reference

<?reference?>
