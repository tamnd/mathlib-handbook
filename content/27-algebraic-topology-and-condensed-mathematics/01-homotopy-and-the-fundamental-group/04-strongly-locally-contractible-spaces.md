---
title: Strongly locally contractible spaces
kind: theory
modules:
  - Mathlib.Topology.Homotopy.LocallyContractible
explains:
  E3: []
  E2: [StronglyLocallyContractibleSpace.of_bases, contractible_subset_basis, instLocallyPathConnectedSpace, Topology.IsOpenEmbedding.stronglyLocallyContractibleSpace, IsOpen.stronglyLocallyContractibleSpace]
  E1: auto
lower:
  StronglyLocallyContractibleSpace.of_bases: "a constructor of StronglyLocallyContractibleSpace from a basis, in the form of LocallyPathConnectedSpace.of_bases"
  contractible_subset_basis: "a form of StronglyLocallyContractibleSpace.contractible_basis inside an open set"
  instLocallyPathConnectedSpace: "the instance from StronglyLocallyContractibleSpace to LocallyPathConnectedSpace, a consequence of ContractibleSpace.instPathConnectedSpace"
  Topology.IsOpenEmbedding.stronglyLocallyContractibleSpace: "the analogue for StronglyLocallyContractibleSpace of Topology.IsOpenEmbedding.locallyPathConnectedSpace"
  IsOpen.stronglyLocallyContractibleSpace: "the open subset case of Topology.IsOpenEmbedding.stronglyLocallyContractibleSpace"
families: []
requires: [V13.C01, V13.C02, V13.C06, V22.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Strongly locally contractible spaces

### Overview

Section 1 of this chapter defines two local forms of contractibility. A space is locally contractible when each neighbourhood $U$ of a point contains a smaller neighbourhood $V$ whose inclusion into $U$ is nullhomotopic. A space is strongly locally contractible when each point has a basis of neighbourhoods that are contractible spaces. Section 1 proves that the strong notion implies the weak one. This section studies the strong notion, which is the class that Mathlib uses for instances. It gives a way to build the class from any basis of contractible sets, it shows that the class passes to open subsets, open embeddings and finite products, and it proves that a strongly locally contractible space is locally path connected. The lifting criterion of Chapter 2 has local path connectedness as a hypothesis, so it applies to each strongly locally contractible space.

### Definitions

The neighbourhoods of a point $x$ form the filter $\mathcal{N}_x$ of Volume 13. A family $(s_i)_{i \in P}$ of sets is a *basis* of $\mathcal{N}_x$ when a set $t$ is a neighbourhood of $x$ if and only if $s_i \subseteq t$ for some $i \in P$. Each $s_i$ is then itself a neighbourhood of $x$.

**Definition (Strongly locally contractible space).** A space $X$ is *strongly locally contractible* when, for each $x \in X$, the neighbourhoods $s$ of $x$ such that the subspace $s$ is contractible form a basis of $\mathcal{N}_x$. Equivalently, each neighbourhood $t$ of $x$ contains a neighbourhood $s$ of $x$ that is contractible as a space. The sets $s$ need not be open.

The definition asks for a contractible neighbourhood inside each neighbourhood, and it does not ask for one open contractible set. The reason is that an open subset of a contractible set need not be contractible, so a basis of open contractible sets is a stronger condition. The weak notion of Section 1 only asks for a nullhomotopic inclusion $V \to U$, and the homotopy may leave $V$.

**Definition (Locally path connected space).** A space $X$ is *locally path connected* when, for each $x \in X$, the path connected neighbourhoods of $x$ form a basis of $\mathcal{N}_x$. This is the class `LocallyPathConnectedSpace` of Mathlib, and the lifting criterion of Chapter 2 uses it.

### Theorems and proofs

**Proposition (Construction from a basis).** Let $X$ be a space. Suppose that each point $x$ has a basis $(s_{x,i})_{i \in P_x}$ of $\mathcal{N}_x$ such that each subspace $s_{x,i}$ is contractible. Then $X$ is strongly locally contractible.

*Proof.* Let $x \in X$ and let $t$ be a neighbourhood of $x$. The family is a basis, so $s_{x,i} \subseteq t$ for some $i \in P_x$. The set $s_{x,i}$ is a neighbourhood of $x$ and is contractible. So $t$ contains a contractible neighbourhood of $x$. Conversely, a set that contains a neighbourhood of $x$ is a neighbourhood of $x$. So the contractible neighbourhoods form a basis. $\square$

::: mathlib
`StronglyLocallyContractibleSpace.of_bases` · `Mathlib.Topology.Homotopy.LocallyContractible`

The hypotheses are `h : ∀ x, (𝓝 x).HasBasis (p x) (s x)` and `h' : ∀ x i, p x i → ContractibleSpace (s x i)`. The index type `ι` is the same for all points. The form copies `LocallyPathConnectedSpace.of_bases`.

<?decl StronglyLocallyContractibleSpace.of_bases?>
:::

**Proposition (Contractible neighbourhoods inside an open set).** Let $X$ be strongly locally contractible, let $U \subseteq X$ be open and let $x \in U$. Then the neighbourhoods $s$ of $x$ that are contractible and satisfy $s \subseteq U$ form a basis of $\mathcal{N}_x$.

*Proof.* Let $t$ be a neighbourhood of $x$. The set $U$ is open and contains $x$, so $t \cap U$ is a neighbourhood of $x$. By the definition, $t \cap U$ contains a contractible neighbourhood $s$ of $x$. Then $s \subseteq t$ and $s \subseteq U$. $\square$

::: mathlib
`contractible_subset_basis` · `Mathlib.Topology.Homotopy.LocallyContractible`

For `h : IsOpen U` and `hx : x ∈ U`, the basis has the predicate `s ∈ 𝓝 x ∧ ContractibleSpace s ∧ s ⊆ U`. The proof restricts `StronglyLocallyContractibleSpace.contractible_basis` to the sets below the neighbourhood `U`.

<?decl contractible_subset_basis?>
:::

**Theorem (Local path connectedness).** A strongly locally contractible space is locally path connected.

*Proof.* Let $x \in X$ and let $t$ be a neighbourhood of $x$. The definition gives a contractible neighbourhood $s \subseteq t$ of $x$. By the proposition of Section 1 of this chapter, a contractible space is path connected. A path in the subspace $s$ is a path in $X$ with values in $s$, so $s$ is a path connected subset of $X$. Thus the path connected neighbourhoods of $x$ form a basis of $\mathcal{N}_x$. $\square$

::: mathlib
`instLocallyPathConnectedSpace` · `Mathlib.Topology.Homotopy.LocallyContractible`

This is an instance with priority 100, so instance search finds `LocallyPathConnectedSpace X` from `StronglyLocallyContractibleSpace X`. The step from the subspace to the subset is `isPathConnected_iff_pathConnectedSpace`, and the step from contractible to path connected is `ContractibleSpace.instPathConnectedSpace`.

<?decl instLocallyPathConnectedSpace?>
:::

**Theorem (Open embeddings).** Let $X$ be strongly locally contractible and let $e : Y \to X$ be an open embedding. Then $Y$ is strongly locally contractible.

*Proof.* Let $y \in Y$ and $x = e(y)$. The image $e(Y)$ is open and contains $x$. By the proposition on open sets, the contractible neighbourhoods $s$ of $x$ with $s \subseteq e(Y)$ form a basis of $\mathcal{N}_x$. The map $e$ is an open embedding, so the sets $e^{-1}(s)$ form a basis of $\mathcal{N}_y$: a set $t \subseteq Y$ is a neighbourhood of $y$ if and only if $e(t)$ is a neighbourhood of $x$. Since $s \subseteq e(Y)$ and $e$ is an embedding, $e$ restricts to a homeomorphism $e^{-1}(s) \to s$. A space homeomorphic to a contractible space is contractible. So each $e^{-1}(s)$ is contractible, and the construction from a basis applies. $\square$

::: mathlib
`Topology.IsOpenEmbedding.stronglyLocallyContractibleSpace` · `Mathlib.Topology.Homotopy.LocallyContractible`

The statement takes `he : IsOpenEmbedding e` with `e : Y → X`. The homeomorphism of the proof is `Topology.IsEmbedding.homeomorphOfSubsetRange`, and the transfer of contractibility is `Homeomorph.contractibleSpace`.

<?decl Topology.IsOpenEmbedding.stronglyLocallyContractibleSpace?>
:::

**Corollary (Open subsets).** An open subset $U$ of a strongly locally contractible space is strongly locally contractible.

*Proof.* The inclusion $U \to X$ of an open subset is an open embedding. Apply the theorem. $\square$

::: mathlib
`IsOpen.stronglyLocallyContractibleSpace` · `Mathlib.Topology.Homotopy.LocallyContractible`

For `h : IsOpen U`, the result is the instance on the subtype `U`. It is not an instance, because `IsOpen U` is not a class. The proof uses `IsOpen.isOpenEmbedding_subtypeVal`.

<?decl IsOpen.stronglyLocallyContractibleSpace?>
:::

**Proposition (Products).** The product $X \times Y$ of two strongly locally contractible spaces is strongly locally contractible.

*Proof.* Let $(x, y) \in X \times Y$. The neighbourhood filter of $(x, y)$ is the product of $\mathcal{N}_x$ and $\mathcal{N}_y$, so the sets $s \times s'$ with $s$ a contractible neighbourhood of $x$ and $s'$ a contractible neighbourhood of $y$ form a basis. The subspace $s \times s'$ is homeomorphic to the product space $s \times s'$, and a product of two contractible spaces is contractible by Section 1 of this chapter. The construction from a basis applies. $\square$

### Examples

**Example (Normed spaces).** Let $E$ be a real normed space, for example $\mathbb{R}^n$. For $x \in E$ the open balls $B(x, r)$ with $r > 0$ form a basis of $\mathcal{N}_x$. Each ball is convex and not empty, so it is contractible by the corollary on convex sets of Section 1. The construction from a basis shows that $E$ is strongly locally contractible. In Mathlib the two inputs are `Metric.nhds_basis_ball` and `Metric.contractibleSpace_ball`. The source file of the class lists the instances for convex sets and vector spaces as future work, so this example is not an instance in Mathlib.

**Example (Open subsets of the plane).** The punctured plane $\mathbb{R}^2 \setminus \{0\}$ is open in $\mathbb{R}^2$. By the previous example and the corollary on open subsets, it is strongly locally contractible. It is not contractible, by Chapter 2. So the class is a local condition, and it says nothing about the global shape of the space. The same argument applies to the open annulus and to any open subset of $\mathbb{R}^n$.

**Example (The torus as a product).** The circle $S^1$ is strongly locally contractible: an open arc of $S^1$ is homeomorphic to an open interval of $\mathbb{R}$, and the arcs about a point form a basis. By the proposition on products, the torus $S^1 \times S^1$ is strongly locally contractible.

**Counterexample (The comb space).** Let $C \subseteq \mathbb{R}^2$ be the union of $[0,1] \times \{0\}$, of $\{0\} \times [0,1]$ and of the segments $\{1/n\} \times [0,1]$ for $n \geq 1$. Let $x = (0, 1)$. A small ball about $x$ meets $C$ in a piece of the segment $\{0\} \times [0, 1]$ and in infinitely many pieces of the segments $\{1/n\} \times [0, 1]$, and these pieces are not joined in the ball. So a neighbourhood of $x$ inside the ball is not path connected. By the theorem on local path connectedness, $C$ is not strongly locally contractible. The space $C$ is contractible, so a contractible space need not be strongly locally contractible.

### The library around it

- `StronglyLocallyContractibleSpace.contractible_basis`: the field of the class, the basis at each point.
- `LocallyContractibleSpace`: the weak notion of Section 1, a definition and not a class.
- `StronglyLocallyContractibleSpace.locallyContractible`: the strong notion implies the weak one.
- `instStronglyLocallyContractibleSpaceProd`: the instance for products.
- `Topology.IsOpenEmbedding.locallyPathConnectedSpace`: the same transfer for local path connectedness.
- `IsOpen.locallyPathConnectedSpace`: the open subset case for local path connectedness.

### Exercises

1. (A) Show that a discrete space is strongly locally contractible.
2. (A) Show that a space homeomorphic to a strongly locally contractible space is strongly locally contractible.
3. (A) Show that the disjoint union of two strongly locally contractible spaces is strongly locally contractible.
4. (B) Show that the subspace $\{0\} \cup \{1/n \mid n \geq 1\}$ of $\mathbb{R}$ is not strongly locally contractible. Which point fails?
5. (B) Let $X$ be strongly locally contractible. Show that each path component of $X$ is open, and that $X$ is the disjoint union of its path components as a space.
6. (C) Show that a finite product of strongly locally contractible spaces is strongly locally contractible. Explain why the argument does not apply to the infinite product $\prod_{n \in \mathbb{N}} S^1$ with the product topology, and decide whether this product is strongly locally contractible.
7. (B) Let $X$ be strongly locally contractible. Show that each point $x$ has a neighbourhood $s$ such that every loop in $s$ at $x$ is nullhomotopic in $X$. This is the condition of semilocal simple connectedness used in the classification of covering spaces.

### Notes and history

The terms for local contractibility are not uniform in the textbooks. Some authors call the strong notion here locally contractible, and the weak notion of Section 1 semilocally contractible. A basis of open contractible neighbourhoods is a third, still stronger, notion. Borsuk and Mazurkiewicz gave a space that is locally contractible in the weak sense but not strongly locally contractible. The Mathlib Author of `Topology.Homotopy.LocallyContractible` is Kim Morrison.

### Reference

<?reference?>
