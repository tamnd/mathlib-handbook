---
title: Noetherian, quasi-separated and spectral spaces
kind: theory
modules:
  - Mathlib.Topology.NoetherianSpace
  - Mathlib.Topology.QuasiSeparated
  - Mathlib.Topology.Spectral.Basic
  - Mathlib.Topology.Spectral.Hom
  - Mathlib.Topology.Sets.CompactOpenCovered
  - Mathlib.Topology.Sober
explains:
  E3: [TopologicalSpace.noetherianSpace_tfae]
  E2: [TopologicalSpace.NoetherianSpace.isCompact, TopologicalSpace.NoetherianSpace.set, TopologicalSpace.NoetherianSpace.range, TopologicalSpace.NoetherianSpace.iUnion, TopologicalSpace.NoetherianSpace.discrete, TopologicalSpace.NoetherianSpace.exists_finset_irreducible, TopologicalSpace.NoetherianSpace.finite_irreducibleComponents, genericPoints, IsQuasiSeparated, QuasiSeparatedSpace.of_isOpenEmbedding, Topology.IsOpenEmbedding.spectralSpace, SpectralMap, SpectralMapClass, IsCompactOpenCovered.of_isOpenMap]
  E1: auto
lower:
  TopologicalSpace.NoetherianSpace.isCompact: "one implication of TopologicalSpace.noetherianSpace_tfae, stated as a lemma for direct use"
  TopologicalSpace.NoetherianSpace.set: "a two-line consequence of the criterion by compact subsets"
  TopologicalSpace.NoetherianSpace.range: "a two-line consequence of the criterion by compact subsets and the compactness of continuous images"
  TopologicalSpace.NoetherianSpace.iUnion: "a two-line consequence of the criterion by compact subsets and the compactness of finite unions"
  TopologicalSpace.NoetherianSpace.discrete: "a short consequence of the criterion, since compact sets of a Hausdorff space are closed"
  TopologicalSpace.NoetherianSpace.exists_finset_irreducible: "a standard application of Noetherian induction, a step toward the finiteness of irreducible components"
  TopologicalSpace.NoetherianSpace.finite_irreducibleComponents: "a corollary of the decomposition into irreducible closed sets, with a proof of a few lines"
  genericPoints: "a set defined by one condition, used as a tool in algebraic geometry"
  IsQuasiSeparated: "the relative form of QuasiSeparatedSpace for a subset, a technical condition with no theory of its own"
  QuasiSeparatedSpace.of_isOpenEmbedding: "a short transfer of the condition along an open embedding"
  Topology.IsOpenEmbedding.spectralSpace: "a check of the five axioms of a spectral space for an open subspace, each by a short argument"
  SpectralMap: "the bundled form of IsSpectralMap, a structure that packs a map with a proof"
  SpectralMapClass: "the class of types of bundled spectral maps, a device of the library with no mathematical content of its own"
  IsCompactOpenCovered.of_isOpenMap: "a technical lemma for the covers of schemes, with a short compactness proof"
families: []
requires: [V04, V13.C01, V13.C04, V13.C05, V13.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Noetherian, quasi-separated and spectral spaces

### Overview

The prime spectrum of a ring is a space with few open sets. Its closed sets are the sets of prime ideals that contain a fixed ideal, and for a Noetherian ring a decreasing chain of such sets stops. Spaces of this kind are compact in a very strong sense: each subset is compact. This section proves that the chain condition and the compactness of all subsets are the same thing, and it draws the consequences: a Noetherian space is a finite union of irreducible closed sets, and a Hausdorff Noetherian space is finite and discrete.

The second part treats the finiteness conditions on compact open sets that define spectral spaces: quasi-separated spaces, spectral spaces and spectral maps. Section 7 of this chapter describes the library around these notions. This section gives the proofs.

The text uses compactness from Chapter 5, the irreducible sets and irreducible components of Chapter 6, and well-founded orders from Volume 4. A relation is well-founded if each nonempty set has a minimal element. For a partial order this holds if and only if there is no infinite strictly decreasing sequence.

### Definitions

**Definition (Noetherian space).** A topological space $X$ is Noetherian if each nonempty family of open sets has a maximal element for inclusion. Equivalently, each increasing sequence $U_0 \subseteq U_1 \subseteq \dots$ of open sets is eventually constant.

The name comes from rings: a ring is Noetherian if its ideals satisfy the same condition. Complements turn the condition into the descending chain condition for closed sets. A finite space is Noetherian, since it has finitely many open sets. The real line is not Noetherian: the open intervals $(-n, n)$ form a strictly increasing sequence.

::: mathlib
`TopologicalSpace.NoetherianSpace` · `Mathlib.Topology.NoetherianSpace`

An abbreviation for `WellFoundedGT (TopologicalSpace.Opens α)`: the relation $>$ on the lattice of open sets is well-founded. This is the maximal condition of the definition. The other forms come from the theorem below.

<?decl TopologicalSpace.NoetherianSpace?>
:::

**Definition (Generic points of the components).** Let $X$ be a space. The set of generic points of $X$ is the set of points $x$ such that the closure $\overline{\{x\}}$ is an irreducible component of $X$.

A point $x$ is a generic point of a closed set $Z$ if $Z = \overline{\{x\}}$ (Section 7 of this chapter). In the prime spectrum of an integral domain the zero ideal is the generic point of the whole space. In a quasi-sober space each irreducible component has a generic point, and so the set of generic points meets each component. In a T1 space $\overline{\{x\}} = \{x\}$, so the generic points are the points that form a component by themselves.

- `genericPoints`: the set $\{x : \overline{\{x\}} \in \mathrm{irreducibleComponents}(X)\}$.

**Definition (Quasi-separated set).** A subset $s$ of a space $X$ is quasi-separated if, for any two open compact sets $U, V \subseteq s$, the intersection $U \cap V$ is compact. The space is quasi-separated if $X$ itself is quasi-separated.

In a Hausdorff space compact sets are closed, so $U \cap V$ is a closed subset of the compact set $U$, and it is compact. So the condition is only of interest for spaces that are not Hausdorff. For an open set $s$ the relative condition is the same as quasi-separation of the subspace $s$. For other sets the two conditions can differ.

- `IsQuasiSeparated`: the predicate for a set, with the hypotheses `IsOpen U` and `IsCompact U` for each of the two sets.

**Definition (Spectral space, spectral map).** A space is spectral if it is T0, compact, quasi-sober, quasi-separated, and its compact open sets form a basis. A map $f : X \to Y$ is spectral if it is continuous and $f^{-1}(W)$ is compact for each compact open $W \subseteq Y$.

The prime spectrum of each commutative ring is spectral, and the continuous maps of prime spectra that come from ring maps are spectral. The identity of a space is spectral, and the composition of spectral maps is spectral.

- `SpectralMap`: the structure of a spectral map from $\alpha$ to $\beta$, a function with a proof of `IsSpectralMap`.
- `SpectralMapClass`: the class of types `F` whose elements act as spectral maps, so that lemmas about `SpectralMap` apply to other bundled maps.

### Theorems and proofs

**Theorem (Criteria for Noetherian spaces).** For a topological space $X$ the following are equivalent.

1. $X$ is Noetherian.
2. Each nonempty family of closed sets has a minimal element.
3. Each subset of $X$ is compact.
4. Each open subset of $X$ is compact.

The idea is that compactness of an open set $U$ is a finiteness condition on the open sets below $U$, and the chain condition is a finiteness condition on all open sets at once.

*Proof.* (1) and (2) are equivalent. The map $U \mapsto X \setminus U$ is a bijection from the open sets to the closed sets, and it reverses inclusion. So a maximal element of a family of open sets is the complement of a minimal element of the family of complements.

(1) implies (4). Let $U$ be open, and let $(U_i)_{i \in I}$ be open sets with $U = \bigcup_i U_i$. Let $\mathcal{W}$ be the family of the finite unions $U_{i_1} \cup \dots \cup U_{i_k}$. It is a nonempty family of open sets, since it contains $\emptyset$. By (1) it has a maximal element $W = U_{i_1} \cup \dots \cup U_{i_k}$. For each $i$, the set $W \cup U_i$ is in $\mathcal{W}$ and contains $W$, so $W \cup U_i = W$, and $U_i \subseteq W$. So $U = W$, and finitely many $U_i$ cover $U$. So $U$ is compact.

(4) implies (3). Let $s \subseteq X$, and let $(U_i)_{i \in I}$ be open sets that cover $s$. The union $U = \bigcup_i U_i$ is open, so it is compact by (4). So finitely many $U_i$ cover $U$, and they also cover $s$.

(3) implies (1). Suppose that $X$ is not Noetherian. Then the relation $\supsetneq$ on open sets is not well-founded, so there is a strictly increasing sequence $U_0 \subsetneq U_1 \subsetneq \dots$ of open sets. The union $U$ is compact by (3), and the sets $U_n$ cover it. So finitely many of them cover $U$, and since the sequence increases, one $U_N$ is equal to $U$. Then $U_{N+1} \subseteq U = U_N$, which contradicts $U_N \subsetneq U_{N+1}$. $\square$

::: mathlib
`TopologicalSpace.noetherianSpace_tfae` · `Mathlib.Topology.NoetherianSpace`

The theorem as a list of four statements with `List.TFAE`: `NoetherianSpace α`, `WellFoundedLT (Closeds α)`, compactness of each `s : Set α`, and compactness of each `s : Opens α`. The library uses the equivalence of a well-founded order with the compactness of each element, `wellFoundedGT_iff_isSupFiniteCompact`, in place of the argument with finite unions above.

<?decl TopologicalSpace.noetherianSpace_tfae?>
:::

The direction from (1) to (3) is the form that the library uses most. It is a separate lemma.

**Corollary.** Each subset of a Noetherian space is compact. $\square$

- `TopologicalSpace.NoetherianSpace.isCompact`: the corollary, for each `s : Set α`.

**Corollary (Subspaces, images and unions).** Let $X$ be a Noetherian space.

1. Each subspace $s \subseteq X$ is Noetherian.
2. If $f : X \to Y$ is continuous, then the subspace $f(X)$ of $Y$ is Noetherian.
3. If $Y$ is a space and $s_1, \dots, s_n \subseteq Y$ are Noetherian subspaces, then $s_1 \cup \dots \cup s_n$ is Noetherian.

*Proof.* Use the criterion (3) in each case. A subset $t$ of a subspace is compact in the subspace if and only if it is compact in the whole space. For (1), $t \subseteq s$ is compact in $X$. For (2), $t \subseteq f(X)$ is the image of $f^{-1}(t)$, which is compact in $X$, and continuous images of compact sets are compact. For (3), $t = (t \cap s_1) \cup \dots \cup (t \cap s_n)$ is a finite union of compact sets. $\square$

- `TopologicalSpace.NoetherianSpace.set`: part (1), as an instance.
- `TopologicalSpace.NoetherianSpace.range`: part (2), for `Set.range f`.
- `TopologicalSpace.NoetherianSpace.iUnion`: part (3), for a family indexed by a finite type.

**Corollary.** A Hausdorff Noetherian space is discrete, and so it is finite.

*Proof.* In a Hausdorff space each compact set is closed. Each set is compact, so each set is closed, and each set is open as a complement. So the topology is discrete. A discrete compact space is finite, since the singletons form an open cover. $\square$

- `TopologicalSpace.NoetherianSpace.discrete`: the space is discrete, with `TopologicalSpace.NoetherianSpace.finite` for the second claim.

**Proposition (Decomposition into irreducible sets).** In a Noetherian space each closed set is a finite union of irreducible closed sets.

*Proof.* The proof is by Noetherian induction. Suppose that some closed set has no such decomposition. By criterion (2), there is a minimal closed set $Z$ with no decomposition. The empty set is the empty union, so $Z \ne \emptyset$. If $Z$ is irreducible, then $Z$ is its own decomposition. So $Z$ is not irreducible, and $Z = Z_1 \cup Z_2$ with closed sets $Z_1, Z_2 \subsetneq Z$. By minimality $Z_1$ and $Z_2$ have decompositions, and their union is a decomposition of $Z$. This is a contradiction. $\square$

- `TopologicalSpace.NoetherianSpace.exists_finset_irreducible`: the statement for `s : Closeds α`, with a finite set of irreducible closed sets whose supremum is $s$.

**Corollary.** A Noetherian space has only finitely many irreducible components.

*Proof.* Write $X = Z_1 \cup \dots \cup Z_n$ with $Z_j$ irreducible and closed. Let $C$ be an irreducible component. An irreducible set inside a finite union of closed sets lies in one of them (Chapter 6), so $C \subseteq Z_j$ for some $j$. Since $Z_j$ is irreducible and $C$ is a maximal irreducible set, $C = Z_j$. So each component is one of $Z_1, \dots, Z_n$. $\square$

- `TopologicalSpace.NoetherianSpace.finite_irreducibleComponents`: the set `irreducibleComponents α` is finite.

**Proposition (Open subspaces).** Let $f : Y \to X$ be an open embedding.

1. If $X$ is quasi-separated, then $Y$ is quasi-separated.
2. If $X$ is spectral and $Y$ is compact, then $Y$ is spectral.

*Proof.* Since $f$ is an open embedding, it is a homeomorphism of $Y$ onto the open set $f(Y)$. A set $V \subseteq Y$ is open and compact if and only if $f(V)$ is open and compact in $X$.

For (1), let $U, V \subseteq Y$ be compact and open. Then $f(U)$ and $f(V)$ are compact and open in $X$, so $f(U) \cap f(V)$ is compact. Since $f$ is injective, this set is $f(U \cap V)$. It lies in $f(Y)$, so $U \cap V = f^{-1}(f(U \cap V))$ is compact.

For (2), check the five conditions. $Y$ is T0 as a subspace of a T0 space, and compact by hypothesis. It is quasi-separated by (1). The compact open sets of $X$ form a basis, so each point $f(y)$ in an open set $f(V)$ has a compact open $W$ with $f(y) \in W \subseteq f(V)$, and $f^{-1}(W)$ is a compact open neighbourhood of $y$ inside $V$. For quasi-sobriety, let $Z \subseteq Y$ be closed and irreducible. The closure $\overline{f(Z)}$ in $X$ is closed and irreducible, so it has a generic point $\eta$. The open set $f(Y)$ meets $\overline{f(Z)}$, so it contains $\eta$, since a generic point lies in each open set that meets its closure. Then $\eta = f(z)$, and $z$ is a generic point of $Z$. $\square$

- `QuasiSeparatedSpace.of_isOpenEmbedding`: part (1).
- `Topology.IsOpenEmbedding.spectralSpace`: part (2), with `[CompactSpace X]` for the domain.

**Proposition (Compact open covers).** Let $f_i : X_i \to S$ be a family of continuous open maps, where the compact open sets of each $X_i$ form a basis. Let $U \subseteq S$ be compact and open, and suppose that each point of $U$ is in the image of some $f_i$. Then $U$ is a finite union of sets $f_i(V)$ with $V \subseteq X_i$ compact and open.

*Proof.* Let $x \in U$, with $x = f_i(y)$. The set $f_i^{-1}(U)$ is open and contains $y$, so it contains a compact open $V \ni y$. Then $f_i(V)$ is open, it contains $x$, and it lies in $U$. These sets cover $U$, and $U$ is compact, so finitely many of them cover $U$. $\square$

- `IsCompactOpenCovered.of_isOpenMap`: the proposition, with the conclusion `IsCompactOpenCovered f U`.

### Examples

**Example (The cofinite topology).** Let $X$ be an infinite set, with the closed sets $X$ and the finite subsets. A strictly decreasing sequence of closed sets has at most one term equal to $X$, and after it a strictly decreasing sequence of finite sets, which stops. So $X$ is Noetherian. The criterion says that each subset is compact, and a direct check agrees: an open cover of $s$ has a nonempty member $U$, and $U$ misses only finitely many points of $s$. Two nonempty open sets meet, so $X$ is irreducible, and $X$ is its only irreducible component. Each point is closed, so $\overline{\{x\}} = \{x\} \ne X$, and the set of generic points is empty. So this space is not quasi-sober. It is T1 and not Hausdorff, in agreement with the corollary on Hausdorff Noetherian spaces.

**Example (The prime spectrum of $\mathbb{Z}$).** The points of $\operatorname{Spec} \mathbb{Z}$ are the zero ideal $(0)$ and the ideals $(p)$ for the primes $p$. The closed sets are the sets of primes that contain a fixed ideal $(n)$: for $n \ne 0$ this is the finite set of the $(p)$ with $p \mid n$, and for $n = 0$ it is the whole space. As in the last example, the space is Noetherian, and so each subset is compact. The closure of $(p)$ is $\{(p)\}$, and the closure of $(0)$ is the whole space. So the space is irreducible, and its set of generic points is $\{(0)\}$. The space is T0, compact, quasi-separated and quasi-sober, and its compact open sets are all its open sets, so it is spectral.

**Example (Two order topologies on $\mathbb{N}$).** Give $\mathbb{N}$ the upper set topology of Section 6 of this chapter. The open sets are $\emptyset$ and the rays $[n, \infty)$. An increasing sequence of open sets $[n_0, \infty) \subseteq [n_1, \infty) \subseteq \dots$ has $n_0 \ge n_1 \ge \dots$, so it is eventually constant, and the space is Noetherian. With the reverse order, the open sets are $\emptyset$, $\mathbb{N}$ and the sets $\{0, 1, \dots, n\}$. The sets $\{0, \dots, n\}$ form a strictly increasing sequence, and they cover $\mathbb{N}$ with no finite subcover. So this space is not Noetherian, and the criterion (4) fails for the open set $\mathbb{N}$.

**Counterexample (A compact space that is not quasi-separated).** Let $X = \mathbb{N} \cup \{a, b\}$. Each point of $\mathbb{N}$ is open, and the neighbourhoods of $a$ are the sets $\{a\} \cup C$ with $C \subseteq \mathbb{N}$ cofinite, and the same for $b$. The sets $U = \mathbb{N} \cup \{a\}$ and $V = \mathbb{N} \cup \{b\}$ are open. Each is compact: the member of a cover that contains $a$ already contains all but finitely many points. Their intersection $\mathbb{N}$ is an infinite discrete subspace, so it is not compact. So $X$ is compact and T1 but not quasi-separated. It is not Hausdorff, since $a$ and $b$ have no disjoint neighbourhoods.

### The library around it

Section 7 of this chapter describes the library around sober and spectral spaces. The names of this section are:

- `TopologicalSpace.noetherianSpace_tfae`, the main theorem, and `TopologicalSpace.noetherianSpace_iff_isCompact` for the criterion (3) alone.
- `TopologicalSpace.NoetherianSpace.isCompact`, `TopologicalSpace.NoetherianSpace.set`, `TopologicalSpace.NoetherianSpace.range`, `TopologicalSpace.NoetherianSpace.iUnion` and `TopologicalSpace.NoetherianSpace.discrete` for the corollaries.
- `TopologicalSpace.NoetherianSpace.exists_finset_irreducible` and `TopologicalSpace.NoetherianSpace.finite_irreducibleComponents` for the decomposition.
- `genericPoints`, with `genericPoints.closure` for the density in a quasi-sober space.
- `IsQuasiSeparated`, `QuasiSeparatedSpace.of_isOpenEmbedding` and `Topology.IsOpenEmbedding.spectralSpace` for quasi-separated and spectral spaces.
- `SpectralMap` and `SpectralMapClass` for the bundled spectral maps.
- `IsCompactOpenCovered.of_isOpenMap` for covers by open maps.

### Exercises

1. (A) Show that a finite space is Noetherian, and check directly that each of its subsets is compact.
2. (A) Find the set of generic points of a discrete space and of $\operatorname{Spec} \mathbb{Z}$.
3. (A) Give $\mathbb{R}$ the topology whose open sets are $\emptyset$, $\mathbb{R}$ and the rays $(a, \infty)$. Show that this space is not Noetherian, and find a subset that is not compact.
4. (B) Prove that a continuous map from a Noetherian space to any space is spectral, and that the composition of two spectral maps is spectral.
5. (B) Let $X$ be Noetherian, and let $X = Z_1 \cup \dots \cup Z_n$ with $Z_j$ irreducible and closed, and $Z_i \not\subseteq Z_j$ for $i \ne j$. Prove that $Z_1, \dots, Z_n$ are exactly the irreducible components of $X$.
6. (A) Prove that a quasi-separated space has compact intersections of any finite family of compact open sets.
7. (C) Prove that the decomposition of Exercise 5 is unique: two such decompositions have the same sets.
8. (B) Prove that a Noetherian space that is T0 and quasi-sober is spectral, and that the cofinite topology on an infinite set is not spectral.

### Notes and history

Noetherian spaces carry the name of Emmy Noether, after the chain condition on ideals. The theorem of Hochster says that the spectral spaces are exactly the spaces that are homeomorphic to the prime spectrum of a commutative ring. Hartshorne, *Algebraic Geometry*, Chapter I, treats Noetherian spaces and their irreducible components. Dickmann, Schwartz and Tressl, *Spectral Spaces*, is a full reference for spectral spaces and spectral maps.

### Reference

<?reference?>
