---
title: Subgraphs, deletion and bonds
kind: theory
modules:
  - Mathlib.Combinatorics.Graph.Subgraph
  - Mathlib.Combinatorics.Graph.Delete
  - Mathlib.Combinatorics.Graph.Connected.EdgeCut
explains:
  E3: [Graph.IsBond]
  E2: [Graph.IsSpanningSubgraph, Graph.IsInducedSubgraph, Graph.IsClosedSubgraph, Graph.restrict, Graph.deleteEdges, Graph.induce, Graph.deleteVerts, Graph.IsEdgeCut, Graph.IsBridge]
  E1: auto
lower:
  Graph.IsSpanningSubgraph: "the subgraph order with the one extra field V(H) = V(G); its main lemma is Graph.IsSpanningSubgraph.ext_of_edgeSet"
  Graph.IsInducedSubgraph: "the subgraph order with one extra field on the links between vertices of H; its main lemma is Graph.IsInducedSubgraph.ext_of_vertexSet"
  Graph.IsClosedSubgraph: "a union of components, stated with edges; its API is transfer lemmas such as Graph.IsClosedSubgraph.mem_iff_of_isLink"
  Graph.restrict: "an operation given by a formula for the edge set and the links; its API is simp lemmas such as Graph.restrict_restrict"
  Graph.deleteEdges: "an operation given by a formula for the edge set and the links; its API is simp lemmas such as Graph.deleteEdges_le"
  Graph.induce: "an operation given by a formula for the vertex set and the links; its API is simp lemmas such as Graph.induce_le"
  Graph.deleteVerts: "the induced subgraph on V(G) minus a set; its API is simp lemmas such as Graph.deleteVerts_isLink"
  Graph.IsEdgeCut: "the image of Graph.edgeCut; the section uses it as the step to bonds, which it treats in full"
  Graph.IsBridge: "the special case of a singleton edge cut; its main fact is Graph.isBond_singleton_iff_isBridge"
families: []
requires: [V30.C01, V03.C03, V04.C01]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Subgraphs, deletion and bonds

### Overview

Section 4 of this chapter studies the axioms of a graph $G$ with a vertex set $V(G)$, an edge set $E(G)$ and a link relation $\mathrm{L}_G(e, x, y)$. This section studies the subgraphs of such a graph and the sets of edges that separate it.

A subgraph of $G$ is a graph $H$ with $V(H) \subseteq V(G)$ whose links are links of $G$. Three special kinds of subgraphs occur in each text on graphs. A spanning subgraph keeps all the vertices. An induced subgraph keeps all the edges between its vertices. A closed subgraph is a union of components. Four operations make subgraphs: the restriction to a set of edges, the deletion of a set of edges, the induced subgraph on a set of vertices, and the deletion of a set of vertices.

The second part of the section is about edge cuts. For a set $S$ of vertices, the cut $\delta(S)$ is the set of edges with one end in $S$ and one end outside $S$. A *bond* is a minimal nonempty edge cut. Bonds are the cocircuits of the cycle matroid of the graph, so they relate this chapter to Chapter 9. The main theorem of the section says that each edge cut of a finite graph is a disjoint union of bonds.

Because the edges have names, a cut is a set of edges and not a set of pairs of vertices. Two parallel edges between $u$ and $v$ are two elements of a cut, and a loop is never in a cut.

### Definitions

In this section, $G$ and $H$ are graphs with vertices in $\alpha$ and edges in $\beta$. The subgraph order $H \le G$ means $V(H) \subseteq V(G)$ and that each link $\mathrm{L}_H(e, x, y)$ is a link $\mathrm{L}_G(e, x, y)$. It is a partial order, and it implies $E(H) \subseteq E(G)$.

**Definition (Spanning, induced and closed subgraphs).** Let $H \le G$.

1. $H$ is a *spanning* subgraph of $G$ if $V(H) = V(G)$.
2. $H$ is an *induced* subgraph of $G$ if each link $\mathrm{L}_G(e, x, y)$ with $x, y \in V(H)$ is a link of $H$.
3. $H$ is a *closed* subgraph of $G$ if it is induced, and each edge of $G$ incident to a vertex of $H$ is an edge of $H$.

These are the structures `Graph.IsSpanningSubgraph`, `Graph.IsInducedSubgraph` and `Graph.IsClosedSubgraph`, with the notations `H ≤s G`, `H ≤i G` and `H ≤c G`. Each structure extends `H ≤ G`. Each of the three relations is a partial order on the type `Graph α β`.

**Definition (Restriction and deletion of edges).** Let $F$ be a set of edges. The *restriction* of $G$ to $F$ has the vertex set $V(G)$, the edge set $E(G) \cap F$, and the links $\mathrm{L}_G(e, x, y)$ with $e \in F$. The *deletion* $G \setminus F$ has the vertex set $V(G)$, the edge set $E(G) \setminus F$, and the links $\mathrm{L}_G(e, x, y)$ with $e \notin F$.

These are `Graph.restrict` and `Graph.deleteEdges`. The set $F$ need not be a subset of $E(G)$. Mathlib defines the deletion as a copy of a restriction, so that its edge set is $E(G) \setminus F$ by definition.

**Definition (Induced subgraph and deletion of vertices).** Let $X$ be a set of vertices. The *induced subgraph* $G[X]$ has the vertex set $X$ and the links $\mathrm{L}_G(e, x, y)$ with $x, y \in X$. The *deletion* $G - X$ is $G[V(G) \setminus X]$.

These are `Graph.induce` and `Graph.deleteVerts`. The definition of $G[X]$ does not need $X \subseteq V(G)$. If $X \not\subseteq V(G)$, then $G[X]$ is a graph, but it is not a subgraph of $G$.

**Definition (Edge cut and bridge).** For a set $S$ of vertices, the *cut* of $S$ is
$$\delta(S) = \{e : \mathrm{L}_G(e, u, v) \text{ for some } u \in S \text{ and } v \notin S\}.$$
A set $F$ of edges is an *edge cut* if $F = \delta(S)$ for some set $S$. An edge $e$ is a *bridge* if $\{e\}$ is an edge cut.

These are `Graph.edgeCut`, `Graph.IsEdgeCut` and `Graph.IsBridge`. The set $S$ can contain elements of $\alpha$ outside $V(G)$. They do not change the cut, since the ends of an edge are vertices.

A classical text calls $e$ a bridge when the deletion of $e$ makes more components. The two definitions agree. If $\{e\} = \delta(S)$, then $e$ is the only edge between $S$ and its complement, so the ends of $e$ are in different components of $G \setminus \{e\}$. Conversely, if the ends of $e$ are in different components of $G \setminus \{e\}$, then the component $S$ of one end satisfies $\delta(S) = \{e\}$. Mathlib uses the cut form, because it needs no notion of connectivity.

**Definition (Bond).** A *bond* of $G$ is an edge cut $B$ that is nonempty and minimal for inclusion among the nonempty edge cuts. So $B$ is a bond if $B$ is a nonempty edge cut and each nonempty edge cut $C \subseteq B$ is equal to $B$.

::: mathlib
`Graph.IsBond` · `Mathlib.Combinatorics.Graph.Connected.EdgeCut`

`Graph.IsBond G B` is defined as `Minimal (fun F ↦ G.IsEdgeCut F ∧ F.Nonempty) B`, with `Minimal` from Volume 4, Chapter 1. The basic facts are `Graph.IsBond.isEdgeCut`, `Graph.IsBond.nonempty` and `Graph.IsBond.subset`, which says that a bond is a set of edges of $G$. There is no hypothesis of finiteness.

<?decl Graph.IsBond?>
:::

### Theorems and proofs

**Proposition (The four operations make subgraphs).** Let $F$ be a set of edges and $X$ a set of vertices.

1. The restriction of $G$ to $F$ and the deletion $G \setminus F$ are spanning subgraphs of $G$, and the restriction of $G$ to $F$ is $G \setminus (E(G) \setminus F)$.
2. If $X \subseteq V(G)$, then $G[X]$ is an induced subgraph of $G$. In particular $G - X \le G$.

*Proof.* (1) Both graphs have the vertex set $V(G)$, and each of their links is a link of $G$. Both sides of the equation have the vertex set $V(G)$ and the link $\mathrm{L}_G(e, x, y)$ exactly when $e \in F$, since $\mathrm{L}_G(e, x, y)$ implies $e \in E(G)$. (2) The vertex set $X$ is in $V(G)$, and each link of $G[X]$ is a link of $G$. If $\mathrm{L}_G(e, x, y)$ with $x, y \in X$, then this is a link of $G[X]$ by definition. $\square$

In Mathlib, these are `Graph.restrict_le`, `Graph.deleteEdges_le`, `Graph.restrict_eq_deleteEdges`, `Graph.induce_le` and `Graph.deleteVerts_le`.

**Proposition (Extension lemmas).** Let $H \le G$.

1. If $H$ is spanning and $E(H) = E(G)$, then $H = G$.
2. If $H$ is induced and $V(H) = V(G)$, then $H = G$.

*Proof.* Two subgraphs of one graph that have the same vertex set and the same edge set are equal, since on an edge of $H$ the links of $H$ and $G$ agree. In (1) the vertex sets are equal by definition. In (2), let $e \in E(G)$ with $\mathrm{L}_G(e, x, y)$. Then $x, y \in V(G) = V(H)$, so $\mathrm{L}_H(e, x, y)$ and $e \in E(H)$. So $E(H) = E(G)$. $\square$

These are `Graph.IsSpanningSubgraph.ext_of_edgeSet` and `Graph.IsInducedSubgraph.ext_of_vertexSet`.

**Proposition (A closed subgraph does not cut an edge).** Let $H$ be a closed subgraph of $G$, and let $\mathrm{L}_G(e, x, y)$. Then $x \in V(H)$ if and only if $y \in V(H)$.

*Proof.* Let $x \in V(H)$. The vertex $x$ is incident to $e$, so $e \in E(H)$ by closedness. Since $H \le G$, the edge $e$ has the same ends in $H$ and in $G$, so $\mathrm{L}_H(e, x, y)$ and $y \in V(H)$. The converse follows by the symmetry of the link relation. $\square$

This is `Graph.IsClosedSubgraph.mem_iff_of_isLink`. The converse is `Graph.edgeCut_eq_empty_iff`: for $S \subseteq V(G)$, the cut $\delta(S)$ is empty if and only if $G[S]$ is a closed subgraph. Section 1 gives its proof.

**Lemma (Cuts in a subgraph).** Let $H \le G$ and let $S$ be a set of vertices. The cut of $S$ in $H$ is $E(H) \cap \delta(S)$, where $\delta(S)$ is the cut in $G$. If $H$ is closed and $S \subseteq V(H)$, then the cut of $S$ in $H$ is $\delta(S)$.

*Proof.* An edge $e \in E(H)$ has the same ends in $H$ and in $G$. So $e$ has one end in $S$ and one outside $S$ in $H$ if and only if this is true in $G$. This gives the first claim. If $H$ is closed and $e \in \delta(S)$, then $e$ is incident to a vertex of $S \subseteq V(H)$, so $e \in E(H)$. So $E(H) \cap \delta(S) = \delta(S)$. $\square$

The first claim is `Graph.IsSubgraph.edgeCut_eq_inter`, and `Graph.IsEdgeCut.inter_edgeSet_of_le` gives the form for edge cuts.

**Theorem (Bonds of a closed subgraph).** Let $H$ be a closed subgraph of $G$, and let $B$ be a bond of $H$. Then $B$ is a bond of $G$.

*Proof.* Since $B$ is an edge cut of $H$, there is $S \subseteq V(H)$ with $B$ equal to the cut of $S$ in $H$. By the lemma, $B = \delta(S)$ in $G$, so $B$ is a nonempty edge cut of $G$. Let $C \subseteq B$ be a nonempty edge cut of $G$. Then $C \subseteq B \subseteq E(H)$, so $C = E(H) \cap C$, and by the lemma $C$ is an edge cut of $H$. By the minimality of $B$ in $H$, $C = B$. So $B$ is a bond of $G$. $\square$

This is `Graph.IsBond.of_isClosedSubgraph`. So the bonds of a graph are the bonds of its components, and it is enough to study bonds of connected graphs.

**Lemma (Existence of bonds).** Let $F$ be a finite nonempty edge cut of $G$. Then $F$ contains a bond of $G$.

*Proof.* The family of the nonempty edge cuts $C \subseteq F$ contains $F$, so it is not empty. Each member is a subset of the finite set $F$. Choose a member $B$ with the least number of elements. If $C \subseteq B$ is a nonempty edge cut, then $C$ is in the family and $|C| \le |B|$, so $|C| = |B|$ and $C = B$. So $B$ is a bond. $\square$

**Theorem (Edge cuts are disjoint unions of bonds).** Let $F$ be a finite edge cut of $G$. Then there are pairwise disjoint bonds $B_1, \ldots, B_k$ of $G$, with $k \ge 0$, such that $F = B_1 \cup \cdots \cup B_k$.

*Proof.* Use strong induction on $|F|$. If $F = \emptyset$, take $k = 0$. Let $F$ be nonempty. By the lemma, $F$ contains a bond $B_1$. Since $B_1 \subseteq F$, the difference $F \setminus B_1$ is the symmetric difference $F \mathbin{\triangle} B_1$. The edge cuts are closed under symmetric difference, since $\delta(S) \mathbin{\triangle} \delta(S') = \delta(S \mathbin{\triangle} S')$. So $F \setminus B_1$ is an edge cut. It has fewer elements than $F$, because $B_1$ is nonempty. By induction, $F \setminus B_1 = B_2 \cup \cdots \cup B_k$ with pairwise disjoint bonds $B_2, \ldots, B_k$. These bonds are in $F \setminus B_1$, so they are disjoint from $B_1$. $\square$

The library does not state this theorem. Its two steps are in the library: the identity $\delta(S \mathbin{\triangle} S') = \delta(S) \mathbin{\triangle} \delta(S')$ is `Graph.edgeCut_symmDiff`, with a proof in Section 1, and the closure of edge cuts under symmetric difference is `Graph.IsEdgeCut.symmDiff`.

**Corollary.** An edge $e$ of a finite graph is in some bond if and only if $e$ is not a loop.

*Proof.* A loop has its two ends equal, so it has no end in $S$ and the other end outside $S$. So a loop is in no cut. If $e$ links $u \ne v$, then $e \in \delta(\{u\})$, a finite nonempty edge cut. By the theorem, $e$ is in one of the bonds of a decomposition of $\delta(\{u\})$. $\square$

The singleton bonds are exactly the bridges, by `Graph.isBond_singleton_iff_isBridge`. If $B$ is a bond and $e \in B$, then $e$ is a bridge of $G \setminus (B \setminus \{e\})$, by `Graph.IsBond.isBridge_deleteEdges`. Section 1 proves both.

### Examples

**Example (The subgraphs of two triangles).** Let $G$ be the disjoint union of a triangle $T_1$ on $\{1, 2, 3\}$ and a triangle $T_2$ on $\{4, 5, 6\}$, with edges named by their ends. Then $G[\{1, 2, 3\}] = T_1$ is a closed subgraph, since no edge of $G$ leaves $\{1, 2, 3\}$. The subgraph $G[\{1, 2\}]$ with the one edge $12$ is induced, but it is not closed, since the edge $13$ is incident to $1$ and is not in it. The deletion $G \setminus \{12\}$ is spanning, but it is not induced, since the edge $12$ links two of its vertices.

**Example (The bonds of a cycle).** Let $C$ be the cycle with vertices $1, 2, 3, 4$ and edges $a = 12$, $b = 23$, $c = 34$ and $d = 41$. Then $\delta(\{1\}) = \{a, d\}$, $\delta(\{2\}) = \{a, b\}$, $\delta(\{1, 2\}) = \{b, d\}$ and $\delta(\{2, 3\}) = \{a, c\}$. Each set $S$ with $\emptyset \ne S \ne V(C)$ cuts the cycle in at least two places, so no single edge is a cut, and $C$ has no bridge. So the bonds of $C$ are the six sets of two edges. The cut $\delta(\{1, 3\}) = \{a, b, c, d\}$ is not a bond, and the theorem gives the decomposition $\{a, d\} \cup \{b, c\}$.

**Example (Parallel edges and a loop).** Let $G$ have the vertices $u, v$, two parallel edges $e, f$ between $u$ and $v$, and a loop $\ell$ at $v$. The edge cuts are $\delta(\emptyset) = \emptyset$ and $\delta(\{u\}) = \delta(\{v\}) = \{e, f\}$. So $\{e, f\}$ is the only bond. Neither $e$ nor $f$ is a bridge. In $G \setminus \{f\}$, the edge $e$ is a bridge, as `Graph.IsBond.isBridge_deleteEdges` predicts. The loop $\ell$ is in no cut, as in the corollary.

**Example (A path).** Let $P$ be the path $1, 2, 3$ with edges $a = 12$ and $b = 23$. Then $\delta(\{1\}) = \{a\}$ and $\delta(\{3\}) = \{b\}$, so both edges are bridges, and the bonds are $\{a\}$ and $\{b\}$. The cut $\delta(\{2\}) = \{a, b\}$ is the disjoint union of the two bonds.

**Counterexample (An induced subgraph outside the graph).** Let $G$ be the graph with one vertex $1$ and no edges, and let $X = \{1, 2\}$. Then $G[X]$ has the vertex set $\{1, 2\}$ and no edges. It is a graph, but $G[X] \not\le G$, since $2 \notin V(G)$. This is why `Graph.induce_le` has the hypothesis $X \subseteq V(G)$.

### The library around it

The three kinds of subgraphs live in `Mathlib.Combinatorics.Graph.Subgraph`, the four operations in `Mathlib.Combinatorics.Graph.Delete`, and the cuts in `Mathlib.Combinatorics.Graph.Connected.EdgeCut`. Most lemmas about the operations are simp lemmas that compute the vertex set, the edge set and the links.

- `Graph.IsSpanningSubgraph`: `H ≤s G` holds when `H ≤ G` and `V(H) = V(G)`.
- `Graph.IsInducedSubgraph`: `H ≤i G` holds when `H ≤ G` and each link of `G` between two vertices of `H` is a link of `H`.
- `Graph.IsClosedSubgraph`: `H ≤c G` holds when `H ≤i G` and each edge of `G` incident to a vertex of `H` is in `E(H)`.
- `Graph.restrict`: `G.restrict F` has the vertex set `V(G)`, the edge set `E(G) ∩ F` and the links of `G` with an edge in `F`.
- `Graph.deleteEdges`: `G.deleteEdges F` has the vertex set `V(G)`, the edge set `E(G) \ F` and the links of `G` with an edge outside `F`.
- `Graph.induce`: `G.induce X` has the vertex set `X` and the links of `G` with both ends in `X`.
- `Graph.deleteVerts`: `G.deleteVerts X` is `G.induce (V(G) \ X)`, and its links are given by `Graph.deleteVerts_isLink`.
- `Graph.IsEdgeCut`: `G.IsEdgeCut F` holds when `G.edgeCut S = F` for some set `S`; `Graph.IsEdgeCut.exists_edgeCut` gives such an `S` inside `V(G)`.
- `Graph.IsBridge`: `G.IsBridge e` is `G.IsEdgeCut {e}`, and `Graph.IsBridge.mem_edgeSet` says that a bridge is an edge of `G`.

Other lemmas compare the operations: `Graph.restrict_restrict` and `Graph.deleteEdges_deleteEdges` compose two restrictions or two deletions, and `Graph.induce_vertexSet` says that $G[V(G)] = G$. The criteria `Graph.IsSubgraph.not_isInducedSubgraph_iff` and `Graph.IsInducedSubgraph.not_isClosedSubgraph_iff_exists_adj` say when a subgraph fails to be induced or closed. For simple graphs of Chapter 1, the analogous operations are `SimpleGraph.deleteEdges` and `SimpleGraph.induce`.

### Exercises

1. (A) Show that $G \setminus \emptyset = G$ and that $G - \emptyset = G$.
2. (A) Let $H$ be an induced subgraph of $G$. Show that $H = G[V(H)]$.
3. (A) Find the edge cuts and the bonds of the triangle with edges $a = 12$, $b = 23$ and $c = 13$.
4. (B) Show that $(G \setminus F_1) \setminus F_2 = G \setminus (F_1 \cup F_2)$ for all sets $F_1, F_2$ of edges.
5. (B) Let $H$ be a closed subgraph of $G$. Show that $G - V(H)$ is a closed subgraph of $G$, and that each edge of $G$ is in $E(H)$ or in $E(G - V(H))$.
6. (B) Show that an edge $e$ of a tree is a bridge. Hint: delete $e$, and let $S$ be the set of the vertices joined to one end of $e$ by a path without $e$.
7. (C) Let $G$ be a connected finite graph and let $\emptyset \ne S \subsetneq V(G)$. Show that $\delta(S)$ is a bond if and only if $G[S]$ and $G[V(G) \setminus S]$ are both connected.
8. (C) Let $C$ be the set of edges of a cycle of $G$, and let $S$ be a set of vertices. Show that $|C \cap \delta(S)|$ is even. Deduce that a bond and the edge set of a cycle never meet in exactly one edge.

### Notes and history

Spanning, induced and closed subgraphs, deletion and contraction are the basic operations of the books on graph theory, for example the book of Diestel. With names for the edges, deletion and restriction are operations on a set of edges, and the subgraph order is a partial order on one type. This is the same design as for matroids in Chapter 9, where the deletion and contraction of Section 3 act on a ground set inside a fixed type.

The bonds of a connected graph are the minimal sets of edges whose deletion disconnects the graph. They are the circuits of the dual of the cycle matroid, and the decomposition theorem of this section is the graphic case of the fact that each union of cocircuits is a disjoint union of cocircuits. For a planar graph, the bonds correspond to the cycles of a dual graph.

### Reference

<?reference?>
