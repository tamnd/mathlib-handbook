---
title: Hamiltonian graphs and edge connectivity
kind: theory
modules:
  - Mathlib.Combinatorics.SimpleGraph.Hamiltonian
  - Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
  - Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
  - Mathlib.Combinatorics.SimpleGraph.Walk.Maps
explains:
  E3: [SimpleGraph.IsHamiltonian, SimpleGraph.IsEdgeConnected]
  E2: [SimpleGraph.Walk.IsHamiltonian, SimpleGraph.Walk.IsHamiltonianCycle, SimpleGraph.IsEdgeReachable, SimpleGraph.Subgraph.Preconnected, SimpleGraph.Subgraph.Connected, SimpleGraph.Walk.transfer]
  E1: auto
lower:
  SimpleGraph.Walk.IsHamiltonian: "the predicate on walks that SimpleGraph.Walk.IsHamiltonianCycle and the definition SimpleGraph.IsHamiltonian build on"
  SimpleGraph.Walk.IsHamiltonianCycle: "the predicate on closed walks that the definition SimpleGraph.IsHamiltonian quantifies over"
  SimpleGraph.IsEdgeReachable: "the form of SimpleGraph.IsEdgeConnected for one pair of vertices"
  SimpleGraph.Subgraph.Preconnected: "the form of SimpleGraph.Preconnected for a subgraph, through the coercion SimpleGraph.Subgraph.coe"
  SimpleGraph.Subgraph.Connected: "the form of SimpleGraph.Connected for a subgraph, through the coercion SimpleGraph.Subgraph.coe"
  SimpleGraph.Walk.transfer: "a tool of the API of walks: it moves a walk to a graph that contains its edges, as in the proofs about SimpleGraph.deleteEdges"
families: []
requires: [V30.C01, V03.C03, V03.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Hamiltonian graphs and edge connectivity

### Overview

Section 2 asks whether a graph holds together. This section asks how well it holds together, in two ways. The first way is a spanning cycle. A Hamiltonian cycle passes through every vertex exactly once, and a graph is Hamiltonian when it has one. The second way is a count. A graph is $k$-edge-connected when it stays connected after the deletion of any $k - 1$ edges. The two notions meet in one result: a Hamiltonian graph has no bridge, so it is $2$-edge-connected when it has at least two vertices.

The decision whether a graph is Hamiltonian is hard, and no simple criterion is known. The sufficient conditions of Dirac and Ore are in the exercises. Edge connectivity is easier: it has a recursive description by the deletion of one edge, and the minimum degree bounds it from above.

Two tools of Mathlib appear in the proofs. The first is connectivity of a subgraph, which Mathlib defines through the coercion of a subgraph to a graph on its own vertex type. The second is the transfer of a walk to a second graph that contains all its edges. A walk that avoids a set $s$ of edges transfers to the graph with $s$ deleted. Section 5 of this chapter gives the API of Hamiltonian walks, and Section 6 gives the API of bridges and edge connectivity. This section gives the definitions and the proofs.

### Definitions

Let $G$ be a graph on a vertex type $V$. Recall from Section 1 that a walk lists its vertices in its support, and that a cycle is a closed walk of length at least $3$ whose vertices are distinct except for the first and the last.

**Definition (Hamiltonian path, Hamiltonian cycle).** A walk $p$ in $G$ is a Hamiltonian path when each vertex of $V$ occurs exactly once in the support of $p$. A closed walk $c$ at $a$ is a Hamiltonian cycle when $c$ is a cycle and the walk obtained from $c$ by the removal of its first vertex is a Hamiltonian path.

A Hamiltonian path is a path, since no vertex repeats. In a Hamiltonian cycle, the first vertex returns at the end, so the removal of the first step leaves each vertex exactly once. The two predicates are the base of the definition of a Hamiltonian graph.

**Definition (Hamiltonian graph).** Let $V$ be finite. The graph $G$ is Hamiltonian when $|V| = 1$ or $G$ has a Hamiltonian cycle.

The name comes from a puzzle of Hamilton on the graph of the dodecahedron. A Hamiltonian cycle is a tour that visits each vertex once and returns to the start, as in the problem of the travelling salesman. The convention for one vertex makes the graph $K_1$ Hamiltonian, although it has no cycle. The graph on no vertex is not Hamiltonian, because it has no closed walk at all. The graph $K_2$ is not Hamiltonian: a cycle needs three distinct vertices.

::: mathlib
`SimpleGraph.IsHamiltonian` · `Mathlib.Combinatorics.SimpleGraph.Hamiltonian`

`G.IsHamiltonian` needs `[Fintype α]` and `[DecidableEq α]`, and it is `Fintype.card α ≠ 1 → ∃ a, ∃ p : G.Walk a a, p.IsHamiltonianCycle`. The walk predicates `SimpleGraph.Walk.IsHamiltonian` and `SimpleGraph.Walk.IsHamiltonianCycle` count the occurrences of a vertex in the list `p.support`, so they need decidable equality. `SimpleGraph.Walk.isHamiltonianCycle_isCycle_and_isHamiltonian_tail` unfolds the second predicate.

<?decl SimpleGraph.IsHamiltonian?>
:::

**Definition (Edge connectivity).** Let $k \in \mathbb{N} \cup \{\infty\}$. Two vertices $u$ and $v$ are $k$-edge-reachable when, for each set $s$ of edges with $|s| < k$, the vertex $v$ is reachable from $u$ in the graph $G - s$. The graph $G$ is $k$-edge-connected when any two of its vertices are $k$-edge-reachable.

The definition measures the cost of a cut. A network is $k$-edge-connected when an enemy must destroy at least $k$ links to split it. The value $k = 1$ gives back preconnectivity: the only set with fewer than one element is empty. The value $k = 0$ gives a condition that each graph satisfies. The value $k = \infty$ means that no finite set of edges disconnects the graph.

Two first properties follow from the definition at once. If $G$ is $k$-edge-connected and $l \le k$, then $G$ is $l$-edge-connected, since fewer sets $s$ are tested. If $G \le H$ and $G$ is $k$-edge-connected, then so is $H$, since $G - s \le H - s$ and a walk of $G - s$ is a walk of $H - s$. For a fixed $k$, $k$-edge-reachability is an equivalence relation: reflexivity holds since $u$ reaches $u$ in each graph, and symmetry and transitivity hold in each graph $G - s$.

::: mathlib
`SimpleGraph.IsEdgeConnected` · `Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity`

`G.IsEdgeConnected k` takes `k : ℕ∞` and is `∀ u v, G.IsEdgeReachable k u v`. The pair predicate `G.IsEdgeReachable k u v` is `∀ ⦃s : Set (Sym2 V)⦄, s.encard < k → (G.deleteEdges s).Reachable u v`, with the extended cardinality `Set.encard`. No finiteness of $V$ is needed. The library states the two first properties as `SimpleGraph.IsEdgeReachable.mono` and `SimpleGraph.IsEdgeReachable.trans` and their companions, and `SimpleGraph.isEdgeConnected_iff` gives the form with `SimpleGraph.Preconnected`.

<?decl SimpleGraph.IsEdgeConnected?>
:::

**Definition (Connected subgraph).** A subgraph $H$ of $G$ is preconnected when the graph on the vertex set of $H$ with the edges of $H$ is preconnected. It is connected when this graph is connected, that is, when $H$ is preconnected and has a vertex.

The definition matters because a walk in $H$ must use only the edges of $H$. A subgraph can have two vertices that $G$ joins, but that $H$ does not join.

**Definition (Transfer of a walk).** Let $p$ be a walk of $G$ from $u$ to $v$, and let $H$ be a graph on $V$ that contains each edge of $p$. The transfer of $p$ to $H$ is the walk of $H$ from $u$ to $v$ with the same sequence of vertices.

The transfer is needed because a walk of $G$ and a walk of $H$ have different types in Mathlib, even with the same vertices. The usual case is $H = G - s$ for a set $s$ of edges that $p$ avoids.

### Theorems and proofs

The first results are about Hamiltonian graphs. Throughout, $V$ is finite with $n$ elements.

**Proposition.** A Hamiltonian path is a path, and its length is $n - 1$.

*Proof.* No vertex occurs twice in the support, so the walk is a path. The support lists each of the $n$ vertices once, so it has $n$ entries. The length of a walk is the number of entries of its support minus one. $\square$

**Proposition.** A Hamiltonian graph is connected.

*Proof.* If $n = 1$, the graph has one vertex and is connected. Otherwise it has a Hamiltonian cycle $c$. Each vertex lies on $c$, and any two vertices on one closed walk are reachable from each other along it. The set $V$ is nonempty, since $c$ has a start. $\square$

**Proposition.** If $G \le H$ and $G$ is Hamiltonian, then $H$ is Hamiltonian.

*Proof.* Each edge of $G$ is an edge of $H$. So a Hamiltonian cycle of $G$, read as a walk of $H$, is a cycle of $H$ with the same vertices. $\square$

The next result connects the two subjects of the section. Recall from Section 6 that an edge $uv$ is a bridge when $u$ and $v$ are not reachable from each other in $G - uv$.

**Theorem.** A finite graph with a bridge is not Hamiltonian.

*Proof.* Let $uv$ be a bridge. Then $u \ne v$, so $n \ge 2$ and $G$ must have a Hamiltonian cycle $c$. Both $u$ and $v$ lie on $c$. The cycle splits at $u$ and $v$ into two walks from $u$ to $v$, and these two walks have no edge in common, since $c$ repeats no edge. At most one of them uses the edge $uv$. The other one is a walk from $u$ to $v$ in $G - uv$. This contradicts the choice of $uv$ as a bridge. $\square$

The proof in Mathlib takes the same route: `SimpleGraph.Walk.IsTrail.isEdgeReachable_two` says that two vertices on a closed trail are $2$-edge-reachable.

**Proposition.** The complete graph on $n$ vertices is Hamiltonian if and only if $n = 1$ or $n \ge 3$.

*Proof.* For $n \ge 3$, list the vertices as $v_1, \ldots, v_n$. The closed walk $v_1 v_2 \cdots v_n v_1$ uses edges of $K_n$, has length $n \ge 3$, and repeats only its first vertex, so it is a Hamiltonian cycle. For $n = 1$ the convention applies. For $n = 0$ there is no closed walk. For $n = 2$, a cycle has length at least $3$ and its tail has at least $3$ distinct vertices, which two vertices cannot provide. $\square$

The rest is about edge connectivity. The first result explains the value $k = 1$.

**Proposition.** $G$ is $1$-edge-connected if and only if $G$ is preconnected.

*Proof.* A set $s$ of edges has $|s| < 1$ if and only if $s = \emptyset$, and $G - \emptyset = G$. $\square$

**Proposition.** Let $V$ have at least two elements, and let $G$ be $k$-edge-connected. Then $k \le \deg(u)$ for each vertex $u$ of finite degree.

*Proof.* Choose $v \ne u$, and let $s$ be the set of the $\deg(u)$ edges at $u$. Assume $\deg(u) < k$. Then $|s| < k$, so $G - s$ has a walk from $u$ to $v$. This walk is not empty, since $u \ne v$, so its first step is an edge at $u$. But $G - s$ has no edge at $u$. $\square$

So the edge connectivity of a graph is at most its minimum degree. The bound can be strict: two copies of $K_4$ joined by one edge have minimum degree $3$, and the joining edge is a bridge.

**Theorem.** Let $k \ne 0$. The graph $G$ is $(k + 1)$-edge-connected if and only if $G - e$ is $k$-edge-connected for each edge $e$.

*Proof.* Assume that $G$ is $(k + 1)$-edge-connected, and let $s$ be a set of edges with $|s| < k$. Then $(G - e) - s = G - (s \cup \{e\})$, and $|s \cup \{e\}| \le |s| + 1 < k + 1$. So any two vertices are reachable in this graph. Conversely, let $s$ be a set with $|s| < k + 1$. If $s$ is empty, choose any $e$. The graph $G - e$ is $k$-edge-connected with $k \ne 0$, so it is preconnected, and the larger graph $G$ is preconnected. If $s$ has an element $e$, then $G - s = (G - e) - (s \setminus \{e\})$, and $|s \setminus \{e\}| = |s| - 1 < k$. The hypothesis on $G - e$ gives the reachability in $G - s$. $\square$

For $k = 1$, the theorem and the previous proposition say that $G$ is $2$-edge-connected if and only if $G - e$ is preconnected for each edge $e$, that is, if and only if $G$ has no bridge. Section 6 states this as `SimpleGraph.isEdgeConnected_two_iff_forall_not_isBridge`. With the theorem on bridges, it gives the following.

**Corollary.** A Hamiltonian graph is $2$-edge-connected.

*Proof.* A Hamiltonian graph has no bridge, by the theorem on bridges. A graph with no bridge is $2$-edge-connected, by the case $k = 1$ above. $\square$

The last two results are about the tools.

**Proposition.** Let $H$ and $K$ be preconnected subgraphs of $G$ with a common vertex. Then $H \cup K$ is connected.

*Proof.* Let $w$ be a common vertex. A vertex of $H$ reaches $w$ in $H$, and a vertex of $K$ reaches $w$ in $K$. Walks in $H$ and in $K$ are walks in $H \cup K$. So each vertex of $H \cup K$ reaches $w$, and $H \cup K$ is connected. $\square$

**Proposition.** The transfer of a walk has the same length, the same support and the same list of edges as the walk. The transfer of a Hamiltonian path is a Hamiltonian path.

*Proof.* The transfer is defined by induction on the walk. It keeps each step and changes only the proof that the step is an edge. So the length, the support and the edges do not change. A Hamiltonian path is a condition on the support only. $\square$

### Examples

**Example.** The cycle graph $C_n$ on `Fin n` with $n \ge 3$ is Hamiltonian. The walk $0, 1, \ldots, n - 1, 0$ follows its edges, has length $n$, and repeats only the vertex $0$. Mathlib states the full answer as `SimpleGraph.isHamiltonian_cycleGraph_iff`: $C_n$ is Hamiltonian if and only if $n = 1$ or $n \ge 3$. For $n \ge 3$ the graph $C_n$ is also $2$-edge-connected, by the corollary. It is not $3$-edge-connected, since each vertex has degree $2$ and the degree bounds the edge connectivity.

**Example.** The complete bipartite graph $K_{2,3}$ is not Hamiltonian. Its edges join the side $A$ with $2$ vertices to the side $B$ with $3$ vertices. A cycle alternates between $A$ and $B$, so it has as many vertices in $A$ as in $B$. A Hamiltonian cycle would contain all $5$ vertices, which is not possible. The graph $K_{2,3}$ has no bridge, so the converse of the theorem on bridges fails.

**Example.** A tree with at least two vertices is not Hamiltonian. Each edge of a tree is a bridge, by Section 3 of this chapter, so the theorem on bridges applies. For the path $P_3$ with edges $12$ and $23$, the walk $1, 2, 3$ is a Hamiltonian path, but no Hamiltonian cycle exists.

**Example.** The complete graph $K_n$ with $n \ge 2$ is $(n - 1)$-edge-connected and not $n$-edge-connected. The degree of each vertex is $n - 1$, so the bound by the degree excludes $k = n$. Let $s$ be a set of at most $n - 2$ edges and let $u \ne v$. If $uv \notin s$, the edge $uv$ joins them in $K_n - s$. If $uv \in s$, at most $n - 3$ edges of $s$ remain. The $n - 2$ walks $u, w, v$ with $w \ne u, v$ have no edge in common, so at least one of them avoids $s$.

**Example.** For a walk $p$ of $G$, the subgraph `p.toSubgraph` of its vertices and edges is connected (`SimpleGraph.Walk.toSubgraph_connected`). The union of two such subgraphs for walks with a common vertex is connected, by the proposition on unions. In contrast, the subgraph of $K_3$ with all three vertices and only the edge $12$ is not connected, although $K_3$ is.

### The library around it

The module `Mathlib.Combinatorics.SimpleGraph.Hamiltonian` has the three predicates of this section. The results on Hamiltonian graphs are `SimpleGraph.IsHamiltonian.connected`, `SimpleGraph.IsHamiltonian.mono`, `SimpleGraph.IsBridge.not_isHamiltonian` and `SimpleGraph.isHamiltonian_top_iff`. The criterion `SimpleGraph.isHamiltonian_iff_cycleGraph_isContained` says that, for $n \ge 3$, $G$ is Hamiltonian if and only if it contains a copy of $C_n$.

- `SimpleGraph.Walk.IsHamiltonian`: the predicate `∀ a, p.support.count a = 1` on a walk, with `SimpleGraph.Walk.IsHamiltonian.isPath` and `SimpleGraph.Walk.IsHamiltonian.length_eq` for the first proposition.
- `SimpleGraph.Walk.IsHamiltonianCycle`: a structure that extends `SimpleGraph.Walk.IsCycle` with the field that the tail of the walk is Hamiltonian, and `SimpleGraph.Walk.IsHamiltonianCycle.connected` gives connectivity.
- `SimpleGraph.IsEdgeReachable`: the pair form of edge connectivity, with `SimpleGraph.isEdgeReachable_one`, `SimpleGraph.isEdgeReachable_two` and the degree bound `SimpleGraph.IsEdgeReachable.le_degree`.
- `SimpleGraph.Subgraph.Preconnected`: a structure with the one field `SimpleGraph.Subgraph.Preconnected.coe`, which says that the coercion `H.coe` is preconnected.
- `SimpleGraph.Subgraph.Connected`: the same for connectivity, with `SimpleGraph.Subgraph.connected_iff` for the split into preconnectivity and a vertex, and `SimpleGraph.Subgraph.connected_sup` for the proposition on unions.
- `SimpleGraph.Walk.transfer`: the walk `p.transfer H h` of `H`, with `SimpleGraph.Walk.length_transfer`, `SimpleGraph.Walk.support_transfer`, `SimpleGraph.Walk.edges_transfer` and `SimpleGraph.Walk.isHamiltonian_transfer`. When `G ≤ H`, `SimpleGraph.Walk.transfer_eq_mapLe` identifies it with the map along the inclusion.

The edge connectivity results are `SimpleGraph.isEdgeConnected_one`, `SimpleGraph.IsEdgeConnected.connected` for $k \ne 0$ on a nonempty type, `SimpleGraph.isEdgeConnected_add_one` for the recursion, and `SimpleGraph.isEdgeConnected_top_iff_forall_finite` for $k = \infty$.

Common errors of a learner:

- The structures `SimpleGraph.Subgraph.Connected` and `SimpleGraph.Connected` are different. For `H : G.Subgraph`, the term `H.Connected` refers to the first one, and the lemmas about the second one apply to `H.coe`.
- `SimpleGraph.IsEdgeConnected` with `k = 0` holds for each graph, and with `k = 1` it does not need a vertex. Use `SimpleGraph.IsEdgeConnected.connected` with `[Nonempty V]` to get connectivity.

### Exercises

1. (A) Show that the path graph on $n \ge 2$ vertices has a Hamiltonian path and is not Hamiltonian.
2. (A) Show that $K_{m,n}$ with $m \ne n$ is not Hamiltonian, and that $K_{n,n}$ is Hamiltonian for $n \ge 2$.
3. (A) Show that a $k$-edge-connected graph on $n \ge 2$ vertices with $k$ finite has at least $kn/2$ edges.
4. (B) Show that the Petersen graph is $3$-edge-connected.
5. (B) Let $H$ be a subgraph of $G$. Show that $H$ is connected if and only if $H$ has a vertex and any two vertices of $H$ are joined by a walk of $G$ whose edges are all edges of $H$. Use the transfer of walks.
6. (B) Show that a Hamiltonian graph on $n \ge 3$ vertices stays connected after the deletion of any one vertex.
7. (C) Prove the theorem of Dirac: a graph on $n \ge 3$ vertices with $\delta(G) \ge n/2$ is Hamiltonian. Hint: take a longest path, show that its ends have all their neighbours on it, and close it to a cycle.

### Notes and history

The name of a Hamiltonian cycle comes from the icosian game of W. R. Hamilton, a puzzle about a spanning cycle on the dodecahedron. The decision problem for Hamiltonian cycles is NP-complete, and the conditions of Dirac and of Ore are the standard sufficient conditions. For edge connectivity, the theorem of Menger says that two vertices are $k$-edge-reachable if and only if $k$ walks with no common edge join them. The header of `Mathlib.Combinatorics.SimpleGraph.Hamiltonian` lists Bhavik Mehta, Rishi Mehta, Linus Sommer, Yue Sun and Snir Broshi, and the header of `Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity` lists Youheng Luo.

### Reference

<?reference?>
