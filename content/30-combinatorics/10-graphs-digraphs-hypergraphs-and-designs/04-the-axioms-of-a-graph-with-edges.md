---
title: The axioms of a graph with edges
kind: theory
modules:
  - Mathlib.Combinatorics.Graph.Basic
  - Mathlib.Combinatorics.Graph.Simple
  - Mathlib.Combinatorics.Digraph.Basic
  - Mathlib.Combinatorics.Digraph.Orientation
  - Mathlib.Combinatorics.Hypergraph.Basic
explains:
  E3: [Graph]
  E2: [Graph.isLink_iff_inc, Graph.ext_inc, Graph.IsLink.isLink_iff_sym2_eq, Graph.noEdge, Graph.banana, Graph.bouquet, Graph.ofSimpleGraph, Graph.Loopless, Graph.Simple, Graph.toSimpleGraph, Digraph, Digraph.toSimpleGraphInclusive, Digraph.toSimpleGraphStrict, Hypergraph]
  E1: auto
lower:
  Graph.ofSimpleGraph: "a construction that compares the definition Graph with SimpleGraph; its API is Graph.ofSimpleGraph_adj_iff"
  Graph.Loopless: "a condition on the definition Graph with a short API, such as Graph.Loopless.anti"
  Graph.Simple: "a condition on the definition Graph with a short API, such as Graph.Simple.anti and Graph.IsLink.eq"
  Graph.toSimpleGraph: "a forgetful construction from Graph to SimpleGraph; its API is Graph.toSimpleGraph_adj_iff"
  Digraph: "a structure with one relation field; its API is the Boolean algebra of digraphs and the two maps to SimpleGraph"
  Digraph.toSimpleGraphInclusive: "one of the two forgetful maps from Digraph to SimpleGraph, with the API Digraph.toSimpleGraphInclusive_mono"
  Digraph.toSimpleGraphStrict: "one of the two forgetful maps from Digraph to SimpleGraph, with the API Digraph.toSimpleGraphStrict_subgraph_toSimpleGraphInclusive"
  Hypergraph: "a structure of two sets with one axiom; its API is a few predicates and constructions such as Hypergraph.IsLinear and Hypergraph.completeOn"
families: []
requires: [V30.C01, V03.C03, V03.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The axioms of a graph with edges

### Overview

Section 1 of this chapter describes the library around the type `Graph α β`: subgraphs, deletion, maps and edge cuts. This section studies the definition itself. A graph in this sense is a set of vertices, a set of edges and a relation that gives the ends of each edge. The relation is given by four axioms, and these axioms are short. The section shows what follows from them: each edge has an unordered pair of ends, the incidence relation fixes the graph, and in a finite graph the sum of the degrees is twice the number of edges.

The definition allows loops and parallel edges. A loop is an edge whose two ends are equal. Two edges are parallel when they have the same ends. So the type covers the multigraphs of the classical texts, for example the graph of the seven bridges of Königsberg, which has four vertices and seven edges.

The edges have their own type $\beta$. This is the difference with `SimpleGraph` of Chapter 1, where an edge is only an unordered pair of vertices. With names for edges, the statement "the edge $e$ links $x$ to $y$" is a relation between three terms.

The last definitions compare the type with the other graph types of the library. The classes of loopless and simple graphs and the map to `SimpleGraph` relate it to Chapter 1. A digraph has an orientation on each edge and no names for edges. A hypergraph has edges that are arbitrary sets of vertices, so an edge can have more than two ends.

### Definitions

**Definition (Graph with edges).** Let $\alpha$ and $\beta$ be types. A *graph* $G$ with vertices in $\alpha$ and edges in $\beta$ consists of a set $V(G) \subseteq \alpha$, a set $E(G) \subseteq \beta$, and a relation $\mathrm{L}_G(e, x, y)$ on $\beta \times \alpha \times \alpha$, read "$e$ links $x$ to $y$", with these four axioms.

1. Symmetry: if $\mathrm{L}_G(e, x, y)$, then $\mathrm{L}_G(e, y, x)$.
2. At most two ends: if $\mathrm{L}_G(e, x, y)$ and $\mathrm{L}_G(e, z, w)$, then $x = z$ or $x = w$.
3. Edges link: $e \in E(G)$ if and only if $\mathrm{L}_G(e, x, y)$ for some $x, y \in \alpha$.
4. Ends are vertices: if $\mathrm{L}_G(e, x, y)$, then $x \in V(G)$.

The vertex $x$ is *incident* to $e$, written $\mathrm{I}_G(e, x)$, when $\mathrm{L}_G(e, x, y)$ for some $y$. The edge $e$ is a *loop* at $x$ when $\mathrm{L}_G(e, x, x)$. Two vertices $x$ and $y$ are *adjacent* when $\mathrm{L}_G(e, x, y)$ for some $e$.

::: mathlib
`Graph` · `Mathlib.Combinatorics.Graph.Basic`

`structure Graph (α β : Type*)` has the fields `vertexSet`, `edgeSet` and `IsLink`, and the four axioms `isLink_symm`, `eq_or_eq_of_isLink_of_isLink`, `edge_mem_iff_exists_isLink` and `left_mem_of_isLink`. The notation is `V(G)` and `E(G)`, and the derived relations are `Graph.Inc`, `Graph.IsLoopAt` and `Graph.Adj`.

<?decl Graph?>
:::

Axiom 4 is stated only for the left end. With axiom 1, it gives the same for the right end: from $\mathrm{L}_G(e, x, y)$, symmetry gives $\mathrm{L}_G(e, y, x)$, and axiom 4 gives $y \in V(G)$. Axiom 3 makes $E(G)$ a consequence of the relation, so the edge set holds no new data. It is a field because the set is used often.

**Definition (Degree).** Let $G$ be a graph with $V(G)$ and $E(G)$ finite. For a vertex $x$, the *degree* $d_G(x)$ is the number of edges $e$ with $\mathrm{I}_G(e, x)$ that are not loops at $x$, plus twice the number of loops at $x$.

The factor $2$ counts each loop once for each of its two ends. With this convention, a loop adds $2$ to the degree, as in the drawing of a loop as a curve that leaves and returns to $x$.

**Definition (Loopless and simple graphs).** A graph $G$ is *loopless* if no edge of $G$ is a loop. It is *simple* if it is loopless and two edges with the same ends are equal.

These are the classes `Graph.Loopless` and `Graph.Simple`. A simple graph in this sense is a simple graph of Chapter 1 with names for its edges. Both classes pass to subgraphs.

**Definition (The simple graph of a graph).** For a graph $G$, the *simple graph of $G$* has the vertex set $V(G)$, and two vertices $u \ne v$ are adjacent in it when they are adjacent in $G$.

This is `Graph.toSimpleGraph`, a `SimpleGraph` on the subtype `V(G)`. It forgets the names of the edges, the loops and the multiplicity of parallel edges.

**Definition (Digraph).** A *digraph* on a type $V$ is a relation $A$ on $V$. When $A(v, w)$ holds, there is an *arrow* from $v$ to $w$.

This is the structure `Digraph`, with the one field `Digraph.Adj`. A digraph can have a loop $A(v, v)$. It cannot have two parallel arrows, and its arrows have no names. The relation need not be symmetric, and this is the difference with a simple graph.

**Definition (Forgetting the orientation).** Let $A$ be a digraph on $V$. The *inclusive graph* of $A$ is the simple graph on $V$ in which $v \ne w$ are adjacent when $A(v, w)$ or $A(w, v)$. The *strict graph* of $A$ is the simple graph in which $v \ne w$ are adjacent when $A(v, w)$ and $A(w, v)$.

These are `Digraph.toSimpleGraphInclusive`, defined with `SimpleGraph.fromRel`, and `Digraph.toSimpleGraphStrict`. Both maps drop the loops of the digraph.

**Definition (Hypergraph).** A *hypergraph* $H$ on a type $\alpha$ is a set $V(H) \subseteq \alpha$ of vertices and a set $E(H)$ of subsets of $V(H)$, the edges.

This is the structure `Hypergraph`. An edge is a set, so a hypergraph has no parallel edges. An edge with one element is a loop, and an edge can have any number of elements.

### Theorems and proofs

**Theorem (The ends of an edge).** Let $e \in E(G)$. There are $x, y \in V(G)$ with $\mathrm{L}_G(e, x, y)$, and then for all $x', y'$,
$$\mathrm{L}_G(e, x', y') \iff \{x', y'\} = \{x, y\},$$
as unordered pairs.

*Proof.* Axiom 3 gives $x, y$ with $\mathrm{L}_G(e, x, y)$, and axioms 4 and 1 put $x$ and $y$ in $V(G)$. If $\{x', y'\} = \{x, y\}$, then $(x', y')$ is $(x, y)$ or $(y, x)$, and in both cases $\mathrm{L}_G(e, x', y')$ holds, by axiom 1 in the second case.

Conversely, let $\mathrm{L}_G(e, x', y')$. Axiom 2, applied to the links $(x', y')$ and $(x, y)$, gives $x' \in \{x, y\}$. Applied to $(y', x')$, from symmetry, and $(x, y)$, it gives $y' \in \{x, y\}$. Applied to $(x, y)$ and $(x', y')$, it gives $x \in \{x', y'\}$, and applied to $(y, x)$ and $(x', y')$ it gives $y \in \{x', y'\}$. So the sets $\{x', y'\}$ and $\{x, y\}$ are equal. Two pairs with the same set of elements are equal as unordered pairs: if $x = y$, both pairs are $\{x, x\}$, and if $x \ne y$, then $x' \ne y'$, and $(x', y')$ is $(x, y)$ or $(y, x)$. $\square$

This is `Graph.IsLink.isLink_iff_sym2_eq`, with `s(x, y)` for the unordered pair in `Sym2 α`. So each edge $e \in E(G)$ has a well-defined pair of ends, and $e$ is a loop exactly when the pair is $\{x, x\}$.

**Theorem (Links from incidences).** For all $e$, $x$ and $y$,
$$\mathrm{L}_G(e, x, y) \iff \mathrm{I}_G(e, x) \text{ and } \mathrm{I}_G(e, y) \text{ and every } z \text{ with } \mathrm{I}_G(e, z) \text{ is } x \text{ or } y.$$
So two graphs with the same vertex sets and the same incidence relations are equal.

*Proof.* Let $\mathrm{L}_G(e, x, y)$. Then $\mathrm{I}_G(e, x)$, and by symmetry $\mathrm{I}_G(e, y)$. If $\mathrm{I}_G(e, z)$, then $\mathrm{L}_G(e, z, w)$ for some $w$, and axiom 2, applied to $(z, w)$ and $(x, y)$, gives $z = x$ or $z = y$.

Conversely, let the three conditions hold. From $\mathrm{I}_G(e, x)$ there is $w$ with $\mathrm{L}_G(e, x, w)$. By symmetry $\mathrm{I}_G(e, w)$, so $w = x$ or $w = y$. If $w = y$, the proof is done. Let $w = x$, so $e$ is a loop at $x$. From $\mathrm{I}_G(e, y)$ there is $u$ with $\mathrm{L}_G(e, y, u)$. By the theorem on the ends, $\{y, u\} = \{x, x\}$, so $y = x$, and $\mathrm{L}_G(e, x, y)$ is $\mathrm{L}_G(e, x, x)$, which holds.

For the second statement, let $G_1$ and $G_2$ have the same vertex sets and the same incidence relations. The first statement expresses $\mathrm{L}_{G_i}$ by $\mathrm{I}_{G_i}$ alone, so $\mathrm{L}_{G_1} = \mathrm{L}_{G_2}$. By axiom 3, $E(G_1) = E(G_2)$. So all the data of the two graphs agree. $\square$

The first statement is `Graph.isLink_iff_inc`, and the second is `Graph.ext_inc`. The plain extensionality `Graph.ext` asks for the same vertex sets and the same links.

**Theorem (Handshake lemma).** Let $G$ be a graph with $V(G)$ and $E(G)$ finite. Then
$$\sum_{x \in V(G)} d_G(x) = 2\,|E(G)|.$$
In particular, the number of vertices of odd degree is even.

*Proof.* For $e \in E(G)$ and $x \in V(G)$, let $w(e, x) = 2$ if $e$ is a loop at $x$, $w(e, x) = 1$ if $\mathrm{I}_G(e, x)$ and $e$ is not a loop at $x$, and $w(e, x) = 0$ otherwise. By the definition of the degree, $d_G(x) = \sum_{e \in E(G)} w(e, x)$. Exchange the two finite sums:
$$\sum_{x \in V(G)} d_G(x) = \sum_{e \in E(G)} \sum_{x \in V(G)} w(e, x).$$
Fix $e \in E(G)$, with ends $\{x, y\}$ by the theorem on the ends. The vertices incident to $e$ are $x$ and $y$, by the theorem on links. If $x = y$, then $e$ is a loop at $x$, and the inner sum is $w(e, x) = 2$. If $x \ne y$, then $e$ is not a loop at $x$: a link $\mathrm{L}_G(e, x, x)$ would give $\{x, x\} = \{x, y\}$. In the same way $e$ is not a loop at $y$, and the inner sum is $w(e, x) + w(e, y) = 1 + 1 = 2$. So each edge contributes $2$, and the sum is $2|E(G)|$.

The sum of the degrees is even. The vertices of even degree contribute an even number, so the sum of the odd degrees is even, and a sum of odd numbers is even only when the number of its terms is even. $\square$

**Proposition (The two graphs of a digraph).** Let $A$ be a digraph. The strict graph of $A$ is a subgraph of the inclusive graph of $A$. If $A$ is symmetric, the two graphs are equal.

*Proof.* If $v \ne w$ and both $A(v, w)$ and $A(w, v)$ hold, then one of them holds. If $A$ is symmetric, then $A(v, w)$ or $A(w, v)$ implies both, so the two adjacency relations are equal. $\square$

The first statement is `Digraph.toSimpleGraphStrict_subgraph_toSimpleGraphInclusive`. Both maps are monotone, by `Digraph.toSimpleGraphInclusive_mono` and `Digraph.toSimpleGraphStrict_mono`.

**Proposition (A graph as a hypergraph).** Let $G$ be a graph. The sets of ends of the edges of $G$ are the edges of a hypergraph on $V(G)$. If $G$ is simple, the map from the edges of $G$ to the edges of this hypergraph is a bijection.

*Proof.* By the theorem on the ends, each edge $e$ has a pair of ends $\{x, y\} \subseteq V(G)$, so the sets of ends are subsets of $V(G)$. The map $e \mapsto \{x, y\}$ is onto by definition. If $G$ is simple, two edges with the same set of ends link the same pair, so they are equal. $\square$

### Examples

**Example (The bouquet and the banana).** Let $v \in \alpha$ and $E \subseteq \beta$. The *bouquet* has $V = \{v\}$, edge set $E$, and $\mathrm{L}(e, x, y)$ exactly when $e \in E$ and $x = y = v$. Each edge is a loop at $v$, and $d(v) = 2|E|$ for finite $E$, as the handshake lemma says. For $u, v \in \alpha$, the *banana* has $V = \{u, v\}$, edge set $E$, and $\mathrm{L}(e, x, y)$ exactly when $e \in E$ and $\{x, y\} = \{u, v\}$. For $u \ne v$ the edges are $|E|$ parallel edges, with $d(u) = d(v) = |E|$. For $u = v$ the banana is the bouquet. With $E = \emptyset$, both are graphs with no edges, the case `Graph.noEdge`.

**Example (A simple graph as a graph).** Let $H$ be a simple graph on $\alpha$. The graph with $V = \alpha$, edges in $\beta = \mathrm{Sym}^2(\alpha)$, and $\mathrm{L}(e, x, y)$ exactly when $e = \{x, y\}$ and $e$ is an edge of $H$, satisfies the four axioms. Axiom 2 holds because $\{x, y\} = \{z, w\}$ gives $x \in \{z, w\}$. It has no loops, since $H$ is irreflexive, and no parallel edges, since an edge is its own pair of ends. For the triangle on $\{1, 2, 3\}$, each vertex has degree $2$, and $2 + 2 + 2 = 2 \cdot 3$.

**Example (The bridges of Königsberg).** Let $V = \{A, B, C, D\}$, where $A$ is the island, and let $E = \{1, \ldots, 7\}$. Edges $1, 2$ link $A$ to $B$, edges $3, 4$ link $A$ to $C$, and edges $5$, $6$, $7$ link $D$ to $A$, $B$ and $C$. The degrees are $d(A) = 5$ and $d(B) = d(C) = d(D) = 3$. Their sum is $14 = 2 \cdot 7$. All four degrees are odd. A walk that uses each edge once enters and leaves each vertex other than its two ends the same number of times. So such a walk exists only when at most two vertices have odd degree, and here no such walk exists. This graph has parallel edges, so it is not a simple graph.

**Example (A graph with a loop).** Let $V = \{x, y\}$ and $E = \{a, b\}$, with $a$ a loop at $x$ and $b$ linking $x$ to $y$. Then $d(x) = 2 + 1 = 3$ and $d(y) = 1$, with sum $4 = 2 \cdot 2$. The vertices of odd degree are $x$ and $y$, two of them.

**Example (A digraph and its two graphs).** On $V = \{1, 2, 3\}$, let the arrows be $1 \to 2$, $2 \to 1$, $2 \to 3$ and $3 \to 3$. The inclusive graph has the edges $\{1, 2\}$ and $\{2, 3\}$. The strict graph has only the edge $\{1, 2\}$, since there is no arrow $3 \to 2$. The loop $3 \to 3$ is in neither graph.

**Example (The Fano plane as a hypergraph).** Let $V = \{1, \ldots, 7\}$ and let the edges be the seven sets $\{1, 2, 3\}$, $\{1, 4, 5\}$, $\{1, 6, 7\}$, $\{2, 4, 6\}$, $\{2, 5, 7\}$, $\{3, 4, 7\}$ and $\{3, 5, 6\}$. Each edge has three ends, so this is not a graph. Two edges meet in exactly one vertex, so the hypergraph is linear in the sense of `Hypergraph.IsLinear`.

**Counterexample (An edge with three ends).** Let $V = \{x, y, z\}$ and let $e$ link $x$ to $y$ and $x$ to $z$, with the symmetric links, where $y \ne z$ and both differ from $x$. Axiom 2 fails for the links $(y, x)$ and $(z, x)$: $y \ne z$ and $y \ne x$. So this is not a graph. A structure where an edge can have more than two ends is a hypergraph, Section 2 of this chapter.

### The library around it

The module `Mathlib.Combinatorics.Graph.Basic` defines `Graph`, the derived relations `Graph.Inc`, `Graph.IsLoopAt`, `Graph.IsNonloopAt` and `Graph.Adj`, and the sets `Graph.incidenceSet` and `Graph.loopSet`. It proves `Graph.IsLink.isLink_iff_sym2_eq`, `Graph.isLink_iff_inc`, `Graph.ext` and `Graph.ext_inc`, and it defines the small graphs `Graph.noEdge`, `Graph.banana` and `Graph.bouquet`. By `Graph.bouquet_empty`, the bouquet with no edges is `Graph.noEdge {v} β`.

The module `Mathlib.Combinatorics.Graph.Simple` connects the type to `SimpleGraph`. `Graph.ofSimpleGraph` is the construction of the second example, with edges in `Sym2 α`, and `Graph.ofSimpleGraph_isLink` states its links. `Graph.toSimpleGraph` forgets the edges and the loops and gives a simple graph on `V(G)`. The classes `Graph.Loopless` and `Graph.Simple` describe the graphs with no loops and with no loops and no parallel edges. At the commit of this handbook the library has no degree function for `Graph`, so the handshake lemma above is a statement on paper. For simple graphs it is `SimpleGraph.sum_degrees_eq_twice_card_edges` of Chapter 1.

- `Graph.Loopless`: the class with the field `not_isLoopAt`; it passes to subgraphs by `Graph.Loopless.anti`.
- `Graph.Simple`: the class that extends `Graph.Loopless` with `Graph.IsLink.eq`; it passes to subgraphs by `Graph.Simple.anti`.
- `Graph.toSimpleGraph`: the simple graph on `V(G)` with `u ≠ v ∧ G.Adj u v` as adjacency.
- `Digraph`: the structure with the field `Adj : V → V → Prop`; `Digraph.ext` compares two digraphs by their relations.
- `Digraph.toSimpleGraphInclusive`: the simple graph `SimpleGraph.fromRel G.Adj`.
- `Digraph.toSimpleGraphStrict`: the simple graph with `v ≠ w ∧ G.Adj v w ∧ G.Adj w v` as adjacency.
- `Hypergraph`: the structure with the fields `vertexSet`, `edgeSet` and the axiom that each edge is a subset of `vertexSet`.

### Exercises

1. (A) Show from the four axioms that if $\mathrm{L}_G(e, x, y)$, then $y \in V(G)$ and $e \in E(G)$.
2. (A) Write down the graph `Graph.banana u v E` for $u \ne v$ and $E = \{1, 2, 3\}$. List its links and compute the degrees.
3. (B) Show that the relation of the bouquet satisfies the four axioms of `Graph`, and that the bouquet of $v$ with edge set $E$ is equal to the banana of $v$, $v$ and $E$, by the extensionality for links.
4. (B) Let $G$ be finite with no loops, and let $\delta$ be the least degree. Show that $|E(G)| \ge \delta\,|V(G)|/2$.
5. (B) Give a graph on two vertices where `Graph.toSimpleGraph` loses information: two different graphs with the same vertex sets and edge types that give the same simple graph.
6. (C) Let $G$ be finite. Contract an edge $e$ that links $x \ne y$: remove $e$, replace $x$ and $y$ by a new vertex $v$, and let each other edge keep its ends, with $x$ and $y$ read as $v$. Show that the result satisfies the four axioms, that $d(v) = d(x) + d(y) - 2$, and that an edge parallel to $e$ becomes a loop at $v$.

7. (A) Find a digraph on $\{1, 2\}$ whose inclusive graph and strict graph differ, and a digraph with a loop whose two graphs are both empty.

### Notes and history

The problem of the bridges of Königsberg is a standard first example of graph theory, and the handshake lemma is the parity argument behind its solution. Texts such as Diestel, *Graph Theory*, and Bondy and Murty, *Graph Theory*, define multigraphs with an incidence function from edges to unordered pairs of vertices. The relation $\mathrm{L}_G$ of this section is the same data, given as a relation, so that subgraphs of a graph are terms of the same type.

### Reference

<?reference?>
