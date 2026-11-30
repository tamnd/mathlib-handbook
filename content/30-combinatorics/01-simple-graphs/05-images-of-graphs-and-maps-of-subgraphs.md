---
title: Images of graphs and maps of subgraphs
kind: theory
modules:
  - Mathlib.Combinatorics.SimpleGraph.Maps
  - Mathlib.Combinatorics.SimpleGraph.Subgraph
  - Mathlib.Combinatorics.SimpleGraph.UnitDistance.Basic
explains:
  E2: [SimpleGraph.Hom.map, SimpleGraph.Embedding.map, SimpleGraph.Iso.map, SimpleGraph.spanningCoe, SimpleGraph.toSubgraph, SimpleGraph.Subgraph.neighborSet, SimpleGraph.Subgraph.incidenceSet, SimpleGraph.Subgraph.map, SimpleGraph.UnitDistEmbedding.copy, SimpleGraph.UnitDistEmbedding.embed, SimpleGraph.UnitDistEmbedding.iso]
  E1: auto
lower:
  SimpleGraph.Hom.map: "the map f read as a homomorphism from G onto SimpleGraph.map f G, under the condition that f does not join the two ends of an edge"
  SimpleGraph.Embedding.map: "an injective map f read as a graph embedding from G into its image SimpleGraph.map f G"
  SimpleGraph.Iso.map: "a bijection f read as an isomorphism from G to SimpleGraph.map f G, so the transport of a graph along a bijection"
  SimpleGraph.spanningCoe: "the image of a graph on a subtype under the inclusion of the subtype, a special case of SimpleGraph.map"
  SimpleGraph.toSubgraph: "the conversion of a graph H with H at most G into a spanning SimpleGraph.Subgraph of G"
  SimpleGraph.Subgraph.neighborSet: "the analogue for a SimpleGraph.Subgraph of SimpleGraph.neighborSet of Section 1"
  SimpleGraph.Subgraph.incidenceSet: "the analogue for a SimpleGraph.Subgraph of SimpleGraph.incidenceSet of Section 1"
  SimpleGraph.Subgraph.map: "the image of a SimpleGraph.Subgraph along a homomorphism, the left adjoint of SimpleGraph.Subgraph.comap"
  SimpleGraph.UnitDistEmbedding.copy: "the restriction of a unit-distance embedding along a SimpleGraph.Copy, a composition of two injective maps"
  SimpleGraph.UnitDistEmbedding.embed: "the case of SimpleGraph.UnitDistEmbedding.copy for a graph embedding, through SimpleGraph.Embedding.toCopy"
  SimpleGraph.UnitDistEmbedding.iso: "the case of SimpleGraph.UnitDistEmbedding.copy for the inverse of an isomorphism, through SimpleGraph.Iso.toCopy"
families: []
requires: [V03.C03, V04.C03, V04.C06, V13.C03]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Images of graphs and maps of subgraphs

### Overview

Section 2 of this chapter defines the image $f_* G$ of a graph $G$ on $V$ along a map $f : V \to W$. This section studies what the map $f$ itself does to the graph. When $f$ does not join the two ends of an edge, $f$ is a homomorphism from $G$ onto $f_* G$. When $f$ is injective, it is an embedding, and when $f$ is a bijection, it is an isomorphism. So a bijection moves a graph to a new vertex type without a change of structure. A special case is the inclusion of a subset $s \subseteq V$: a graph on $s$ becomes a graph on $V$ whose vertices outside $s$ have no edge.

The section then goes back to the subgraphs of Section 2. A graph $H$ with $H \le G$ is also a spanning subgraph of $G$. Each subgraph has its own neighbour sets and incidence sets, inside those of $G$. A homomorphism $f : G \to G'$ sends each subgraph of $G$ to a subgraph of $G'$, and this image is the left adjoint of the preimage.

The last part transports a unit-distance embedding of Section 3. If $G$ has an embedding in a metric space with each edge of length $1$, then each graph with a copy inside $G$ has such an embedding too. In particular this holds for each graph that embeds in $G$ and for each graph isomorphic to $G$.

### Definitions

Let $G$ be a graph on $V$ and let $f : V \to W$ be a map. Recall from Section 2 that $f_* G$ has $a \sim b$ when $a \neq b$ and there is an edge $u \sim v$ of $G$ with $f(u) = a$ and $f(v) = b$.

**Definition (The map onto the image).** Say that $f$ *separates the edges* of $G$ when $f(u) \neq f(v)$ for each edge $u \sim v$. Then the map $f$, read as a map from $G$ to $f_* G$, is the *homomorphism onto the image*. When $f$ is injective it is the *embedding onto the image*, and when $f$ is a bijection it is the *isomorphism onto the image*. The three objects have the same underlying map $f$. They differ in the claims that they carry about the edges.

An injective map separates the edges, since $u \sim v$ gives $u \neq v$. A map that is not injective can also separate the edges, for instance a proper colouring of $G$ read as a map to the set of colours. Chapter 3 studies such maps.

**Definition (Spanning coercion).** Let $s \subseteq V$, and let $H$ be a graph on $s$, that is on the subtype of the elements of $s$. Let $i : s \to V$ be the inclusion. The *spanning coercion* of $H$ is the graph $i_* H$ on $V$, with $u \sim v$ when $u \in s$, $v \in s$ and $u \sim v$ in $H$.

The vertices of $V \setminus s$ are isolated in $i_* H$. For $H = G[s]$, the graph $i_* H$ keeps the edges of $G$ with both ends in $s$ and deletes the other edges.

**Definition (A graph as a subgraph).** Let $H$ and $G$ be graphs on $V$ with $H \le G$. The subgraph of $G$ *given by* $H$ has the vertex set $V$ and the relation $\mathrm{Adj}_H$. It is a spanning subgraph of $G$, and its edges are the edges of $H$.

**Definition (Neighbours and edges at a vertex of a subgraph).** Let $G'$ be a subgraph of $G$ and $v \in V$. The *neighbour set* of $v$ in $G'$ is $N_{G'}(v) = \{w : \mathrm{Adj}_{G'}(v, w)\}$. The *incidence set* of $v$ in $G'$ is $I_{G'}(v) = \{e \in E(G') : v \in e\}$, the set of the edges of $G'$ at $v$.

These sets are defined for each $v \in V$, also for $v$ outside the vertex set of $G'$. For such a $v$ both sets are empty, since an edge of $G'$ has its ends in the vertex set.

**Definition (Image of a subgraph).** Let $f : G \to G'$ be a homomorphism and $H$ a subgraph of $G$ with the vertex set $X$. The *image* $f(H)$ is the subgraph of $G'$ with the vertex set $f(X)$ and with $a \sim b$ when there is an edge $u \sim v$ of $H$ with $f(u) = a$ and $f(v) = b$.

This relation has no loops: $u \sim v$ in $H$ gives $u \sim v$ in $G$, so $f(u) \sim f(v)$ in $G'$, and $G'$ has no loops. So the condition $a \neq b$ of $f_* G$ is not necessary here. The *preimage* of a subgraph $H'$ of $G'$ has the vertex set $f^{-1}(X')$ and the edges $u \sim v$ of $G$ with $f(u) \sim f(v)$ in $H'$.

**Definition (Transport of a unit-distance embedding).** Let $E$ be a metric space. Recall from Section 3 that a unit-distance embedding of $G$ in $E$ is an injective map $p : V \to E$ with $d(p(u), p(v)) = 1$ for each edge $u \sim v$. Let $H$ be a graph on $U$ and let $g : U \to V$ be a copy of $H$ in $G$, that is an injective homomorphism. The *transport* of $p$ along $g$ is the map $p \circ g : U \to E$.

### Theorems and proofs

**Proposition (Maps onto the image).** Let $f : V \to W$ separate the edges of $G$. Then $f$ is a homomorphism from $G$ to $f_* G$. If $f$ is injective, then $f$ is an embedding of $G$ into $f_* G$. If $f$ is a bijection, then $f$ is an isomorphism from $G$ to $f_* G$.

*Proof.* Let $u \sim v$ in $G$. Then $f(u) \neq f(v)$, and the edge $u \sim v$ itself shows $f(u) \sim f(v)$ in $f_* G$. So $f$ is a homomorphism. Let $f$ be injective and $f(u) \sim f(v)$ in $f_* G$. Then there is an edge $u' \sim v'$ of $G$ with $f(u') = f(u)$ and $f(v') = f(v)$, so $u' = u$ and $v' = v$, and $u \sim v$ in $G$. So $f$ also reflects the edges, and it is an embedding. A bijective embedding is an isomorphism, since its inverse map is a homomorphism by the same argument. $\square$

The first claim needs the condition on $f$. If $f(u) = f(v)$ for an edge $u \sim v$, then no graph on $W$ has the edge $f(u) \sim f(v)$, so $f$ is not a homomorphism to any graph on $W$.

**Corollary (Transport along a bijection).** Let $f : V \to W$ be a bijection. Then $f_* G$ is the unique graph on $W$ for which $f$ is an isomorphism from $G$.

*Proof.* By the proposition, $f$ is an isomorphism from $G$ to $f_* G$. If $f$ is also an isomorphism from $G$ to $H$, then for $a = f(u)$ and $b = f(v)$ the conditions $a \sim b$ in $H$, $u \sim v$ in $G$ and $a \sim b$ in $f_* G$ are equivalent, so $H = f_* G$. $\square$

So each graph on a finite set $V$ with $|V| = n$ is isomorphic to a graph on $\{0, \ldots, n - 1\}$: take a bijection $f : V \to \{0, \ldots, n - 1\}$ and the graph $f_* G$.

**Proposition (Spanning coercion).** Let $s \subseteq V$ and let $H$ be a graph on $s$. Then the inclusion $i : s \to V$ is an embedding of $H$ into $i_* H$, and each edge of $i_* H$ has both ends in $s$. For a graph $G$ on $V$, $i_* G[s] \le G$, and $i_* G[s] = G$ exactly when each vertex of $G$ with an edge lies in $s$.

*Proof.* The inclusion is injective, so the first claim is the proposition on maps onto the image. An edge $u \sim v$ of $i_* H$ comes from an edge of $H$, whose ends lie in $s$. An edge of $i_* G[s]$ is an edge of $G$ with both ends in $s$, so $i_* G[s] \le G$. If each vertex with an edge lies in $s$, then each edge of $G$ has both ends in $s$ and lies in $i_* G[s]$. Conversely, if $i_* G[s] = G$ and $v$ has an edge in $G$, then $v$ is an end of an edge of $i_* G[s]$, so $v \in s$. $\square$

**Proposition (A graph as a subgraph).** Let $H \le G$ be graphs on $V$ and let $K$ be the subgraph of $G$ given by $H$. Then $K$ is spanning, $N_{K}(v) = N_H(v)$ for each $v$, and $\deg_{K}(v) = \deg_H(v)$ when these sets are finite.

*Proof.* The vertex set of $K$ is $V$, so $K$ is spanning. The relation of $K$ is $\mathrm{Adj}_H$, so $w \in N_{K}(v)$ exactly when $v \sim w$ in $H$. The two neighbour sets are equal, so they have the same size. $\square$

So the spanning subgraphs of $G$ and the graphs $H \le G$ are the same objects in two forms. The form $H \le G$ is the right one for the order on graphs on $V$, and the subgraph form is the right one for the comparison with subgraphs that are not spanning.

**Proposition (Neighbours and edges in a subgraph).** Let $G'$ be a subgraph of $G$ with the vertex set $X$, and let $v \in V$. Then $N_{G'}(v) \subseteq N_G(v) \cap X$ and $I_{G'}(v) \subseteq I_G(v) \cap E(G')$. The map $w \mapsto s(v, w)$ is a bijection from $N_{G'}(v)$ onto $I_{G'}(v)$, so $|I_{G'}(v)| = \deg_{G'}(v)$ when $N_{G'}(v)$ is finite.

*Proof.* An edge $v \sim w$ of $G'$ is an edge of $G$, and its end $w$ lies in $X$. This gives the first inclusion. An edge of $G'$ at $v$ is an edge of $G$ at $v$ and an edge of $G'$, and this gives the second inclusion. The map $w \mapsto s(v, w)$ sends $N_{G'}(v)$ into $I_{G'}(v)$. It is injective, since $s(v, w)$ determines $w$ once $v$ is known. It is surjective, since an edge $e \in I_{G'}(v)$ has the form $s(v, w)$ with $v \sim w$ in $G'$. $\square$

For $v \in X$, the neighbour set $N_{G'}(v)$ is also the neighbour set of $v$ in the graph on $X$ that Section 2 builds from $G'$. Section 2 counts $\deg_{G'}(v)$ with these sets.

**Proposition (Image and preimage of subgraphs).** Let $f : G \to G'$ be a homomorphism. For each subgraph $H$ of $G$ and each subgraph $H'$ of $G'$, $f(H) \le H'$ if and only if $H \le f^{-1}(H')$. Also $\mathrm{id}(H) = H$ and $(g \circ f)(H) = g(f(H))$ for a second homomorphism $g : G' \to G''$, and $H_1 \le H_2$ gives $f(H_1) \le f(H_2)$.

*Proof.* Both conditions say two things: $f(x)$ lies in the vertex set of $H'$ for each vertex $x$ of $H$, and $f(u) \sim f(v)$ in $H'$ for each edge $u \sim v$ of $H$. For the second condition use that the preimage keeps the edges $u \sim v$ of $G$ with $f(u) \sim f(v)$ in $H'$, and that each edge of $H$ is an edge of $G$. The identity and the composition rules follow from the same rules for images of sets and of relations. Monotonicity follows from the adjunction, since $H_1 \le H_2 \le f^{-1}(f(H_2))$. $\square$

In the language of Volume 4, Chapter 6, the image and the preimage form a Galois connection. So the image keeps all joins: $f(H_1 \sqcup H_2) = f(H_1) \sqcup f(H_2)$.

**Proposition (Transport of unit-distance embeddings).** Let $p$ be a unit-distance embedding of $G$ in $E$, and let $g : U \to V$ be a copy of a graph $H$ in $G$. Then $p \circ g$ is a unit-distance embedding of $H$ in $E$. In particular this holds for an embedding $g$ of $H$ into $G$, and for the inverse $g = e^{-1}$ of an isomorphism $e : G \to H$.

*Proof.* The maps $g$ and $p$ are injective, so $p \circ g$ is injective. Let $u \sim v$ in $H$. Then $g(u) \sim g(v)$ in $G$, since $g$ is a homomorphism, so $d(p(g(u)), p(g(v))) = 1$. An embedding of graphs is an injective homomorphism, so it is a copy. The inverse of an isomorphism $e : G \to H$ is an isomorphism $H \to G$, so it is a copy of $H$ in $G$. $\square$

So the class of graphs with a unit-distance embedding in $E$ is closed under copies. If $H$ has no unit-distance embedding in $E$, then no graph $G$ that contains a copy of $H$ has one. Exercise 6 uses this to show that $K_4$ has no unit-distance embedding in the plane.

### Examples

**Example (A map that is not injective).** Let $C_4$ be the cycle on $\mathbb{Z}/4$ with $i \sim i \pm 1$, and let $f : \mathbb{Z}/4 \to \{0, 1\}$ send $i$ to its parity. The two ends of an edge have different parity, so $f$ separates the edges. The image $f_* C_4$ has the one edge $0 \sim 1$, so it is $K_2$, and $f$ is a homomorphism from $C_4$ onto $K_2$. It is not an embedding, since $f(0) = f(2)$.

**Example (A map that joins the ends of an edge).** Let $P$ be the path $0 \sim 1 \sim 2$, and let $f(0) = f(1) = a$ and $f(2) = b$. The edge $1 \sim 2$ gives $a \sim b$ in $f_* P$. The edge $0 \sim 1$ gives nothing, since $f(0) = f(1)$. So $f_* P$ is $K_2$, but $f$ does not separate the edges, and $f$ is not a homomorphism from $P$ to $f_* P$.

**Example (Relabelling the Petersen graph).** Let $P$ be the Petersen graph of Section 1 on the $2$-subsets of $\{1, 2, 3, 4, 5\}$, and let $f$ be a bijection from these ten subsets to $\{0, \ldots, 9\}$. Then $f_* P$ is a graph on $\{0, \ldots, 9\}$, and $f$ is an isomorphism from $P$ to $f_* P$.

**Example (Neighbours in a subgraph).** Let $G = K_4$ on $\{1, 2, 3, 4\}$, and let $G'$ have the vertex set $X = \{1, 2, 3\}$ and the two edges $1 \sim 2$ and $1 \sim 3$. Then $N_{G'}(1) = \{2, 3\}$ and $I_{G'}(1) = \{s(1, 2), s(1, 3)\}$. Also $N_{G'}(2) = \{1\}$, a proper subset of $N_G(2) \cap X = \{1, 3\}$. For the vertex $4 \notin X$, $N_{G'}(4)$ is empty, but $N_G(4) = \{1, 2, 3\}$.

**Example (Unit-distance embeddings of small graphs).** In $\mathbb{R}^2$, the three points $(0, 0)$, $(1, 0)$ and $(\frac{1}{2}, \frac{\sqrt{3}}{2})$ are at the distance $1$ from each other, so they give a unit-distance embedding of $K_3$. The path $0 \sim 1 \sim 2$ has a copy in $K_3$, so the proposition on transport gives a unit-distance embedding of the path with the same three points. In it the vertices $0$ and $2$ are not adjacent and are at the distance $1$. So a unit-distance embedding does not have to reflect the edges. The four corners of a unit square give a unit-distance embedding of $C_4$.

### The library around it

- `SimpleGraph.Hom.map`: `SimpleGraph.Hom.map f G h : G →g G.map f` for `h : ∀ {u v}, G.Adj u v → f u ≠ f v`, with `SimpleGraph.Hom.map_apply`.
- `SimpleGraph.Embedding.map`: `SimpleGraph.Embedding.map f G : G ↪g G.map f` for `f : V ↪ W`, with `SimpleGraph.Embedding.map_apply`. For an embedding, `SimpleGraph.map_adj` drops the condition `u ≠ v` of `SimpleGraph.map_adj'`.
- `SimpleGraph.Iso.map`: `SimpleGraph.Iso.map f G : G ≃g G.map f` for `f : V ≃ W`, with `SimpleGraph.Iso.map_apply`.
- `SimpleGraph.spanningCoe`: for `G : SimpleGraph s` with `s : Set V`, `G.spanningCoe : SimpleGraph V` is the image along the inclusion. `SimpleGraph.Embedding.spanningCoe` is the embedding of the proposition, and `SimpleGraph.spanningCoe_induce_eq_self` says that the spanning coercion of `G.induce s` is `G` exactly when `G.support ⊆ s`.
- `SimpleGraph.toSubgraph`: `H.toSubgraph h : G.Subgraph` for `h : H ≤ G`, with `SimpleGraph.toSubgraph_adj`, `SimpleGraph.toSubgraph.isSpanning` and `SimpleGraph.degree_toSubgraph`.
- `SimpleGraph.Subgraph.neighborSet`: `G'.neighborSet v` is `{w | G'.Adj v w}`, with `SimpleGraph.Subgraph.mem_neighborSet`, `SimpleGraph.Subgraph.neighborSet_subset`, `SimpleGraph.Subgraph.neighborSet_subset_verts` and the bijection `SimpleGraph.Subgraph.coeNeighborSetEquiv` with the neighbour set in `G'.coe`.
- `SimpleGraph.Subgraph.incidenceSet`: `G'.incidenceSet v` is `{e ∈ G'.edgeSet | v ∈ e}`, with `SimpleGraph.Subgraph.incidenceSet_subset_incidenceSet` and `SimpleGraph.Subgraph.incidenceSet_subset`.
- `SimpleGraph.Subgraph.map`: `SimpleGraph.Subgraph.map f H` for `f : G →g G'`, with `SimpleGraph.Subgraph.map_verts`, `SimpleGraph.Subgraph.map_adj` and `SimpleGraph.Subgraph.edgeSet_map`. The adjunction is `SimpleGraph.Subgraph.map_le_iff_le_comap` with `SimpleGraph.Subgraph.comap`, and the other rules are `SimpleGraph.Subgraph.map_id`, `SimpleGraph.Subgraph.map_comp`, `SimpleGraph.Subgraph.map_monotone` and `SimpleGraph.Subgraph.map_sup`. `SimpleGraph.Subgraph.IsInduced.map` says that an embedding sends induced subgraphs to induced subgraphs.
- `SimpleGraph.UnitDistEmbedding.copy`: `p.copy f : H.UnitDistEmbedding E` for `p : G.UnitDistEmbedding E` and `f : H.Copy G`. Its map is `f.toEmbedding.trans p.p`, built from `SimpleGraph.Copy.toEmbedding`.
- `SimpleGraph.UnitDistEmbedding.embed`: `p.embed f` for `f : H ↪g G`, defined as `p.copy f.toCopy` with `SimpleGraph.Embedding.toCopy`.
- `SimpleGraph.UnitDistEmbedding.iso`: `p.iso e` for `e : G ≃g H`, defined as `p.copy e.symm.toCopy` with `SimpleGraph.Iso.symm` and `SimpleGraph.Iso.toCopy`.

### Exercises

1. (A) Let $f : V \to W$ be a constant map and let $G$ have at least one edge. Show that $f$ does not separate the edges of $G$ and that $f_* G$ has no edge.
2. (A) Let $P$ be the Petersen graph and $s$ the set of the four $2$-subsets that contain $1$. Show that $P[s]$ has no edge, and describe $i_* P[s]$ and the vertices of $P$ outside its support.
3. (A) In the example on the neighbours in a subgraph, compute $N_{G'}(3)$, $I_{G'}(3)$ and $I_G(3) \cap E(G')$. Then find a subgraph $G'$ of $K_4$ and a vertex $v$ of $G'$ with $I_{G'}(v) \neq I_G(v) \cap E(G')$, or show that no such subgraph exists.
4. (B) Let $e : G \to G'$ be an embedding and $H$ an induced subgraph of $G$. Show that $e(H)$ is an induced subgraph of $G'$. Give a homomorphism $f$ and an induced subgraph $H$ for which $f(H)$ is not induced.
5. (B) Let $f : G \to G'$ be a homomorphism. Show that $f(H_1 \sqcap H_2) \le f(H_1) \sqcap f(H_2)$ for subgraphs $H_1$ and $H_2$ of $G$. Use the map of the example on a map that is not injective to give a case where the inequality is strict.
6. (B) Show that $K_4$ has no unit-distance embedding in $\mathbb{R}^2$. Hint: three points of the plane at the distance $1$ from each other form an equilateral triangle, and exactly one point of the plane has the same distance from its three corners. Then use the proposition on transport to show that $K_n$ has no unit-distance embedding in $\mathbb{R}^2$ for $n \ge 4$.
7. (C) Let $G$ be a finite graph on $V$ and $f : V \to W$ a map that separates the edges. Show that $|E(f_* G)| \le |E(G)|$, with equality exactly when no two edges of $G$ have the same image $s(f(u), f(v))$.

### Notes and history

The image of a graph along a map and the transport of a structure along a bijection are standard in the textbooks on graph homomorphisms, such as Hell and Nešetřil, *Graphs and Homomorphisms*. In Mathlib, a homomorphism, an embedding and an isomorphism onto the image are three different terms with the same underlying map. A proof picks the weakest one that it needs. The unit-distance graphs of the plane are the graphs with a unit-distance embedding in $\mathbb{R}^2$. The chromatic number of the plane is the least number of colours for the points of $\mathbb{R}^2$ such that two points at the distance $1$ always have different colours. Each finite unit-distance graph of the plane gives a lower bound for it, and the proposition on transport says that each graph with a copy in such a graph is again a unit-distance graph.

### Reference

<?reference?>
