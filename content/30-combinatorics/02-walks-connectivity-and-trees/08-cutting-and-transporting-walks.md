---
title: Cutting and transporting walks
kind: theory
modules:
  - Mathlib.Combinatorics.SimpleGraph.Walk.Operations
  - Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
  - Mathlib.Combinatorics.SimpleGraph.Walk.Maps
  - Mathlib.Combinatorics.SimpleGraph.Paths
explains:
  E2: [SimpleGraph.Walk.copy, SimpleGraph.Walk.take, SimpleGraph.Walk.drop, SimpleGraph.Walk.tail, SimpleGraph.Walk.dropLast, SimpleGraph.Walk.takeUntil, SimpleGraph.Walk.dropUntil, SimpleGraph.Walk.rotate, SimpleGraph.Walk.map, SimpleGraph.Walk.mapLe, SimpleGraph.Walk.induce, SimpleGraph.Walk.toDeleteEdge, SimpleGraph.Walk.toDeleteEdges, SimpleGraph.Path.map]
  E1: auto
lower:
  SimpleGraph.Walk.copy: "the transport of a walk along equalities of its ends, which keeps its length, its support and its edges"
  SimpleGraph.Walk.take: "the prefix of a walk up to a position, one half of the decomposition SimpleGraph.Walk.append_take_drop_eq"
  SimpleGraph.Walk.drop: "the suffix of a walk from a position, one half of the decomposition SimpleGraph.Walk.append_take_drop_eq"
  SimpleGraph.Walk.tail: "the case of SimpleGraph.Walk.drop at the position one, which removes the first step"
  SimpleGraph.Walk.dropLast: "the case of SimpleGraph.Walk.take at the position before the end, which removes the last step"
  SimpleGraph.Walk.takeUntil: "the prefix of a walk up to the first visit of a vertex, one half of the decomposition SimpleGraph.Walk.take_spec"
  SimpleGraph.Walk.dropUntil: "the suffix of a walk from the first visit of a vertex, one half of the decomposition SimpleGraph.Walk.take_spec"
  SimpleGraph.Walk.rotate: "the closed walk with a new start, made of SimpleGraph.Walk.dropUntil followed by SimpleGraph.Walk.takeUntil"
  SimpleGraph.Walk.map: "the image of a walk under a graph homomorphism, defined by recursion on the walk"
  SimpleGraph.Walk.mapLe: "the case of SimpleGraph.Walk.map for the identity map from a graph to a larger graph"
  SimpleGraph.Walk.induce: "a walk read in the induced graph on a set that contains its support"
  SimpleGraph.Walk.toDeleteEdge: "the case of SimpleGraph.Walk.toDeleteEdges for a single edge"
  SimpleGraph.Walk.toDeleteEdges: "a walk read in SimpleGraph.deleteEdges for a set of edges that the walk does not use"
  SimpleGraph.Path.map: "the image of a path under an injective homomorphism, a path by SimpleGraph.Walk.IsPath.map"
families: []
requires: [V30.C01, V03.C03, V03.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Cutting and transporting walks

### Overview

Section 1 defines walks and the operations of reversal and append. Proofs about walks need more operations. A proof by induction on the length cuts a walk into a first part and a last part. A proof about a cycle often starts the cycle at a different vertex. A proof that compares two graphs reads a walk of one graph as a walk of the other. Section 4 lists the names of Mathlib for these operations. This section defines them on paper and proves the facts that make them useful: each cut gives two walks whose append is the original walk, a rotation of a cycle is a cycle, and an injective homomorphism sends paths to paths.

In Mathlib the two ends of a walk are part of its type: a walk from $u$ to $v$ has the type `G.Walk u v`. So an operation must also say where the new walk starts and ends. The first operation of this section exists only for this reason. It changes the ends of the type along two equalities and changes nothing else.

### Definitions

Let $G$ be a graph on $V$ and let $p$ be the walk $v_0, v_1, \ldots, v_n$ from $u = v_0$ to $v = v_n$. For a natural number $k$, write $v_k$ also for $k > n$, with the meaning $v_k = v_n$. So $v_k$ is the vertex of $p$ at the position $\min(k, n)$.

**Definition (Copy of a walk).** Let $u = u'$ and $v = v'$. The *copy* of $p$ along these equalities is the walk $v_0, \ldots, v_n$, read as a walk from $u'$ to $v'$.

On paper the copy is the same walk. In Lean the type `G.Walk u v` and the type `G.Walk u' v'` are different, and the copy is the map between them.

**Definition (Prefix and suffix at a position).** For $k \in \mathbb{N}$, the *prefix* $\mathrm{take}(p, k)$ is the walk $v_0, \ldots, v_{\min(k, n)}$ from $u$ to $v_k$. The *suffix* $\mathrm{drop}(p, k)$ is the walk $v_{\min(k, n)}, \ldots, v_n$ from $v_k$ to $v$. The *tail* of $p$ is $\mathrm{drop}(p, 1)$, which removes the first step, and the *initial part* of $p$ is $\mathrm{take}(p, n - 1)$, which removes the last step.

The tail starts at the second vertex $v_1$ of $p$, and the initial part ends at the penultimate vertex $v_{n-1}$. For the empty walk both are again the empty walk.

**Definition (Prefix and suffix at a vertex).** Let $x$ be a vertex of the support of $p$, and let $i$ be the least index with $v_i = x$. The prefix *until* $x$ is $v_0, \ldots, v_i$, a walk from $u$ to $x$. The suffix *from* $x$ is $v_i, \ldots, v_n$, a walk from $x$ to $v$.

The index $i$ depends on a test of equality of vertices, so Mathlib asks for decidable equality on $V$ here. The two cuts differ: a cut at a position can stop at the second or a later visit of a vertex, and a cut at a vertex always stops at the first visit.

**Definition (Rotation of a closed walk).** Let $c$ be a closed walk at $v$ and $x$ a vertex of its support. The *rotation* of $c$ at $x$ is the suffix of $c$ from $x$ followed by the prefix of $c$ until $x$. It is a closed walk at $x$.

**Definition (Image of a walk).** Let $f : G \to G'$ be a homomorphism. The *image* $f(p)$ is the walk $f(v_0), f(v_1), \ldots, f(v_n)$ of $G'$ from $f(u)$ to $f(v)$. It is a walk since $v_{i-1} \sim v_i$ gives $f(v_{i-1}) \sim f(v_i)$. For $G \le G'$, the image along the identity map is the *same walk* in the larger graph $G'$.

**Definition (A walk in a smaller graph).** Let $s \subseteq V$ contain each vertex of $p$. Then $p$ is also a walk in the induced graph $G[s]$, from $u$ to $v$ read as elements of $s$. Let $S$ be a set of edges, none of which is an edge of $p$. Then $p$ is also a walk in the graph $G \setminus S$ obtained by the deletion of the edges in $S$. The case $S = \{e\}$ is the deletion of one edge.

**Definition (Image of a path).** Let $f : G \to G'$ be an injective homomorphism and $p$ a path. The *image* of the path $p$ is the walk $f(p)$, as a path of $G'$ from $f(u)$ to $f(v)$. The proposition on images below proves that it is a path.

### Theorems and proofs

Write $\mathrm{until}(p, x)$ and $\mathrm{from}(p, x)$ for the prefix until $x$ and the suffix from $x$, and $\mathrm{rot}(c, x)$ for the rotation. Write $|p|$ for the length of $p$.

**Proposition (Copies).** A copy of $p$ has the same length, the same support and the same edges as $p$. The copy of $p$ along $u = u$ and $v = v$ is $p$.

*Proof.* The copy has the same sequence of vertices $v_0, \ldots, v_n$, and the length, the support and the edges are functions of this sequence. $\square$

So a fact about the length, the support or the edges of a walk passes to its copies without work. In Lean the lemmas `SimpleGraph.Walk.length_copy`, `SimpleGraph.Walk.support_copy` and `SimpleGraph.Walk.edges_copy` do this with `simp`.

**Proposition (Cuts at a position).** For each $k$, the append $\mathrm{take}(p, k) \cdot \mathrm{drop}(p, k)$ is $p$. The lengths are $|\mathrm{take}(p, k)| = \min(k, n)$ and $|\mathrm{drop}(p, k)| = n - k$, with the subtraction cut at $0$. The tail and the initial part have the length $n - 1$. If $n \ge 1$, then $p$ is the step from $v_0$ to $v_1$ followed by the tail, and $p$ is the initial part followed by the step from $v_{n-1}$ to $v_n$.

*Proof.* Let $m = \min(k, n)$. The prefix is $v_0, \ldots, v_m$ and the suffix is $v_m, \ldots, v_n$, so their append is $v_0, \ldots, v_n$. The prefix has $m$ steps and the suffix has $n - m$ steps, and $n - m = n - k$ with the cut subtraction. The tail is the case $k = 1$ and the initial part is the case $k = n - 1$. For $n \ge 1$, the case $k = 1$ of the first claim is the claim on the tail, since the prefix $\mathrm{take}(p, 1)$ is the step from $v_0$ to $v_1$. The claim on the initial part is the case $k = n - 1$ in the same way. $\square$

**Proposition (Cuts at a vertex).** Let $x$ be in the support of $p$. Then $\mathrm{until}(p, x) \cdot \mathrm{from}(p, x) = p$, and both parts have length at most $|p|$. The vertex $x$ occurs exactly once in the support of $\mathrm{until}(p, x)$, and each edge of $\mathrm{until}(p, x)$ is an edge of $p$. If $p$ is a path, then both parts are paths.

*Proof.* Let $i$ be the least index with $v_i = x$. The two parts are $v_0, \ldots, v_i$ and $v_i, \ldots, v_n$, so the append and the bounds on the length hold. The vertex $x$ occurs at the index $i$, and not before $i$ by the choice of $i$. The edges of $\mathrm{until}(p, x)$ are $s(v_{j-1}, v_j)$ for $j \le i$, and these are edges of $p$. A part of a sequence with no repetition has no repetition, so the parts of a path are paths. $\square$

The proof of the theorem on walks and paths in Section 1 removes the part of $p$ between two visits $v_i = v_j$ with $i < j$. With the cuts at a position, the new walk is $\mathrm{take}(p, i) \cdot \mathrm{drop}(p, j)$, where the prefix is first copied along $v_i = v_j$ so that the two ends match. The construction `SimpleGraph.Walk.bypass` of Mathlib uses the cut at a vertex instead. For a walk that starts with a step from $u$, it first shortens the rest of the walk, and if the result visits $u$, it keeps only the suffix from $u$.

**Proposition (Rotations).** Let $c$ be a closed walk at $v$ and $x$ in its support. The list of the edges of $\mathrm{rot}(c, x)$ is a rotation of the list of the edges of $c$, and the same holds for the supports without their first vertex. So $\mathrm{rot}(c, x)$ has the length of $c$, and it is a cycle if and only if $c$ is a cycle.

*Proof.* Write $c = a \cdot b$ with $a = \mathrm{until}(c, x)$ and $b = \mathrm{from}(c, x)$. Then the edges of $c$ are the edges of $a$ followed by the edges of $b$, and the edges of $\mathrm{rot}(c, x) = b \cdot a$ are the edges of $b$ followed by the edges of $a$. This is a rotation of the list. The argument for the supports without the first vertex is the same, since the append of walks appends these lists. A rotation of a list keeps its length and keeps the property that it has no repetition. A cycle is a closed walk of positive length whose edges have no repetition and whose support without the first vertex has no repetition. All three conditions are kept by the rotation, and also by the inverse rotation. $\square$

So a proof about a cycle can always assume that the cycle starts at a given vertex of it. The proof of the theorem on bridges and cycles in Section 3 starts its cycle at an end of the edge.

**Proposition (Images of walks).** Let $f : G \to G'$ be a homomorphism. Then $|f(p)| = |p|$, the support of $f(p)$ is the list $f(v_0), \ldots, f(v_n)$, and the edges of $f(p)$ are the images $s(f(v_{i-1}), f(v_i))$ of the edges of $p$. The image of an append is the append of the images, and the image of a reverse is the reverse of the image. If $f$ is injective and $p$ is a path, then $f(p)$ is a path. Conversely, if $f(p)$ is a path, then $p$ is a path, for each $f$.

*Proof.* The first claims hold since $f(p)$ is the sequence $f(v_0), \ldots, f(v_n)$. If $f$ is injective and $v_0, \ldots, v_n$ has no repetition, then $f(v_0), \ldots, f(v_n)$ has no repetition. If $v_i = v_j$ for some $i < j$, then $f(v_i) = f(v_j)$, so a repetition in $p$ gives a repetition in $f(p)$. $\square$

The converse needs no injectivity, but the forward claim does: the example on the parity map below shows this. For $G \le G'$ the identity map is injective, so a path of $G$ is a path of $G'$, with the same support and the same edges.

**Proposition (Walks in a smaller graph).** Let $s$ contain the support of $p$. The walk $p$ in $G[s]$ has the length of $p$. Let $S$ be a set of edges that $p$ does not use. Then the walk $p$ in $G \setminus S$, read again in $G$ by the inclusion $G \setminus S \le G$, is $p$.

*Proof.* In both cases the sequence of vertices does not change, so the length and the walk do not change. $\square$

The deletion of edges is the tool of the proof of the spanning tree theorem in Section 3: a walk that does not use an edge $e$ is a walk of $G \setminus \{e\}$, so it shows that the ends of $e$ are still joined.

### Examples

**Example (Cuts of a walk in a tree).** Let $T$ be the tree on $\{0, 1, 2, 3, 4\}$ with the edges $s(0, 1)$, $s(1, 2)$, $s(2, 3)$ and $s(2, 4)$, and let $p$ be the walk $0, 1, 2, 3, 2, 4$ of length $5$. Then $\mathrm{take}(p, 2) = 0, 1, 2$ and $\mathrm{drop}(p, 2) = 2, 3, 2, 4$. The prefix $\mathrm{take}(p, 4) = 0, 1, 2, 3, 2$ stops at the second visit of $2$, but $\mathrm{until}(p, 2) = 0, 1, 2$ stops at the first visit, and $\mathrm{from}(p, 2) = 2, 3, 2, 4$. The tail is $1, 2, 3, 2, 4$ and the initial part is $0, 1, 2, 3, 2$. For $k = 9 > 5$, $\mathrm{take}(p, 9) = p$, and $\mathrm{drop}(p, 9)$ is the empty walk at $4$. The path inside $p$ is $0, 1, 2, 4$: remove the part $2, 3, 2$ between the two visits of $2$.

**Example (A rotation of the pentagon).** Let $c$ be the cycle $0, 1, 2, 3, 4, 0$ of the cycle graph on $\mathbb{Z}/5$. Then $\mathrm{until}(c, 3) = 0, 1, 2, 3$ and $\mathrm{from}(c, 3) = 3, 4, 0$, so $\mathrm{rot}(c, 3) = 3, 4, 0, 1, 2, 3$. The edges of $c$ are $s(0,1), s(1,2), s(2,3), s(3,4), s(4,0)$, and the edges of the rotation are $s(3,4), s(4,0), s(0,1), s(1,2), s(2,3)$, the same list rotated by three places. The rotation is again a cycle.

**Example (The parity map does not keep paths).** Let $f$ be the homomorphism from the cycle $C_4$ on $\mathbb{Z}/4$ to $K_2$ on $\{0, 1\}$ that sends $i$ to its parity, as in Chapter 1, Section 5. The path $0, 1, 2$ of $C_4$ has the image $0, 1, 0$, which is not a path. The cycle $0, 1, 2, 3, 0$ has the image $0, 1, 0, 1, 0$. This closed walk uses the edge $s(0, 1)$ four times, so it is not even a trail. So the proposition on images needs the injectivity of $f$ for paths.

**Example (A walk that avoids an edge).** In $C_4$, the walk $0, 1, 2, 3$ does not use the edge $e = s(3, 0)$. So it is also a walk of $C_4 \setminus \{e\}$, which is the path $0 \sim 1 \sim 2 \sim 3$. The ends of $e$ are joined in $C_4 \setminus \{e\}$, so $e$ is not a bridge, as the theorem on bridges and cycles of Section 3 predicts.

### The library around it

- `SimpleGraph.Walk.copy`: `p.copy hu hv : G.Walk u' v'` for `hu : u = u'` and `hv : v = v'`, with `SimpleGraph.Walk.copy_rfl_rfl`, `SimpleGraph.Walk.length_copy`, `SimpleGraph.Walk.support_copy` and `SimpleGraph.Walk.edges_copy`.
- `SimpleGraph.Walk.take`: `p.take n : G.Walk u (p.getVert n)`, with `SimpleGraph.Walk.take_length` (the value `min n p.length`) and `SimpleGraph.Walk.take_getVert`.
- `SimpleGraph.Walk.drop`: `p.drop n : G.Walk (p.getVert n) v`, with `SimpleGraph.Walk.drop_length`, `SimpleGraph.Walk.drop_getVert` and the decomposition `SimpleGraph.Walk.append_take_drop_eq`.
- `SimpleGraph.Walk.tail`: `p.tail : G.Walk p.snd v` is `p.drop 1`, with `SimpleGraph.Walk.length_tail` and `SimpleGraph.Walk.cons_tail_eq` for a walk that is not `SimpleGraph.Walk.Nil`.
- `SimpleGraph.Walk.dropLast`: `p.dropLast : G.Walk u p.penultimate` is `p.take (p.length - 1)`, with `SimpleGraph.Walk.length_dropLast` and `SimpleGraph.Walk.concat_dropLast`.
- `SimpleGraph.Walk.takeUntil`: `p.takeUntil x h : G.Walk v x` for `h : x ∈ p.support` and `[DecidableEq V]`, with `SimpleGraph.Walk.length_takeUntil_le_length`, `SimpleGraph.Walk.count_support_takeUntil_eq_one`, `SimpleGraph.Walk.edges_takeUntil_subset_edges` and `SimpleGraph.Walk.IsPath.takeUntil`.
- `SimpleGraph.Walk.dropUntil`: `p.dropUntil x h : G.Walk x w`, with `SimpleGraph.Walk.take_spec` for the decomposition, `SimpleGraph.Walk.length_dropUntil_le_length` and `SimpleGraph.Walk.IsPath.dropUntil`.
- `SimpleGraph.Walk.rotate`: `c.rotate x h : G.Walk x x` is `(c.dropUntil x h).append (c.takeUntil x h)`. `SimpleGraph.Walk.rotate_edges` and `SimpleGraph.Walk.support_rotate` state the rotations of lists with `~r`, and `SimpleGraph.Walk.IsCycle.rotate` and `SimpleGraph.Walk.isCycle_rotate` keep cycles.
- `SimpleGraph.Walk.map`: `p.map f : G'.Walk (f u) (f v)` for `f : G →g G'`, with `SimpleGraph.Walk.length_map`, `SimpleGraph.Walk.support_map`, `SimpleGraph.Walk.edges_map`, `SimpleGraph.Walk.map_append`, `SimpleGraph.Walk.reverse_map`, `SimpleGraph.Walk.map_id` and `SimpleGraph.Walk.map_map`. Paths go forward by `SimpleGraph.Walk.IsPath.map` and back by `SimpleGraph.Walk.IsPath.of_map`.
- `SimpleGraph.Walk.mapLe`: `p.mapLe h : G'.Walk u v` for `h : G ≤ G'`, with `SimpleGraph.Walk.length_mapLe`, `SimpleGraph.Walk.support_mapLe_eq_support`, `SimpleGraph.Walk.edges_mapLe_eq_edges`, `SimpleGraph.Walk.isPath_mapLe` and `SimpleGraph.Walk.IsCycle.mapLe`. The lemma `SimpleGraph.Walk.transfer_eq_mapLe` relates it to the transfer of Section 4.
- `SimpleGraph.Walk.induce`: `p.induce s hp` is a walk of `G.induce s` for `hp : ∀ x ∈ p.support, x ∈ s`, with `SimpleGraph.Walk.length_induce`.
- `SimpleGraph.Walk.toDeleteEdges`: `p.toDeleteEdges s hp : (G.deleteEdges s).Walk v w` for `hp : ∀ e ∈ p.edges, e ∉ s`, with `SimpleGraph.Walk.mapLe_toDeleteEdges_eq` and `SimpleGraph.Walk.toDeleteEdges_copy`.
- `SimpleGraph.Walk.toDeleteEdge`: `p.toDeleteEdge e hp` is the case `s = {e}`, for `hp : e ∉ p.edges`.
- `SimpleGraph.Path.map`: `SimpleGraph.Path.map f hinj p : G'.Path (f u) (f v)` for an injective `f : G →g G'`, and `SimpleGraph.Path.map_injective` says that it is injective.

### Exercises

1. (A) For the walk $p$ of the example on cuts in a tree, compute $\mathrm{take}(p, 3)$, $\mathrm{drop}(p, 3)$, $\mathrm{until}(p, 3)$ and $\mathrm{from}(p, 4)$, and check that each pair of matching parts has the append $p$.
2. (A) Show that $\mathrm{take}(p, n) = p$ and $\mathrm{drop}(p, 0) = p$, as walks with the same sequence of vertices, and that $\mathrm{drop}(p, k)$ is an empty walk for $k \ge n$.
3. (A) Show that the tail of the reverse of $p$ is the reverse of the initial part of $p$, up to a copy.
4. (B) Let $c$ be a cycle of length $n$. Show that the rotations of $c$ at its $n$ different vertices are $n$ different closed walks, and that these walks and their reverses are $2n$ different cycles with the same set of edges.
5. (B) Let $f : G \to G'$ be a homomorphism and $p$ a trail of $G$. Show that $f(p)$ is a trail when $f$ is injective. Give a homomorphism and a trail for which $f(p)$ is not a trail.
6. (C) Prove the theorem on walks and paths of Section 1 by induction on the length of the walk, with the cut at a vertex: for a walk that starts with a step from $u$, shorten the rest of the walk first, and keep only the suffix from $u$ if the result visits $u$. Show that the result is a path whose support and edges are among those of the walk.

### Notes and history

On paper a walk is a sequence of vertices, and the operations of this section are operations on sequences that need no name. In Mathlib a walk carries its two ends in its type, so each operation must give the ends of its result, and an equality of vertices becomes a copy of a walk. The cuts at a position and at a vertex, the rotations and the maps are in the modules `Mathlib.Combinatorics.SimpleGraph.Walk.Operations`, `Mathlib.Combinatorics.SimpleGraph.Walk.Decomp` and `Mathlib.Combinatorics.SimpleGraph.Walk.Maps`, and the facts on paths and cycles are in `Mathlib.Combinatorics.SimpleGraph.Paths`.

### Reference

<?reference?>
