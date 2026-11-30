---
title: The Turán density and the Erdős-Stone theorem
kind: theory
modules:
  - Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
  - Mathlib.Combinatorics.SimpleGraph.FiveWheelLike
  - Mathlib.Combinatorics.SimpleGraph.Extremal.TuranDensity
  - Mathlib.Combinatorics.SimpleGraph.Extremal.ErdosStoneSimonovits
  - Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
explains:
  E3: [SimpleGraph.IsCompleteMultipartite, SimpleGraph.turanDensity, SimpleGraph.eventually_completeEquipartiteGraph_isContained_of_minDegree]
  E2: [SimpleGraph.IsCompleteMultipartite.setoid, SimpleGraph.IsCompleteMultipartite.iso, SimpleGraph.IsPathGraph3Compl, SimpleGraph.completeEquipartiteGraph, SimpleGraph.completeEquipartiteGraph.completeMultipartiteGraph, SimpleGraph.IsFiveWheelLike, SimpleGraph.FiveWheelLikeFree, SimpleGraph.tendsto_turanDensity, SimpleGraph.isEquivalent_extremalNumber, SimpleGraph.isContained_of_card_edgeFinset, SimpleGraph.IsTuranMaximal.nonempty_iso_turanGraph, SimpleGraph.isTuranMaximal_of_iso]
  E1: auto
lower:
  SimpleGraph.IsCompleteMultipartite.setoid: "the equivalence relation of non-adjacency that a proof of SimpleGraph.IsCompleteMultipartite gives; its classes are the parts"
  SimpleGraph.IsCompleteMultipartite.iso: "the isomorphism with the SimpleGraph.completeMultipartiteGraph of the parts, the API form of SimpleGraph.isCompleteMultipartite_iff"
  SimpleGraph.IsPathGraph3Compl: "the witness for the failure of SimpleGraph.IsCompleteMultipartite, by SimpleGraph.not_isCompleteMultipartite_iff_exists_isPathGraph3Compl"
  SimpleGraph.completeEquipartiteGraph: "the special case of SimpleGraph.completeMultipartiteGraph with r parts of size t, the target graph of the Erdős-Stone theorem"
  SimpleGraph.completeEquipartiteGraph.completeMultipartiteGraph: "the isomorphism between the product form SimpleGraph.completeEquipartiteGraph and the form SimpleGraph.completeMultipartiteGraph"
  SimpleGraph.IsFiveWheelLike: "a configuration of the proof of SimpleGraph.colorable_iff_isCompleteMultipartite_of_maximal_cliqueFree"
  SimpleGraph.FiveWheelLikeFree: "the absence of the configuration SimpleGraph.IsFiveWheelLike, a hypothesis of the steps toward the theorem of Andrásfai, Erdős and Sós"
  SimpleGraph.tendsto_turanDensity: "the existence of the limit in the definition SimpleGraph.turanDensity, from SimpleGraph.antitoneOn_extremalNumber_div_choose_two"
  SimpleGraph.isEquivalent_extremalNumber: "a reformulation of SimpleGraph.tendsto_turanDensity for a nonzero density"
  SimpleGraph.isContained_of_card_edgeFinset: "a consequence of SimpleGraph.tendsto_turanDensity for one finite vertex type"
  SimpleGraph.IsTuranMaximal.nonempty_iso_turanGraph: "the forward direction of SimpleGraph.isTuranMaximal_iff_nonempty_iso_turanGraph"
  SimpleGraph.isTuranMaximal_of_iso: "the reverse direction of SimpleGraph.isTuranMaximal_iff_nonempty_iso_turanGraph"
families: []
requires: [V30.C01, V30.C02, V03.C03, V15]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The Turán density and the Erdős-Stone theorem

### Overview

The theorem of Turán of Section 2 answers the extremal question for one forbidden graph, the clique $K_{r+1}$. Its extremal graph is complete multipartite. For a general forbidden graph $H$, an exact answer is out of reach, but an asymptotic answer exists. The Turán density $\pi(H)$ is the limit of $\operatorname{ex}(n, H) / \binom{n}{2}$, so $\operatorname{ex}(n, H)$ is about $\pi(H) \binom{n}{2}$. The theorem of Erdős and Stone is the main tool to compute $\pi(H)$. It finds, in each graph of large minimum degree, a complete multipartite graph $K_{r+1}(t)$ with $r + 1$ parts of size $t$.

This section proves these results. It defines complete multipartite graphs and proves their characterization by non-adjacency. It defines the Turán density and proves that the limit exists. It then proves the theorem of Erdős and Stone in the form for the minimum degree, by induction on the number of parts. Section 3 of this chapter is the API of the same modules, and this section gives the proofs.

### Definitions

**Definition (Complete multipartite graph).** A graph $G$ on $V$ is complete multipartite when non-adjacency is transitive: if $x \not\sim y$ and $y \not\sim z$, then $x \not\sim z$.

Non-adjacency is reflexive and symmetric in each graph, since a graph has no loop. So in a complete multipartite graph it is an equivalence relation. Its classes are the parts. Inside a part there is no edge, and two vertices of different parts are adjacent. So the definition says that $V$ splits into parts with all edges between different parts and no other edge. The complete graph is complete multipartite with parts of size $1$, the empty graph with one part, and the Turán graph $T(n, r)$ of Section 2 with $\min(n, r)$ parts.

::: mathlib
`SimpleGraph.IsCompleteMultipartite` · `Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite`

`G.IsCompleteMultipartite` is `Transitive (fun x y ↦ ¬G.Adj x y)`, so it needs no finiteness. A proof `h` gives the setoid `h.setoid` of non-adjacency, and `h.iso` is an isomorphism of `G` with `SimpleGraph.completeMultipartiteGraph` of the family of its parts. `SimpleGraph.isCompleteMultipartite_iff` states the characterization by such an isomorphism, with nonempty parts.

<?decl SimpleGraph.IsCompleteMultipartite?>
:::

**Definition (Complete equipartite graph).** For $r, t \in \mathbb{N}$, the graph $K_r(t)$ has the vertex set $\{1, \ldots, r\} \times \{1, \ldots, t\}$, with $(i, a) \sim (j, b)$ if and only if $i \ne j$.

So $K_r(t)$ is complete multipartite with $r$ parts of size $t$. It is isomorphic to the complete multipartite graph on the family of $r$ copies of $\{1, \ldots, t\}$, and to the Turán graph $T(rt, r)$. Every $r$-colourable graph on at most $t$ vertices is a subgraph of $K_r(t)$: put the vertices of colour $i$ in the part $i$.

**Definition (Witness and five-wheel-like structure).** Vertices $v, w_1, w_2$ form a witness when $w_1 \sim w_2$, $v \not\sim w_1$ and $v \not\sim w_2$. A five-wheel-like structure $W_{r,k}$ is a witness $v, w_1, w_2$ with two $r$-sets $s, t$ such that $v \notin s \cup t$, $w_1 \notin s$, $w_2 \notin t$, the sets $s \cup \{v\}$, $s \cup \{w_1\}$, $t \cup \{v\}$ and $t \cup \{w_2\}$ are cliques and $|s \cap t| = k$. A graph is $W_{r,k}$-free when it has no such structure.

A witness is exactly a failure of transitivity, so a graph is complete multipartite if and only if it has no witness. The five-wheel-like structures appear in maximal $K_{r+2}$-free graphs that are not complete multipartite, and they lead to the theorem of Andrásfai, Erdős and Sós of Section 3.

**Definition (Turán density).** Let $H$ be a graph. The Turán density $\pi(H)$ of $H$ is the limit, as $n \to \infty$, of the sequence
$$\frac{\operatorname{ex}(n, H)}{\binom{n}{2}}.$$

The number $\operatorname{ex}(n, H)/\binom{n}{2}$ is the largest edge density of an $H$-free graph on $n$ vertices. The theorem below shows that the limit exists, and $0 \le \pi(H) \le 1$. For a large $H$-free graph, the density $\pi(H)$ is the asymptotic upper bound for the fraction of the pairs that are edges.

::: mathlib
`SimpleGraph.turanDensity` · `Mathlib.Combinatorics.SimpleGraph.Extremal.TuranDensity`

`H.turanDensity : ℝ` is `limUnder atTop` of the sequence `extremalNumber n H / n.choose 2`. The definition with `limUnder` gives a value for each `H`, and `SimpleGraph.tendsto_turanDensity` is the statement that the limit is the value. `SimpleGraph.turanDensity_eq_csInf` and `SimpleGraph.isGLB_turanDensity` identify it with the infimum over $n \ge 2$.

<?decl SimpleGraph.turanDensity?>
:::

### Theorems and proofs

**Proposition (Characterization).** A graph $G$ on $V$ is complete multipartite if and only if there are a family of nonempty sets $(V_i)_{i \in I}$ and an isomorphism of $G$ with the graph on the disjoint union of the $V_i$ in which $x \in V_i$ and $y \in V_j$ are adjacent if and only if $i \ne j$.

*Proof.* Suppose that $G$ is complete multipartite. Then non-adjacency is an equivalence relation, as above. Let $I$ be the set of its classes and let $V_i$ be the class $i$. Each class is nonempty, and the map that sends $x$ to the pair (class of $x$, $x$) is a bijection onto the disjoint union. Two vertices are adjacent in $G$ if and only if they are not equivalent, that is, if and only if their classes are different. So the map is an isomorphism. For the converse, non-adjacency in the model graph is "same index", which is transitive, and an isomorphism keeps non-adjacency. $\square$

The nonempty condition makes the family unique up to a change of the index set: each $V_i$ is then a class of non-adjacency. In Mathlib, `h.setoid` is the equivalence relation, and `h.iso` is the isomorphism of the proof, with a representative `c.out` of each class `c`.

**Proposition (Witness).** A graph is not complete multipartite if and only if it has a witness $v, w_1, w_2$.

*Proof.* A failure of transitivity is three vertices $w_1, v, w_2$ with $w_1 \not\sim v$, $v \not\sim w_2$ and $w_1 \sim w_2$. This is exactly a witness. $\square$

A witness also gives three distinct vertices, since $w_1 \sim w_2$ forces $w_1 \ne w_2$, and $v \not\sim w_i$ with $w_1 \sim w_2$ forces $v \ne w_i$. The complement of a witness is a path $w_1, v, w_2$ on three vertices, from which the Mathlib name `IsPathGraph3Compl` comes.

**Proposition.** A complete multipartite graph $G$ that is $K_{r+1}$-free is $r$-colourable.

*Proof.* Take one vertex in each part. These vertices are pairwise adjacent, so there are at most $r$ parts. Give each part its own colour. Two vertices of the same colour are in the same part, so they are not adjacent. $\square$

This is `SimpleGraph.IsCompleteMultipartite.colorable_of_cliqueFree`. The converse direction for maximal graphs is the theorem `SimpleGraph.colorable_iff_isCompleteMultipartite_of_maximal_cliqueFree`: a maximal $K_{r+1}$-free graph is $r$-colourable if and only if it is complete multipartite. Its proof starts from a witness in a maximal $K_{r+2}$-free graph. The maximality adds the edges $v w_1$ and $v w_2$ with a new $(r+2)$-clique each time, and these two cliques give a five-wheel-like structure. The count of the edges at such a structure then bounds the minimum degree: if $G$ is $K_{r+2}$-free, contains a $W_{r,k}$ and is $W_{r,k+1}$-free, then $\delta(G) \le \frac{2r + k}{2r + k + 3} n$.

**Proposition (Turán graphs).** Let $r \ge 1$. A graph $G$ on $n$ vertices is Turán-maximal for $r$ if and only if it is isomorphic to $T(n, r)$.

*Proof idea.* This is the theorem of Turán of Section 2. The forward direction is the symmetrisation of Zykov: a Turán-maximal graph is complete multipartite with parts of almost equal size, so it is $T(n, r)$. The reverse direction follows because $T(n, r)$ is itself Turán-maximal, and an isomorphism keeps the number of edges and the absence of $K_{r+1}$. $\square$

In Mathlib, the two directions are `SimpleGraph.IsTuranMaximal.nonempty_iso_turanGraph` and `SimpleGraph.isTuranMaximal_of_iso`. The second one needs `0 < r`.

**Theorem (Existence of the Turán density).** Let $H$ be a graph. For $n \ge 2$, the sequence $a_n = \operatorname{ex}(n, H) / \binom{n}{2}$ is decreasing. So it converges to its infimum $\pi(H)$, and $0 \le \pi(H) \le 1$.

*Proof.* Since $\operatorname{ex}(n, H) \le \binom{n}{2}$, each $a_n$ is in $[0, 1]$. Let $n \ge 2$ and let $G$ be an $H$-free graph on $n + 1$ vertices with $\operatorname{ex}(n + 1, H)$ edges. For each vertex $v$, the graph $G - v$ is $H$-free on $n$ vertices, so $e(G - v) \le \operatorname{ex}(n, H)$. Add these inequalities over the $n + 1$ vertices. An edge $xy$ is in $G - v$ for each $v \ne x, y$, that is, for $n - 1$ vertices. So
$$(n - 1)\, e(G) = \sum_{v} e(G - v) \le (n + 1) \operatorname{ex}(n, H).$$
Now $\binom{n+1}{2} (n - 1) = \frac{(n+1) n (n-1)}{2} = (n + 1) \binom{n}{2}$. Divide the inequality by $(n - 1)\binom{n+1}{2}$:
$$a_{n+1} = \frac{e(G)}{\binom{n+1}{2}} \le \frac{(n+1) \operatorname{ex}(n, H)}{(n+1) \binom{n}{2}} = a_n.$$
A decreasing sequence that is bounded below converges to its infimum. $\square$

In Mathlib, the monotonicity is `SimpleGraph.antitoneOn_extremalNumber_div_choose_two`, and the limit statement is `SimpleGraph.tendsto_turanDensity`. When $\pi(H) \ne 0$, the limit says that $\operatorname{ex}(n, H)$ is asymptotically equivalent to $\pi(H) \binom{n}{2}$; this is `SimpleGraph.isEquivalent_extremalNumber`.

**Corollary.** Let $\varepsilon > 0$. There is $N$ such that each graph $G$ on $n \ge N$ vertices with $e(G) \ge (\pi(H) + \varepsilon) \binom{n}{2}$ contains a copy of $H$.

*Proof.* By the theorem, there is $N$ with $a_n < \pi(H) + \varepsilon$ for $n \ge N$. Then $e(G) > \operatorname{ex}(n, H)$, so $G$ is not $H$-free. $\square$

Mathlib takes $N$ to be `H.turanDensityConst ε` in `SimpleGraph.isContained_of_card_edgeFinset`, and `SimpleGraph.eventually_isContained_of_card_edgeFinset` is the form with a filter.

**Lemma (Extension).** Let $r \ge 1$, $t \ge 1$, $\varepsilon > 0$ and $T \ge t$ with $T \ge \frac{2t}{r\varepsilon}$. Let $G$ be a graph on $n$ vertices with $\delta(G) \ge (1 - \frac{1}{r} + \varepsilon) n$ that contains a copy of $K_r(T)$. If
$$\frac{\varepsilon n}{2} - rT > (t - 1) \binom{T}{t}^{r},$$
then $G$ contains a copy of $K_{r+1}(t)$.

*Proof.* Let $A_1, \ldots, A_r$ be the parts of the copy of $K_r(T)$, and let $U = A_1 \cup \cdots \cup A_r$, so $|U| = rT$. Let $W$ be the set of the vertices $w \notin U$ with at least $t$ neighbours in each $A_i$.

First, count the edges $e(U, V \setminus U)$ between $U$ and its complement from the side of $U$. A vertex $u \in U$ has at least $\delta(G)$ neighbours and fewer than $rT$ of them are in $U$. So
$$e(U, V \setminus U) \ge rT\,(\delta(G) - rT).$$

Next, count from the other side. A vertex of $W$ has at most $rT$ neighbours in $U$. A vertex $w \notin U \cup W$ has fewer than $t$ neighbours in some $A_i$, so it has fewer than $(r - 1)T + t$ neighbours in $U$. There are at most $n$ such vertices, so
$$e(U, V \setminus U) \le |W|\, rT + n\,((r - 1)T + t).$$

Compare the two bounds and divide by $rT$:
$$\delta(G) - rT \le |W| + n \Big(1 - \frac{1}{r} + \frac{t}{rT}\Big).$$
The choice of $T$ gives $\frac{t}{rT} \le \frac{\varepsilon}{2}$, and $\delta(G) \ge (1 - \frac{1}{r} + \varepsilon) n$. So $|W| \ge \frac{\varepsilon n}{2} - rT > (t - 1)\binom{T}{t}^{r}$.

For each $w \in W$, choose a set $S_i(w)$ of $t$ neighbours of $w$ in $A_i$, for each $i$. The tuple $(S_1(w), \ldots, S_r(w))$ takes at most $\binom{T}{t}^{r}$ values. By the pigeonhole principle, there are $t$ vertices $w$ of $W$ with the same tuple $(S_1, \ldots, S_r)$. Let $S_{r+1}$ be the set of these $t$ vertices. Then $S_1, \ldots, S_{r+1}$ are disjoint sets of size $t$. Two vertices of $S_i$ and $S_j$ with $i < j \le r$ are adjacent, since $A_i$ and $A_j$ are different parts of the copy. A vertex of $S_{r+1}$ is adjacent to each vertex of $S_1 \cup \cdots \cup S_r$ by the choice of the tuple. So these sets carry a copy of $K_{r+1}(t)$. $\square$

**Theorem (Erdős and Stone, minimum degree form).** Let $r \ge 1$, $t \in \mathbb{N}$ and $\varepsilon > 0$. There is $N$ such that each graph $G$ on $n \ge N$ vertices with $\delta(G) \ge (1 - \frac{1}{r} + \varepsilon) n$ contains a copy of $K_{r+1}(t)$.

*Proof.* If $t = 0$, then $K_{r+1}(0)$ has no vertex and there is nothing to prove. So let $t \ge 1$. The proof is by induction on $r$, for all $t$ and $\varepsilon$ at the same time. Fix $T \ge t$ with $T \ge \frac{2t}{r\varepsilon}$; it depends only on $r$, $t$ and $\varepsilon$.

For $r = 1$, the graph $K_1(T)$ is $T$ vertices with no edge. So each $G$ with at least $T$ vertices contains it. Take $N \ge T$ so large that $\frac{\varepsilon n}{2} - T > (t - 1)\binom{T}{t}$ for $n \ge N$. The lemma gives $K_2(t)$.

Let $r \ge 2$. Since $\frac{1}{r} \le \frac{1}{r - 1}$, the hypothesis gives $\delta(G) \ge (1 - \frac{1}{r - 1} + \varepsilon) n$. The induction hypothesis for $r - 1$, with $T$ in place of $t$, gives $N_1$ such that each such $G$ on $n \ge N_1$ vertices contains $K_r(T)$. Take $N \ge N_1$ so large that $\frac{\varepsilon n}{2} - rT > (t - 1)\binom{T}{t}^{r}$ for $n \ge N$. The lemma then gives $K_{r+1}(t)$. $\square$

The constant $\varepsilon$ is necessary. The Turán graph $T(n, r)$ has minimum degree $n - \lceil n/r \rceil \ge (1 - \frac{1}{r}) n - 1$, and it has no $K_{r+1}$, so it has no $K_{r+1}(t)$ for $t \ge 1$.

::: mathlib
`SimpleGraph.eventually_completeEquipartiteGraph_isContained_of_minDegree` · `Mathlib.Combinatorics.SimpleGraph.Extremal.ErdosStoneSimonovits`

The statement is for `0 < ε` and all `r t : ℕ`, with `∀ᶠ n in atTop` over graphs `G : SimpleGraph (Fin n)` with `G.minDegree ≥ (1 - 1 / r + ε) * n`. The conclusion is `(completeEquipartiteGraph (r + 1) t).IsContained G`. For `r = 0` the hypothesis reads `G.minDegree ≥ (1 + ε) * n` because `1 / 0 = 0` in `ℝ`, so that case is empty for `n ≥ 1`. The Mathlib proof follows the same induction and the same double count.

<?decl SimpleGraph.eventually_completeEquipartiteGraph_isContained_of_minDegree?>
:::

### Examples

**Example 1 (A cycle that is not complete multipartite).** Let $G = C_5$ on $\{0, 1, 2, 3, 4\}$, with $i \sim i + 1$ modulo $5$. The vertices $v = 0$, $w_1 = 2$, $w_2 = 3$ form a witness: $2 \sim 3$, $0 \not\sim 2$ and $0 \not\sim 3$. So $C_5$ is not complete multipartite. It is $K_3$-free but it is not $2$-colourable, and it is not a maximal $K_3$-free graph: the edge $02$ adds no triangle.

**Example 2 (A cycle that is complete multipartite).** Let $G = C_4$ on $\{0, 1, 2, 3\}$. The non-adjacent pairs are $\{0, 2\}$ and $\{1, 3\}$, and non-adjacency is transitive. So $C_4$ is complete multipartite with the parts $\{0, 2\}$ and $\{1, 3\}$. It is isomorphic to $K_2(2)$ and to $T(4, 2)$.

**Example 3 (The density of an edge).** Let $H = K_2$. A graph is $K_2$-free if and only if it has no edge, so $\operatorname{ex}(n, K_2) = 0$ and $\pi(K_2) = 0$. The corollary then says: for $n$ large, each graph on $n$ vertices with at least $\varepsilon \binom{n}{2}$ edges has an edge, which is clear.

**Example 4 (The density of a triangle).** By the theorem of Mantel, $\operatorname{ex}(n, K_3) = \lfloor n^2 / 4 \rfloor$; in Mathlib this is `SimpleGraph.turanNumber_two`. So
$$\frac{\operatorname{ex}(n, K_3)}{\binom{n}{2}} = \frac{\lfloor n^2/4 \rfloor}{n(n-1)/2},$$
which tends to $\frac{1}{2}$. So $\pi(K_3) = \frac{1}{2}$. In the same way, $T(n, r)$ has about $(1 - \frac{1}{r}) \frac{n^2}{2}$ edges, and the theorem of Turán gives $\pi(K_{r+1}) = 1 - \frac{1}{r}$.

**Example 5 (Erdős and Stone for small $r$).** Let $r = 1$ and $t = 2$. The theorem says that for each $\varepsilon > 0$, a large graph with $\delta(G) \ge \varepsilon n$ contains $K_2(2) = C_4$. The lemma shows why: many vertices outside a set $A$ of size $T$ have two neighbours in $A$, so two of them have the same two neighbours in $A$. Let $r = 2$. The complete bipartite graph with two parts of size $\frac{n}{2}$ has $\delta = \frac{n}{2}$ and no triangle, so the bound $(\frac{1}{2} + \varepsilon) n$ for $K_3(t)$ is not true with $\varepsilon = 0$.

### The library around it

- `SimpleGraph.IsCompleteMultipartite.setoid`: the setoid of non-adjacency of a complete multipartite graph; its classes are the parts.
- `SimpleGraph.IsCompleteMultipartite.iso`: the isomorphism of a complete multipartite graph with `completeMultipartiteGraph` of its classes.
- `SimpleGraph.IsPathGraph3Compl`: the predicate that three vertices form a witness, so that `G.IsCompleteMultipartite` fails.
- `SimpleGraph.completeEquipartiteGraph`: the graph $K_r(t)$ on `Fin r × Fin t`, an `abbrev`.
- `SimpleGraph.completeEquipartiteGraph.completeMultipartiteGraph`: the isomorphism of $K_r(t)$ with `completeMultipartiteGraph` of the constant family `Fin t`.
- `SimpleGraph.completeEquipartiteGraph.turanGraph`: the isomorphism of $K_r(t)$ with `turanGraph (r * t) r`.
- `SimpleGraph.isContained_completeEquipartiteGraph_of_colorable`: a graph with an $r$-colouring with colour classes of size at most $t$ is a subgraph of $K_r(t)$.
- `SimpleGraph.IsFiveWheelLike`: the structure $W_{r,k}$, with the size shift of the Mathlib docstring: `G.IsFiveWheelLike r k v w₁ w₂ s t` asks for $(r+1)$-cliques.
- `SimpleGraph.FiveWheelLikeFree`: the absence of each `IsFiveWheelLike r k` structure.
- `SimpleGraph.tendsto_turanDensity`: the sequence $\operatorname{ex}(n, H)/\binom{n}{2}$ tends to `H.turanDensity`.
- `SimpleGraph.isEquivalent_extremalNumber`: $\operatorname{ex}(n, H)$ is asymptotically equivalent to $\pi(H)\binom{n}{2}$ when $\pi(H) \ne 0$.
- `SimpleGraph.isContained_of_card_edgeFinset`: on a finite vertex type of size at least `H.turanDensityConst ε`, at least $(\pi(H) + \varepsilon)\binom{n}{2}$ edges force a copy of $H$.
- `SimpleGraph.turanDensity_nonneg` and `SimpleGraph.turanDensity_le_one`: the bounds $0 \le \pi(H) \le 1$.
- `SimpleGraph.IsTuranMaximal.nonempty_iso_turanGraph`: a Turán-maximal graph is isomorphic to the Turán graph.
- `SimpleGraph.isTuranMaximal_of_iso`: a graph isomorphic to `turanGraph n r` with `0 < r` is Turán-maximal.

### Exercises

1. (A) Show that the graph $K_{1,3}$ is complete multipartite, and find its parts. Show that the path $P_4$ on four vertices is not complete multipartite.
2. (A) Show that a graph $G$ is complete multipartite if and only if its complement is a disjoint union of complete graphs.
3. (A) Show that $\pi(H) = 0$ for each graph $H$ with at most one edge.
4. (B) Show that the number of edges of $K_r(t)$ is $\binom{r}{2} t^2$, and that $K_r(t)$ is regular of degree $(r - 1)t$.
5. (B) Show that $C_5 \subseteq K_3(2)$, and use the theorem of Erdős and Stone to show that a large graph with $\delta(G) \ge (\frac{1}{2} + \varepsilon) n$ contains $C_5$.
6. (B) Let $H$ be a graph with $\chi(H) = r + 1 \ge 2$ on $t$ vertices. Show that each graph with $\delta(G) \ge (1 - \frac{1}{r} + \varepsilon) n$ and $n$ large contains $H$.
7. (C) Show that $\pi(H) = 0$ for each bipartite graph $H$. (Hint: $H \subseteq K_2(t)$ for some $t$. A graph with average degree $d$ has a subgraph with minimum degree at least $d/2$; apply the theorem of Erdős and Stone with $r = 1$ to this subgraph.)
8. (C) Use the theorem of Turán to show that $\pi(H) \ge 1 - \frac{1}{\chi(H) - 1}$ for each graph $H$ with $\chi(H) \ge 2$.

### Notes and history

The question of the edge density that forces a fixed graph goes back to Turán, who solved it for cliques. Erdős and Stone found the complete multipartite graph $K_{r+1}(t)$ in each graph with $(1 - \frac{1}{r} + \varepsilon)\binom{n}{2}$ edges, and Erdős and Simonovits drew the consequence $\pi(H) = 1 - \frac{1}{\chi(H) - 1}$ for $\chi(H) \ge 2$. The minimum degree form of this section is the step of the usual proof that the Mathlib module proves; the form with edges follows from it after the deletion of vertices of small degree. The averaging argument for the existence of the density is due to Katona, Nemetz and Simonovits.

The theorem of Andrásfai, Erdős and Sós says that a $K_{r+1}$-free graph with minimum degree more than $\frac{3r - 4}{3r - 1} n$ is $r$-colourable. Its Mathlib proof, `SimpleGraph.colorable_of_cliqueFree_lt_minDegree`, follows the proof of Brandt through five-wheel-like structures and the characterization of maximal clique-free graphs above.

### Reference

<?reference?>
