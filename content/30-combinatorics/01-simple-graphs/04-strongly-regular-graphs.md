---
title: Strongly regular graphs
kind: theory
modules:
  - Mathlib.Combinatorics.SimpleGraph.StronglyRegular
explains:
  E3: [SimpleGraph.IsSRGWith, SimpleGraph.IsSRGWith.param_eq, SimpleGraph.IsSRGWith.compl]
  E2: [SimpleGraph.bot_strongly_regular, SimpleGraph.IsSRGWith.top, SimpleGraph.IsSRGWith.matrix_eq, SimpleGraph.IsSRGWith.ediam_eq_two, SimpleGraph.IsSRGWith.card_neighborFinset_union_of_adj, SimpleGraph.IsSRGWith.card_neighborFinset_union_of_not_adj, SimpleGraph.IsSRGWith.compl_is_regular]
  E1: auto
lower:
  SimpleGraph.IsSRGWith.matrix_eq: "the matrix form of the definition SimpleGraph.IsSRGWith, one direction of the proposition on the square of the adjacency matrix"
families: []
requires: [V03.C03, V03.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Strongly regular graphs

### Overview

A regular graph has the same degree at each vertex. A strongly regular graph has more symmetry of counts: the number of common neighbours of two distinct vertices depends only on whether the two vertices are adjacent. So four numbers describe the local structure of the graph: the number $n$ of vertices, the degree $k$, the number $\ell$ of common neighbours of two adjacent vertices, and the number $\mu$ of common neighbours of two non-adjacent vertices.

These four numbers are not free. A double count gives the relation $k(k - \ell - 1) = (n - k - 1)\mu$. The complement of a strongly regular graph is again strongly regular, and its parameters are a function of the parameters of the graph. This section defines strongly regular graphs as Mathlib does, proves these two theorems, and computes the parameters of the standard examples: the pentagon, the Petersen graph, the complete bipartite graphs $K_{m,m}$, and the complete and empty graphs.

### Definitions

Let $G$ be a simple graph on a finite set $V$. For a vertex $v$, write $N(v)$ for the set of neighbours of $v$. For two vertices $v$ and $w$, the *common neighbours* of $v$ and $w$ are the vertices in $N(v) \cap N(w)$.

**Definition (Strongly regular graph).** Let $n, k, \ell, \mu$ be natural numbers. The graph $G$ is *strongly regular with the parameters* $(n, k, \ell, \mu)$ when these four conditions hold.

1. $G$ has exactly $n$ vertices.
2. $G$ is $k$-regular: $|N(v)| = k$ for each vertex $v$.
3. Two adjacent vertices $v \sim w$ have exactly $\ell$ common neighbours.
4. Two distinct vertices $v \neq w$ that are not adjacent have exactly $\mu$ common neighbours.

::: mathlib
`SimpleGraph.IsSRGWith` · `Mathlib.Combinatorics.SimpleGraph.StronglyRegular`

`G.IsSRGWith n k ℓ μ` is a structure with the four fields `card`, `regular`, `of_adj` and `of_not_adj`, for a graph on a `Fintype` with decidable adjacency. The common neighbours are the set `G.commonNeighbors v w`, and they are counted with `Fintype.card`. The field `of_not_adj` is stated with `Pairwise`, so it asks nothing of the pair $(v, v)$.

<?decl SimpleGraph.IsSRGWith?>
:::

The motivation is the following. For a $k$-regular graph, the number of walks of length $2$ from $v$ to $w$ is $|N(v) \cap N(w)|$. In a strongly regular graph this number takes only three values: $k$ when $v = w$, $\ell$ when $v \sim w$, and $\mu$ otherwise. So the square of the adjacency matrix is a combination of the identity, the adjacency matrix and the adjacency matrix of the complement. This makes the spectrum of the graph easy to compute, and it ties strongly regular graphs to designs and to finite geometry.

The first properties come straight from the definition.

- The parameters $n$ and $k$ are determined by $G$. If $G$ has an edge, $\ell$ is determined. If $G$ has two distinct non-adjacent vertices, $\mu$ is determined. Otherwise the condition on $\ell$ or $\mu$ is empty, and every value is allowed.
- $k \le n - 1$, since a vertex is not its own neighbour. If $G$ has an edge, then $\ell \le k - 1$, since a common neighbour of $v \sim w$ is a neighbour of $v$ other than $w$.
- For $v \sim w$, the inclusion and exclusion for two sets gives $|N(v) \cup N(w)| = 2k - \ell$. For distinct $v \not\sim w$, it gives $|N(v) \cup N(w)| = 2k - \mu$.

The last property is in Mathlib as `SimpleGraph.IsSRGWith.card_neighborFinset_union_of_adj` and `SimpleGraph.IsSRGWith.card_neighborFinset_union_of_not_adj`. Both statements use the subtraction of $\mathbb{N}$, which is correct here since $\ell \le k$ and $\mu \le k$.

### Theorems and proofs

**Theorem (Relation between the parameters).** Let $G$ be strongly regular with the parameters $(n, k, \ell, \mu)$, and let $n > 0$. Then $$k(k - \ell - 1) = (n - k - 1)\mu.$$

::: mathlib
`SimpleGraph.IsSRGWith.param_eq` · `Mathlib.Combinatorics.SimpleGraph.StronglyRegular`

The statement is `k * (k - ℓ - 1) = (n - k - 1) * μ` in `ℕ`, with the graph `G` as an explicit argument and the hypothesis `0 < n`. The hypothesis gives a vertex to start the double count.

<?decl SimpleGraph.IsSRGWith.param_eq?>
:::

*Proof.* Since $n > 0$, there is a vertex $v$. Let $X$ be the set of vertices $x \neq v$ with $x \not\sim v$. Count the set $P$ of pairs $(w, x)$ with $w \sim v$, $x \sim w$ and $x \in X$ in two ways.

First fix $w \in N(v)$. The $k$ neighbours of $w$ split into three disjoint parts: the vertex $v$, the $\ell$ common neighbours of $v$ and $w$, and the neighbours $x$ of $w$ with $x \neq v$ and $x \not\sim v$. So the last part has $k - \ell - 1$ elements, and $|P| = k(k - \ell - 1)$. The subtraction is correct in $\mathbb{N}$, since $\ell + 1 \le k$ when $G$ has the edge $vw$.

Then fix $x \in X$. The vertices $w$ with $(w, x) \in P$ are the common neighbours of $v$ and $x$. Since $x \neq v$ and $x \not\sim v$, there are $\mu$ of them. The set $X$ has $n - 1 - k$ elements, because $V$ is the disjoint union of $\{v\}$, $N(v)$ and $X$. So $|P| = (n - k - 1)\mu$.

The two counts are equal, and this gives the identity. If $k = 0$, the first count is an empty sum, and the argument stays correct. $\square$

**Theorem (Complement of a strongly regular graph).** Let $G$ be strongly regular with the parameters $(n, k, \ell, \mu)$. Then the complement $G^c$ is strongly regular with the parameters $$(n,\ n - k - 1,\ n - 2 - 2k + \mu,\ n - 2k + \ell).$$

::: mathlib
`SimpleGraph.IsSRGWith.compl` · `Mathlib.Combinatorics.SimpleGraph.StronglyRegular`

The parameters are written `n - k - 1`, `n - (2 * k - μ) - 2` and `n - (2 * k - ℓ)` with the truncated subtraction of `ℕ`. The proof in Mathlib uses `SimpleGraph.IsSRGWith.compl_is_regular` and the two counts of $N(v) \cup N(w)$ above.

<?decl SimpleGraph.IsSRGWith.compl?>
:::

*Proof.* The complement $G^c$ has the same $n$ vertices. Two distinct vertices are adjacent in $G^c$ exactly when they are not adjacent in $G$. Write $N^c(v)$ for the neighbours of $v$ in $G^c$.

*Degree.* The set $N^c(v)$ is $V \setminus (\{v\} \cup N(v))$. Since $v \notin N(v)$, it has $n - 1 - k$ elements. So $G^c$ is $(n - k - 1)$-regular.

*Adjacent pairs of $G^c$.* Let $v$ and $w$ be adjacent in $G^c$. Then $v \neq w$ and $v \not\sim w$ in $G$. A vertex $x$ is a common neighbour of $v$ and $w$ in $G^c$ when $x \notin \{v, w\}$, $x \notin N(v)$ and $x \notin N(w)$. So the common neighbours form the set $V \setminus (\{v, w\} \cup N(v) \cup N(w))$. The union $N(v) \cup N(w)$ has $2k - \mu$ elements by the first properties. It does not contain $v$ or $w$: $v \notin N(v)$, and $v \notin N(w)$ since $v \not\sim w$, and the same for $w$. So the count is $n - 2 - (2k - \mu)$.

*Non-adjacent pairs of $G^c$.* Let $v \neq w$ be not adjacent in $G^c$. Then $v \sim w$ in $G$. The common neighbours of $v$ and $w$ in $G^c$ are again the vertices outside $\{v, w\} \cup N(v) \cup N(w)$. Now $w \in N(v)$ and $v \in N(w)$, so the set $\{v, w\}$ is inside the union $N(v) \cup N(w)$, which has $2k - \ell$ elements. So the count is $n - (2k - \ell)$. $\square$

The proof shows also why the four conditions of the definition are the right ones: the complement of a graph exchanges the adjacent pairs and the non-adjacent pairs, and so it exchanges the roles of $\ell$ and $\mu$.

**Proposition (The square of the adjacency matrix).** Let $A$ be the adjacency matrix of $G$ and $A^c$ the adjacency matrix of $G^c$. Then $G$ is strongly regular with the parameters $(n, k, \ell, \mu)$ exactly when $G$ has $n$ vertices and $$A^2 = kI + \ell A + \mu A^c.$$

*Proof.* The entry $(A^2)_{vw}$ is $\sum_x A_{vx} A_{xw}$, the number of common neighbours of $v$ and $w$. For $v = w$ it is the degree of $v$. Exactly one of $I_{vw}$, $A_{vw}$ and $A^c_{vw}$ is $1$, and the other two are $0$. So the identity says: the degree is $k$, adjacent vertices have $\ell$ common neighbours, and distinct non-adjacent vertices have $\mu$ common neighbours. $\square$

Mathlib proves the direction from left to right as `SimpleGraph.IsSRGWith.matrix_eq`, over any semiring.

### Examples

**Example (The pentagon).** Let $C_5$ be the cycle on the vertices $0, 1, 2, 3, 4$ of $\mathbb{Z}/5$, with $i \sim i \pm 1$. Each vertex has degree $2$. The neighbours of $0$ are $1$ and $4$, and the neighbours of $1$ are $0$ and $2$, so the adjacent vertices $0$ and $1$ have no common neighbour. The non-adjacent vertices $0$ and $2$ have the one common neighbour $1$. The rotations $i \mapsto i + 1$ and the reflection $i \mapsto -i$ are automorphisms, and they move each adjacent pair to $\{0, 1\}$ and each non-adjacent pair to $\{0, 2\}$. So $C_5$ is strongly regular with the parameters $(5, 2, 0, 1)$. Check: $k(k - \ell - 1) = 2 \cdot 1 = 2$ and $(n - k - 1)\mu = 2 \cdot 1 = 2$. The complement of $C_5$ has the parameters $(5, 2, 5 - 2 - 4 + 1, 5 - 4 + 0) = (5, 2, 0, 1)$. It is again a pentagon: $i \mapsto 2i$ is an isomorphism from $C_5$ to its complement.

**Example (The Petersen graph).** Let $P$ be the Petersen graph of Section 1: the vertices are the $2$-subsets of $\{1, 2, 3, 4, 5\}$, and two vertices are adjacent when they are disjoint. So $n = 10$. The neighbours of $\{1, 2\}$ are the three $2$-subsets of $\{3, 4, 5\}$, so $k = 3$. Two of these subsets always meet, so two adjacent vertices have no common neighbour, and $\ell = 0$. Two distinct non-adjacent vertices meet in one point, say $\{1, 2\}$ and $\{1, 3\}$. A common neighbour is a $2$-subset disjoint from $\{1, 2, 3\}$, and $\{4, 5\}$ is the only one. So $\mu = 1$, and $P$ has the parameters $(10, 3, 0, 1)$. Check: $3 \cdot 2 = 6 = 6 \cdot 1$. The complement has the parameters $(10, 6, 3, 4)$: two subsets are adjacent in $P^c$ when they meet, and this is the line graph of $K_5$.

**Example (Complete bipartite graphs).** Let $m \ge 1$, and let $K_{m,m}$ have the parts $X$ and $Y$ with $|X| = |Y| = m$. Each vertex has degree $m$. Two adjacent vertices lie in different parts, and a common neighbour would lie in both parts, so $\ell = 0$. Two distinct non-adjacent vertices lie in the same part, and the common neighbours are all $m$ vertices of the other part, so $\mu = m$. The parameters are $(2m, m, 0, m)$. Check: $m(m - 1) = (2m - m - 1)m$. The complement is the disjoint union of two copies of $K_m$, with the parameters $(2m, m - 1, m - 2, 0)$.

**Example (Complete and empty graphs).** The complete graph $K_n$ has no pair of distinct non-adjacent vertices. It is strongly regular with the parameters $(n, n - 1, n - 2, \mu)$ for every $\mu$, and this is `SimpleGraph.IsSRGWith.top`. The empty graph on $n$ vertices has no edge. It is strongly regular with the parameters $(n, 0, \ell, 0)$ for every $\ell$, and this is `SimpleGraph.bot_strongly_regular`. So the parameters of a graph are not always unique.

**Counterexample (A regular graph that is not strongly regular).** The cycle $C_6$ is $2$-regular, and two adjacent vertices have no common neighbour. The vertices $0$ and $2$ are not adjacent and have the common neighbour $1$. The vertices $0$ and $3$ are not adjacent and have no common neighbour, since the neighbours of $0$ are $1, 5$ and the neighbours of $3$ are $2, 4$. So no single value of $\mu$ works, and $C_6$ is not strongly regular.

### The library around it

The module `Mathlib.Combinatorics.SimpleGraph.StronglyRegular` is short. Beside the definition and the theorems of this section, it has the counts of the common neighbours in the complement, `SimpleGraph.IsSRGWith.card_commonNeighbors_eq_of_adj_compl` and `SimpleGraph.IsSRGWith.card_commonNeighbors_eq_of_not_adj_compl`, which are the two steps of the proof of the theorem on the complement.

The theorem `SimpleGraph.IsSRGWith.ediam_eq_two` says that a strongly regular graph on a nontrivial type with $\mu \neq 0$ that is not complete has diameter $2$, with the extended diameter `SimpleGraph.ediam` of Chapter 2. The reason is short: two distinct non-adjacent vertices have $\mu \ge 1$ common neighbours, so their distance is $2$, and a non-complete graph has such a pair.

The library has no declaration for the eigenvalues of a strongly regular graph, for the integrality conditions on its parameters, or for named examples such as the Petersen graph, the Paley graphs or the Clebsch graph.

### Exercises

1. (A) Show that the disjoint union of $r$ copies of $K_m$, with $r \ge 2$ and $m \ge 2$, is strongly regular with the parameters $(rm, m - 1, m - 2, 0)$, and check the relation between the parameters.
2. (A) Let $G$ be strongly regular with $\mu = 0$ and $k \ge 1$. Show that each connected component of $G$ is a complete graph $K_{k + 1}$.
3. (B) The rook graph $R_3$ has as vertices the $9$ cells of a $3 \times 3$ board, and two cells are adjacent when they share a row or a column. Show that $R_3$ is strongly regular with the parameters $(9, 4, 1, 2)$, and that it is isomorphic to its complement.
4. (B) Let $q$ be a prime with $q \equiv 1 \pmod 4$. The Paley graph has the vertices $\mathbb{Z}/q$, and $a \sim b$ when $a - b$ is a nonzero square. Show that it is $\frac{q - 1}{2}$-regular and that $x \mapsto cx$, for a non-square $c$, is an isomorphism to its complement. Then use the relation between the parameters and the theorem on the complement to show that $\mu = \frac{q - 1}{4}$ and $\ell = \frac{q - 5}{4}$, if the graph is strongly regular.
5. (B) Show that a strongly regular graph with the parameters $(n, k, \ell, \mu)$, $\mu \ge 1$ and $k < n - 1$ has diameter $2$. Explain why the hypothesis $k < n - 1$ is needed.
6. (C) Let $G$ be strongly regular with the parameters $(n, k, 0, 1)$. Show that $n = k^2 + 1$. Then show that $k = 2$ and $k = 3$ give the pentagon and the Petersen graph, up to isomorphism.

### Notes and history

Strongly regular graphs are named and studied in the textbooks of algebraic graph theory, such as Godsil and Royle, *Algebraic Graph Theory*, and Brouwer and Haemers, *Spectra of Graphs*. The graphs with $\ell = 0$ and $\mu = 1$ are the Moore graphs of diameter $2$. The theorem of Hoffman and Singleton says that such a graph has degree $2$, $3$, $7$ or $57$. Its proof uses the eigenvalues of the adjacency matrix and the identity of the proposition on the square of the adjacency matrix. The degree $7$ gives the Hoffman-Singleton graph, and the case $57$ is open.

### Reference

<?reference?>
