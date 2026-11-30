---
title: The Ruzsa-Szemerédi problem and explicit bounds
kind: theory
modules:
  - Mathlib.Combinatorics.Extremal.RuzsaSzemeredi
  - Mathlib.Combinatorics.Additive.AP.Three.Behrend
  - Mathlib.Combinatorics.Additive.AP.Three.Defs
  - Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
explains:
  E3: [ruzsaSzemerediNumberNat_asymptotic_lower_bound]
  E2: [Behrend.map, mulRothNumber, SzemerediRegularity.bound, SzemerediRegularity.initialBound]
  E1: auto
lower:
  Behrend.map: "the base d digit map, a step of the proof of Behrend.roth_lower_bound"
  mulRothNumber: "the multiplicative form of addRothNumber"
  SzemerediRegularity.bound: "the explicit numerical function in the statement of szemeredi_regularity"
  SzemerediRegularity.initialBound: "the number of parts of the first partition in the proof of szemeredi_regularity"
families: []
requires: [V30.C01, V30.C03, V03.C03, V03.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The Ruzsa-Szemerédi problem and explicit bounds

### Overview

Section 3 proves the triangle removal lemma and the theorem of Roth, and it proves the lower bound of Behrend for the Roth number $r(N)$. This section gives the quantitative side of the same circle of results. It has three parts.

The first part is the problem of Ruzsa and Szemerédi. A graph is locally linear when each edge lies in exactly one triangle. How many triangles can a locally linear graph on $n$ vertices have? Such a graph has few triangles relative to its edges, and the removal lemma shows that the number is $o(n^2)$. The construction of this section shows that the number is not much smaller: it is at least $c\, n^2 e^{-4\sqrt{\log n}}$. The construction turns a set with no three-term progression into a graph, and the set of Behrend then gives the bound.

The second part is the digit map of the construction of Behrend, which moves a set of integer vectors to a set of integers and keeps the absence of progressions.

The third part is the explicit bound in the regularity lemma. Mathlib states `szemeredi_regularity` with an explicit function `SzemerediRegularity.bound ε l` for the number of parts. This section explains the parts of that function.

### Definitions

**Definition (Roth number of a finite set).** Let $S$ be a finite subset of an additive monoid. The Roth number $r(S)$ is the largest size of a 3AP-free subset of $S$. In a monoid with a multiplication, a set is 3GP-free when $ac = b^2$ for $a, b, c$ in the set implies $a = b$. The multiplicative Roth number of a finite set is the largest size of a 3GP-free subset.

So $r(N) = r(\{0, \ldots, N - 1\})$ for the Roth number of Section 3. In Mathlib, `addRothNumber s` and `mulRothNumber s` are these numbers. Both are monotone maps from the finsets to $\mathbb{N}$.

**Definition (Locally linear graph and the Ruzsa-Szemerédi number).** A graph is locally linear when each edge lies in exactly one triangle. For a finite set $V$, the Ruzsa-Szemerédi number $\mathrm{RS}(V)$ is the largest number of triangles of a locally linear graph on $V$. Write $\mathrm{RS}(n)$ for $\mathrm{RS}(\{1, \ldots, n\})$.

In a locally linear graph the triangles are edge-disjoint and cover the edges, so the number of edges is three times the number of triangles. A matching of triangles, that is, $\lfloor n/3 \rfloor$ disjoint triangles, shows $\mathrm{RS}(n) \ge \lfloor n/3 \rfloor$. In Mathlib, `ruzsaSzemerediNumber α` is $\mathrm{RS}(\alpha)$ for a `Fintype α`, and `ruzsaSzemerediNumberNat n` is $\mathrm{RS}(n)$. The number depends only on $|V|$, and $\mathrm{RS}(n)$ is monotone in $n$, by `ruzsaSzemerediNumberNat_mono`.

**Definition (Digit map).** Let $d, m \in \mathbb{N}$. The digit map $\varphi_d : \mathbb{N}^m \to \mathbb{N}$ is
$$\varphi_d(x_0, \ldots, x_{m-1}) = \sum_{i < m} x_i d^i.$$

It is additive: $\varphi_d(x + y) = \varphi_d(x) + \varphi_d(y)$. If $x_i < d$ for each $i$, then the $x_i$ are the digits of $\varphi_d(x)$ in base $d$.

::: mathlib
`Behrend.map` · `Mathlib.Combinatorics.Additive.AP.Three.Behrend`

`Behrend.map d : (Fin n → ℕ) →+ ℕ` is the digit map, as an additive monoid homomorphism. Its injectivity on the vectors with entries less than `d` is `Behrend.map_injOn`, and `Behrend.map_mod` gives the last digit.

<?decl Behrend.map?>
:::

**Definition (The regularity bound).** Let $0 < \varepsilon$ and $l \in \mathbb{N}$. Put $s(k) = k \cdot 4^k$. The initial bound is
$$k_0(\varepsilon, l) = \max\Big(7,\ l,\ \Big\lfloor \frac{\log(100/\varepsilon^5)}{\log 4} \Big\rfloor + 1\Big).$$
Let $M = s^{(j)}(k_0)$ be the value of $s$ iterated $j = \lfloor 4/\varepsilon^5 \rfloor$ times at $k_0$. The regularity bound is $B(\varepsilon, l) = M \cdot 16^{M}$.

So $k_0 \ge 7$, $k_0 \ge l$ and $4^{k_0} \varepsilon^5 > 100$, and $k_0$ is the least integer with these three properties when $\varepsilon \le 1$. The function $s$ is the step bound of Section 7: one step of the proof of the regularity lemma replaces a partition with $k$ parts by a partition with at most $k \cdot 4^k$ parts.

### Theorems and proofs

**Proposition (Roth numbers).** Let $S, T$ be finite subsets of a monoid. Then the multiplicative Roth number satisfies $r(S) \le |S|$, $r(S) \le r(T)$ when $S \subseteq T$, $r(S) = |S|$ when $S$ is 3GP-free, and $r(S \cup T) \le r(S) + r(T)$.

*Proof.* The first three claims follow from the definition as a maximum over the subsets of $S$. For the last claim, let $U \subseteq S \cup T$ be 3GP-free with $|U| = r(S \cup T)$. The sets $U \cap S$ and $U \cap T$ are 3GP-free, since a subset of a 3GP-free set is 3GP-free. So $|U| \le |U \cap S| + |U \cap T| \le r(S) + r(T)$. $\square$

In Mathlib these are `mulRothNumber_le`, the monotonicity of `mulRothNumber`, `ThreeGPFree.mulRothNumber_eq` and `mulRothNumber_union_le`, each with an additive form for `addRothNumber`.

**Lemma (No carry).** Let $d \ge 1$ and $D = 2d - 1$. Let $x, y, z \in \mathbb{N}^m$ have all entries less than $d$. If $\varphi_D(x) + \varphi_D(z) = 2\varphi_D(y)$, then $x + z = 2y$. Also $\varphi_D$ is injective on the vectors with entries less than $D$.

*Proof.* Two vectors with entries less than $D$ and the same image are the digit expansions in base $D$ of one integer, so they are equal. This is the injectivity. The entries of $x + z$ and of $2y$ are at most $2d - 2 < D$. Since $\varphi_D$ is additive, $\varphi_D(x + z) = \varphi_D(x) + \varphi_D(z) = 2\varphi_D(y) = \varphi_D(2y)$. Injectivity gives $x + z = 2y$. $\square$

This is the step that moves the sphere of Behrend into the integers. A sphere $\{x : \sum x_i^2 = k\}$ has no three distinct points $x, y, z$ with $x + z = 2y$, since the Euclidean norm is strictly convex. By the lemma, the image of the sphere has no non-trivial 3AP. In Mathlib this is `Behrend.threeAPFree_image_sphere`, and it gives `Behrend.card_sphere_le_rothNumberNat`.

**Proposition (The regularity bound).** Let $0 < \varepsilon$ and let $G$ be a graph on a finite set $V$ with $l \le |V|$. Then $V$ has an $\varepsilon$-uniform equipartition with at least $l$ and at most $B(\varepsilon, l)$ parts.

*Proof idea.* If $|V| \le B(\varepsilon, l)$, the partition into single vertices works: it has $|V|$ parts, and each pair of single vertices is uniform. Otherwise, start from an equipartition with $k_0$ parts; it exists since $k_0 \le B(\varepsilon, l) < |V|$. The conditions $k_0 \ge 7$ and $4^{k_0} \varepsilon^5 > 100$ are the numerical hypotheses of the increment step of Section 7, and the condition $|P| \cdot 16^{|P|} \le |V|$ of that step holds because the number of parts stays below $M$. Each step either stops at a uniform partition or replaces $k$ parts by at most $s(k)$ parts and increases the energy by at least $\varepsilon^5/4$. The energy is at most $1$, so there are at most $\lfloor 4/\varepsilon^5 \rfloor + 1$ steps, and the final number of parts is at most $s(M) = M \cdot 4^M \le M \cdot 16^M$. $\square$

This is the proof of `szemeredi_regularity` in `Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma`. The bound facts are `SzemerediRegularity.le_initialBound`, `SzemerediRegularity.seven_le_initialBound`, `SzemerediRegularity.hundred_lt_pow_initialBound_mul`, `SzemerediRegularity.initialBound_le_bound` and `SzemerediRegularity.le_bound`.

**Lemma (Tripartite construction).** Let $m$ be odd, let $A = \mathbb{Z}/m\mathbb{Z}$, and let $S \subseteq A$ be 3AP-free. Then there is a locally linear graph on $3m$ vertices with $m|S|$ triangles. So $m \cdot r(A) \le \mathrm{RS}(3m)$.

*Proof.* Take three disjoint copies $X, Y, Z$ of $A$. For $x \in A$ and $a \in S$, let $T_{x,a}$ be the triangle with the vertices $x \in X$, $x + a \in Y$ and $x + 2a \in Z$. Let $G$ be the union of the edges of these triangles.

The triangles $T_{x,a}$ are edge-disjoint. An edge between $X$ and $Y$ determines $x$ and $x + a$, so $x$ and $a$. An edge between $Y$ and $Z$ determines $x + a$ and $x + 2a$, so $a$ and $x$. An edge between $X$ and $Z$ determines $x$ and $2a$, and $2$ is invertible in $A$ since $m$ is odd, so it determines $a$.

There is no other triangle. There is no edge inside a copy, so a triangle of $G$ has one vertex $x \in X$, one vertex $y \in Y$ and one vertex $z \in Z$. Then $y = x + a$, $z = y + b$ and $z = x + 2c$ with $a, b, c \in S$. So $a + b = 2c$, and since $S$ is 3AP-free, $a = c$ and then $b = c$. So the triangle is $T_{x,c}$.

Each edge of $G$ is in some $T_{x,a}$, and in no other triangle. So $G$ is locally linear, and its triangles are the $m|S|$ triangles $T_{x,a}$. $\square$

**Corollary.** For each $n \in \mathbb{N}$, $(2n + 1)\, r(n) \le \mathrm{RS}(6n + 3)$.

*Proof.* Let $S \subseteq \{0, \ldots, n - 1\}$ be 3AP-free with $|S| = r(n)$. Its image in $\mathbb{Z}/(2n + 1)\mathbb{Z}$ is 3AP-free. Indeed, for $a, b, c \in S$, the numbers $a + c$ and $2b$ are less than $2n + 1$, so $a + c \equiv 2b$ implies $a + c = 2b$. Apply the lemma with $m = 2n + 1$. $\square$

**Theorem (Lower bound for the Ruzsa-Szemerédi problem).** There are $c > 0$ and $n_0$ such that $\mathrm{RS}(n) \ge c\, n^2 e^{-4\sqrt{\log n}}$ for each $n \ge n_0$.

*Proof.* Let $n \ge 16$ and $N = \lfloor (n - 3)/6 \rfloor$. Then $6N + 3 \le n$, and $N \ge \frac{n - 8}{6} \ge \frac{n}{12}$ because $n \ge 16$. In particular $N \ge 1$.

By the monotonicity of $\mathrm{RS}$ and the corollary,
$$\mathrm{RS}(n) \ge \mathrm{RS}(6N + 3) \ge (2N + 1)\, r(N).$$
Here $2N + 1 \ge \frac{n - 8}{3} + 1 = \frac{n}{3} - \frac{5}{3} \ge \frac{n}{6}$ since $n \ge 10$. The theorem of Behrend of Section 3 gives $r(N) \ge N e^{-4\sqrt{\log N}}$. Since $1 \le N \le n$, $\log N \le \log n$, so $e^{-4\sqrt{\log N}} \ge e^{-4\sqrt{\log n}}$. Thus
$$\mathrm{RS}(n) \ge \frac{n}{6} \cdot \frac{n}{12} \cdot e^{-4\sqrt{\log n}} = \frac{n^2}{72} e^{-4\sqrt{\log n}}.$$
So $c = \frac{1}{72}$ and $n_0 = 16$ work. $\square$

The removal lemma gives the opposite bound $\mathrm{RS}(n) = o(n^2)$. So $\mathrm{RS}(n)/n^2$ tends to $0$, but more slowly than $n^{-\delta}$ for each $\delta > 0$.

::: mathlib
`ruzsaSzemerediNumberNat_asymptotic_lower_bound` · `Mathlib.Combinatorics.Extremal.RuzsaSzemeredi`

The statement is `(fun n ↦ n ^ 2 * exp (-4 * √(log n))) =O[atTop] fun n ↦ (ruzsaSzemerediNumberNat n : ℝ)`, with `n : ℕ` cast to `ℝ`. The proof goes through `rothNumberNat_le_ruzsaSzemerediNumberNat`, the corollary above, then `rothNumberNat_le_ruzsaSzemerediNumberNat'` for each $n$, and the explicit bound `ruzsaSzemerediNumberNat_lower_bound`, $(\frac{n}{3} - 2) N e^{-4\sqrt{\log N}} \le \mathrm{RS}(n)$ with $N = \lfloor (n - 3)/6 \rfloor$. The lemma for a general finite commutative ring in which $2$ is a unit is `addRothNumber_le_ruzsaSzemerediNumber`.

<?decl ruzsaSzemerediNumberNat_asymptotic_lower_bound?>
:::

### Examples

**Example 1 (A small locally linear graph).** Let $m = 5$ and $S = \{0, 1\} \subseteq \mathbb{Z}/5\mathbb{Z}$. The set $S$ is 3AP-free: the only sums $a + c$ are $0, 1, 2$, and $0 + 1 = 1$ is not $2 \cdot 0 = 0$ or $2 \cdot 1 = 2$. The construction gives a graph on $15$ vertices with $10$ triangles and $30$ edges, in which each edge lies in exactly one triangle. For comparison, $5$ disjoint triangles give only $5$ triangles on $15$ vertices.

**Example 2 (The corollary for small $n$).** For $n = 4$, the set $\{0, 1, 3\}$ shows $r(4) = 3$, so the corollary gives $\mathrm{RS}(27) \ge 9 \cdot 3 = 27$. A matching of triangles gives only $9$.

**Example 3 (The digit map).** Let $d = 2$, so $D = 3$, and let $m = 3$. The vectors of $\{0, 1\}^3$ with $\sum x_i^2 = 2$ are $(1, 1, 0)$, $(1, 0, 1)$ and $(0, 1, 1)$. Their images under $\varphi_3$ are $1 + 3 = 4$, $1 + 9 = 10$ and $3 + 9 = 12$. The set $\{4, 10, 12\}$ has no 3AP, since $4 + 12 = 16 \ne 20$, $4 + 10 = 14 \ne 24$ and $10 + 12 = 22 \ne 8$.

**Example 4 (The size of the regularity bound).** Let $\varepsilon = \frac{1}{2}$ and $l \le 7$. Then $\varepsilon^5 = \frac{1}{32}$ and $\log(3200)/\log 4 \approx 5.8$, so $k_0 = 7$. The number of iterations is $\lfloor 128 \rfloor = 128$. Already $s(7) = 7 \cdot 4^7 = 114688$, and $s(s(7))$ has more than $69000$ decimal digits. So $B(\frac{1}{2}, l)$ is a tower of exponentials of height about $128$.

### The library around it

- `mulRothNumber`: the multiplicative Roth number of a finset, an order homomorphism `Finset α →o ℕ` in a monoid.
- `mulRothNumber_spec`: there is a 3GP-free subset whose size is the multiplicative Roth number.
- `ThreeGPFree.le_mulRothNumber`: a 3GP-free subset of `t` has size at most `mulRothNumber t`.
- `Behrend.map`: the digit map $\varphi_d$ on `Fin n → ℕ`.
- `Behrend.map_eq_iff`: two vectors with digits below `d` have the same image if and only if the first digits agree and the images of the remaining digits agree.
- `SimpleGraph.LocallyLinear`: the predicate that the triangles are edge-disjoint and cover the edges.
- `ruzsaSzemerediNumberNat_le`: the trivial bound $\mathrm{RS}(n) \le \binom{n}{3}$.
- `SzemerediRegularity.initialBound`: the number $k_0(\varepsilon, l)$.
- `SzemerediRegularity.bound`: the number $B(\varepsilon, l)$ in `szemeredi_regularity`.

### Exercises

1. (A) Show that the triangles of a locally linear graph with $e$ edges number $e/3$, and deduce $\mathrm{RS}(n) \le \frac{1}{3}\binom{n}{2}$.
2. (A) Find the multiplicative Roth number of $\{1, 2, 4, 8\}$ in the monoid $\mathbb{N}$ with multiplication.
3. (A) Show that the digit map $\varphi_D$ is not injective on $\mathbb{N}^2$ for $D \ge 1$.
4. (B) Let $S$ be 3AP-free in an abelian group. Show that $2a = 2a'$ with $a, a' \in S$ implies $a = a'$, and give a proof of the edge-disjointness in the lemma that does not use that $m$ is odd.
5. (B) Use the construction with $S = \{0\}$ to show that the lemma includes the matching of triangles.
6. (B) Compute $k_0(\varepsilon, l)$ for $\varepsilon = \frac{1}{10}$ and $l = 1$.
7. (B) Show that the image of a 3AP-free set of $\{0, \ldots, n - 1\}$ in $\mathbb{Z}/m\mathbb{Z}$ is 3AP-free for each $m \ge 2n - 1$.
8. (C) Show that a graph on $n$ vertices in which each edge lies in exactly one triangle can be made triangle-free by the deletion of $\mathrm{RS}(n)$ edges, and use the removal lemma of Section 3 to prove $\mathrm{RS}(n) = o(n^2)$.
9. (C) Show that each 3AP-free subset of $\mathbb{Z}/m\mathbb{Z}$, for $m$ odd, gives a 3AP-free subset of $\{0, \ldots, m - 1\}$ of the same size, and deduce $r(\mathbb{Z}/m\mathbb{Z}) \le r(m)$.

### Notes and history

Ruzsa and Szemerédi posed the $(6, 3)$ problem: how many triples can a family of triples on $n$ points have if no six points carry three of the triples. They reduced it to the locally linear graphs of this section, proved the upper bound $o(n^2)$ with the regularity lemma, and proved the lower bound $n^{2 - o(1)}$ with the set of Behrend. The bound of the regularity lemma is of tower type, and Gowers showed that some tower type bound is necessary.

The source files list Yaël Dillies as the author of `Mathlib.Combinatorics.Extremal.RuzsaSzemeredi`, and Yaël Dillies and Bhavik Mehta as the authors of `Mathlib.Combinatorics.Additive.AP.Three.Behrend`, `Mathlib.Combinatorics.Additive.AP.Three.Defs` and `Mathlib.Combinatorics.SimpleGraph.Regularity.Bound`.

### Reference

<?reference?>
