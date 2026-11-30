---
title: Freiman homomorphisms and Roth in the integers
kind: theory
modules:
  - Mathlib.Combinatorics.Additive.FreimanHom
  - Mathlib.Combinatorics.SimpleGraph.Triangle.Counting
  - Mathlib.Combinatorics.Additive.Corner.Roth
  - Mathlib.Combinatorics.Additive.AP.Three.Defs
  - Mathlib.Combinatorics.Additive.Corner.Defs
explains:
  E3: [IsAddFreimanHom, SimpleGraph.triangle_counting, corners_theorem_nat, roth_3ap_theorem_nat]
  E2: [IsAddFreimanIso, isAddFreimanHom_one_iff, isAddFreimanHom_two, IsAddFreimanHom.comp, IsAddFreimanIso.isAddFreimanHom, Fin.isAddFreimanIso_Iic, Fin.isAddFreimanIso_Iio, ThreeAPFree.of_image, IsCornerFree.of_image, IsAddFreimanHom.threeAPFree, SimpleGraph.triangle_counting']
  E1: auto
lower:
  IsAddFreimanIso: "the API of the definition IsAddFreimanHom: the form that is a bijection and keeps the relations in both directions"
families: []
requires: [V30.C01, V30.C03, V03.C03, V03.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Freiman homomorphisms and Roth in the integers

### Overview

Section 3 of this chapter proves the corners theorem and the theorem of Roth for a finite abelian group $G$. A set $A \subseteq G$ with $|A| \ge \varepsilon|G|$ has a non-trivial three-term arithmetic progression when $|G|$ is large. The question for the integers is different: $\{0, 1, \dots, n - 1\}$ is not a group. This section passes from the groups to the integers, in the form that Mathlib uses.

The tool is a Freiman homomorphism, a map that keeps the additive relations of a fixed length. Arithmetic progressions of length $3$ and corners are defined by relations of length $2$: $a + c = b + b$ and $x_1 + y_2 = x_2 + y_1$. So a Freiman isomorphism of order $2$ moves 3AP-free sets to 3AP-free sets and corner-free sets to corner-free sets. The no wrap-around principle gives such an isomorphism between $\{0, \dots, n - 1\}$ and a subset of $\mathbb{Z}/(2n + 1)\mathbb{Z}$, because a sum of two numbers below $n$ is less than $2n + 1$.

The section also proves the triangle counting lemma in the form of Mathlib. The Mathlib form uses only the lower bound $2\varepsilon$ on each density.

### Definitions

**Definition (Freiman homomorphism).** Let $\alpha$ and $\beta$ be commutative monoids, let $A \subseteq \alpha$ and $B \subseteq \beta$, and let $n$ be a natural number. A map $f : \alpha \to \beta$ is a *Freiman homomorphism of order $n$ from $A$ to $B$* when $f(A) \subseteq B$ and, for all $a_1, \dots, a_n, b_1, \dots, b_n \in A$,
$$a_1 + \cdots + a_n = b_1 + \cdots + b_n \quad \text{implies} \quad f(a_1) + \cdots + f(a_n) = f(b_1) + \cdots + f(b_n).$$

::: mathlib
`IsAddFreimanHom` · `Mathlib.Combinatorics.Additive.FreimanHom`

`IsAddFreimanHom n A B f` is a structure with two fields: `mapsTo : Set.MapsTo f A B`, and `map_sum_eq_map_sum`, which takes two multisets `s` and `t` of `n` elements of `A` with `s.sum = t.sum` and gives `(s.map f).sum = (t.map f).sum`. Multisets replace the lists $a_1, \dots, a_n$, since the order of the terms does not matter. The multiplicative form `IsMulFreimanHom` comes first in the source.

<?decl IsAddFreimanHom?>
:::

The motivation is that a question about sums of $n$ terms sees only the relations with $n$ terms on each side. A Freiman homomorphism of order $n$ keeps exactly these relations.

The first properties are these. A Freiman homomorphism of order $0$ or of order $1$ is any map with $f(A) \subseteq B$, because the relation $a_1 = b_1$ gives $f(a_1) = f(b_1)$. The map $f$ is a homomorphism of order $2$ exactly when $a + b = c + d$ in $A$ gives $f(a) + f(b) = f(c) + f(d)$. If $f$ is a Freiman homomorphism of order $n$ from $A$ to $B$ and $g$ is one from $B$ to $C$, then $g \circ f$ is one from $A$ to $C$: a relation $\sum a_i = \sum b_i$ in $A$ gives $\sum f(a_i) = \sum f(b_i)$ with $f(a_i), f(b_i) \in B$, and then $\sum g(f(a_i)) = \sum g(f(b_i))$. Section 4 of this chapter proves that a homomorphism of order $n$ is one of order $m \le n$, when $\beta$ is cancellative.

**Definition (Freiman isomorphism).** A map $f$ is a *Freiman isomorphism of order $n$ from $A$ to $B$* when $f$ is a bijection from $A$ to $B$ and, for all $a_1, \dots, a_n, b_1, \dots, b_n \in A$, $\sum a_i = \sum b_i$ holds exactly when $\sum f(a_i) = \sum f(b_i)$.

::: mathlib
`IsAddFreimanIso` · `Mathlib.Combinatorics.Additive.FreimanHom`

`IsAddFreimanIso n A B f` has the fields `bijOn : Set.BijOn f A B` and the equivalence of the two equalities of sums. `IsAddFreimanIso.isAddFreimanHom` forgets the converse direction. The small orders have the forms `isAddFreimanHom_one_iff` and `isAddFreimanHom_two`, and composition is `IsAddFreimanHom.comp`.

<?decl IsAddFreimanIso?>
:::

### Theorems and proofs

**Lemma (No wrap-around).** Let $m \ge 1$ and $k, n$ be natural numbers with $mk \le n$. In $\mathbb{Z}/(n + 1)\mathbb{Z}$, let $I = \{\overline{0}, \overline{1}, \dots, \overline{k}\}$. The map $I \to \{0, 1, \dots, k\}$, $\overline{x} \mapsto x$ for $0 \le x \le k$, is a Freiman isomorphism of order $m$.

::: mathlib
`Fin.isAddFreimanIso_Iic` · `Mathlib.Combinatorics.Additive.FreimanHom`

`Fin.isAddFreimanIso_Iic (hm : m ≠ 0) (hkmn : m * k ≤ n) : IsAddFreimanIso m (Iic (k : Fin (n + 1))) (Iic k) val`. The form with the $k$ elements below $k$ is `Fin.isAddFreimanIso_Iio`, with the same hypotheses, and the proofs of this section use it with $m = 2$.

<?decl Fin.isAddFreimanIso_Iic?>
:::

*Proof.* Since $k \le mk \le n < n + 1$, the residues $\overline{0}, \dots, \overline{k}$ are distinct, and the map is a bijection. Let $x_1, \dots, x_m, y_1, \dots, y_m \in \{0, \dots, k\}$. Each sum $\sum x_i$ and $\sum y_i$ lies between $0$ and $mk \le n$. Two integers in $\{0, \dots, n\}$ are congruent modulo $n + 1$ exactly when they are equal. Thus $\sum \overline{x}_i = \sum \overline{y}_i$ in $\mathbb{Z}/(n + 1)\mathbb{Z}$ exactly when $\sum x_i = \sum y_i$ in $\mathbb{N}$. $\square$

**Theorem (Freiman homomorphisms reflect patterns).** Let $f$ be a Freiman homomorphism of order $2$ from $S \subseteq \alpha$ to $T \subseteq \beta$ that is injective on $S$.

1. If $A \subseteq S$ and $f(A)$ is 3AP-free, then $A$ is 3AP-free.
2. If $A \subseteq S \times S$ and $(f \times f)(A)$ is corner-free, then $A$ is corner-free.

::: mathlib
`ThreeAPFree.of_image` · `Mathlib.Combinatorics.Additive.AP.Three.Defs`

`ThreeAPFree.of_image (hf : IsAddFreimanHom 2 s t f) (hf' : Set.InjOn f s) (hAs : A ⊆ s) : ThreeAPFree (f '' A) → ThreeAPFree A`. The form for corners is `IsCornerFree.of_image`, with `A ⊆ s ×ˢ s` and the image `Prod.map f f '' A`. The form `IsAddFreimanHom.threeAPFree` pulls back the 3AP-freeness of all of $T$.

<?decl ThreeAPFree.of_image?>
:::

*Proof.* For 1, let $a, b, c \in A$ with $a + c = b + b$. The four terms are in $S$, so $f(a) + f(c) = f(b) + f(b)$. The three values are in $f(A)$, and $f(A)$ is 3AP-free, so $f(a) = f(b)$. Since $f$ is injective on $S$, $a = b$.

For 2, let $(x_1, y_1)$, $(x_1, y_2)$, $(x_2, y_1)$ be in $A$ with $x_1 + y_2 = x_2 + y_1$. The four coordinates are in $S$, so $f(x_1) + f(y_2) = f(x_2) + f(y_1)$. The points $(f(x_1), f(y_1))$, $(f(x_1), f(y_2))$ and $(f(x_2), f(y_1))$ are in $(f \times f)(A)$, so they form a corner there. That set is corner-free, so $f(x_1) = f(x_2)$, and $x_1 = x_2$ by injectivity. $\square$

**Theorem (Triangle counting lemma).** Let $G$ be a finite graph, let $\varepsilon$ be a real number, and let $s, t, u$ be pairwise disjoint sets of vertices. Suppose that each of the pairs $(s, t)$, $(s, u)$, $(t, u)$ is $\varepsilon$-uniform with edge density at least $2\varepsilon$. Then $G$ has at least
$$(1 - 2\varepsilon)\,\varepsilon^3\,|s|\,|t|\,|u|$$
triangles.

::: mathlib
`SimpleGraph.triangle_counting` · `Mathlib.Combinatorics.SimpleGraph.Triangle.Counting`

`triangle_counting (dst : 2 * ε ≤ G.edgeDensity s t) (ust : G.IsUniform ε s t) (hst : Disjoint s t) ... : (1 - 2 * ε) * ε ^ 3 * #s * #t * #u ≤ #(G.cliqueFinset 3)`, with the same three hypotheses for $(s, u)$ and $(t, u)$. A triangle is a $3$-clique, an element of `G.cliqueFinset 3`. The form `SimpleGraph.triangle_counting'` needs no disjointness and counts the triples $(x, y, z) \in s \times t \times u$ that span a triangle.

<?decl SimpleGraph.triangle_counting?>
:::

*Proof.* The idea is to fix $x \in s$ with many neighbours in $t$ and in $u$, and to count the edges between these neighbours.

Step 1: $0 < \varepsilon \le 1/2$. If one of $s, t, u$ is empty, the bound is $0$ and there is nothing to prove, so let the three sets be non-empty. If $\varepsilon \le 0$, the uniformity of $(s, t)$ with $s' = s$ and $t' = t$ gives $|d(s, t) - d(s, t)| < \varepsilon \le 0$, which is false. Thus $\varepsilon > 0$, and $2\varepsilon \le d(s, t) \le 1$ gives $\varepsilon \le 1/2$.

Step 2: few bad vertices. For $x \in s$, let $N_t(x)$ be the set of neighbours of $x$ in $t$. Let $X_t$ be the set of $x \in s$ with $|N_t(x)| < (d(s, t) - \varepsilon)|t|$. The number of edges between $X_t$ and $t$ is $\sum_{x \in X_t} |N_t(x)| \le |X_t|\,|t|\,(d(s, t) - \varepsilon)$. If $X_t$ is non-empty, this gives $d(X_t, t) \le d(s, t) - \varepsilon$. Suppose that $|X_t| > \varepsilon|s|$. Then $X_t$ is non-empty, and the uniformity of $(s, t)$ with $s' = X_t$ and $t' = t$, which has $|t| \ge \varepsilon|t|$, gives $|d(X_t, t) - d(s, t)| < \varepsilon$. This contradicts $d(X_t, t) \le d(s, t) - \varepsilon$. Thus $|X_t| \le \varepsilon|s|$. In the same way, the set $X_u$ of $x \in s$ with $|N_u(x)| < (d(s, u) - \varepsilon)|u|$ has $|X_u| \le \varepsilon|s|$.

Step 3: each good vertex is in many triples. Let $x \in s \setminus (X_t \cup X_u)$. Then $|N_t(x)| \ge (d(s, t) - \varepsilon)|t| \ge \varepsilon|t|$, and in the same way $|N_u(x)| \ge \varepsilon|u|$. By the uniformity of $(t, u)$, $d(N_t(x), N_u(x)) > d(t, u) - \varepsilon \ge \varepsilon$. So the number of edges $yz$ with $y \in N_t(x)$ and $z \in N_u(x)$ is at least
$$\varepsilon\,|N_t(x)|\,|N_u(x)| \ge \varepsilon \cdot \varepsilon|t| \cdot \varepsilon|u| = \varepsilon^3|t||u|.$$
Each such edge gives a triple $(x, y, z)$ of pairwise adjacent vertices.

Step 4: the sum. The good vertices number at least $|s| - 2\varepsilon|s| = (1 - 2\varepsilon)|s|$, by Step 2. The triples of Step 3 for distinct $x$ are distinct. So the set $T$ of triples $(x, y, z) \in s \times t \times u$ with $x \sim y$, $x \sim z$, $y \sim z$ has $|T| \ge (1 - 2\varepsilon)\varepsilon^3|s||t||u|$.

Step 5: from triples to triangles. The map $(x, y, z) \mapsto \{x, y, z\}$ sends $T$ to the set of triangles of $G$. It is injective: since $s$, $t$, $u$ are pairwise disjoint, $x$ is the only element of $\{x, y, z\}$ in $s$, $y$ the only one in $t$ and $z$ the only one in $u$. So $G$ has at least $|T|$ triangles. $\square$

Steps 1 to 4 do not use the disjointness, and they are the form `SimpleGraph.triangle_counting'`.

**Theorem (Corners theorem in $\mathbb{N}$).** Let $\varepsilon > 0$, and let $n \ge N_0$, where $N_0$ is the bound of the corners theorem of Section 3 of this chapter for $\varepsilon/9$. If $A \subseteq \{0, \dots, n - 1\}^2$ and $|A| \ge \varepsilon n^2$, then $A$ has a corner $(x, y)$, $(x, y + d)$, $(x + d, y)$ with $d \ne 0$.

::: mathlib
`corners_theorem_nat` · `Mathlib.Combinatorics.Additive.Corner.Roth`

`corners_theorem_nat (hε : 0 < ε) (hn : cornersTheoremBound (ε / 9) ≤ n) (A : Finset (ℕ × ℕ)) (hAn : A ⊆ range n ×ˢ range n) (hAε : ε * n ^ 2 ≤ #A) : ¬IsCornerFree (A : Set (ℕ × ℕ))`. A corner in `ℕ × ℕ` has $x_1 + y_2 = x_2 + y_1$, and $d$ may be negative in this form. Mathlib uses `Fin (2 * n + 1)` as the group.

<?decl corners_theorem_nat?>
:::

*Proof.* The bound $N_0$ is at least $1$, so $n \ge 1$. Suppose that $A$ is corner-free. Let $N = 2n + 1$ and let $G = \mathbb{Z}/N\mathbb{Z}$, a finite abelian group with $N$ elements. Let $\iota : \mathbb{N} \to G$ be the reduction modulo $N$, and let $S = \{0, \dots, n - 1\}$.

The reduction $\iota$ is injective on $S$, since $n - 1 < N$. The proof needs to move the corner-freeness from $A$ to its image, so it uses the inverse of $\iota$. The lemma on no wrap-around with $m = 2$, $k = n - 1$ and $2n$ in the place of $n$ applies, since $2(n - 1) \le 2n$. It says that the inverse map $\iota(S) \to S$ is a Freiman isomorphism of order $2$. In particular it is an injective Freiman homomorphism of order $2$. Apply part 2 of the theorem on patterns to this inverse, with $\iota(S)$ in the place of $S$ and $(\iota \times \iota)(A)$ in the place of $A$. Its image is $A$, which is corner-free. Thus $A' = (\iota \times \iota)(A)$ is corner-free in $G \times G$.

The map $\iota \times \iota$ is injective on $S \times S$, so $|A'| = |A| \ge \varepsilon n^2$. Since $n \ge 1$, $N = 2n + 1 \le 3n$, so $N^2 \le 9n^2$ and
$$\frac{\varepsilon}{9} N^2 \le \varepsilon n^2 \le |A'|.$$
Also $|G| = N \ge n \ge N_0$. The corners theorem of Section 3, `corners_theorem`, with $\varepsilon/9$, says that $A'$ has a non-trivial corner. This contradicts the corner-freeness of $A'$. $\square$

**Theorem (Roth in $\mathbb{N}$).** Let $\varepsilon > 0$, and let $n \ge N_0$, where $N_0$ is the bound of the corners theorem of Section 3 for $\varepsilon/3$. If $A \subseteq \{0, \dots, n - 1\}$ and $|A| \ge \varepsilon n$, then $A$ has three elements $a < b < c$ with $a + c = 2b$.

::: mathlib
`roth_3ap_theorem_nat` · `Mathlib.Combinatorics.Additive.Corner.Roth`

`roth_3ap_theorem_nat (ε : ℝ) (hε : 0 < ε) (hG : cornersTheoremBound (ε / 3) ≤ n) (A : Finset ℕ) (hAn : A ⊆ range n) (hAε : ε * n ≤ #A) : ¬ThreeAPFree (A : Set ℕ)`.

<?decl roth_3ap_theorem_nat?>
:::

*Proof.* As in the corners theorem, $n \ge 1$. Suppose that $A$ is 3AP-free. Let $N = 2n + 1$, $G = \mathbb{Z}/N\mathbb{Z}$ and $\iota$ the reduction modulo $N$. By the lemma on no wrap-around with $m = 2$, $k = n - 1$ and $2n$ in the place of $n$, the inverse of $\iota$ on $\iota(\{0, \dots, n - 1\})$ is an injective Freiman homomorphism of order $2$. Part 1 of the theorem on patterns, applied to it, shows that $A' = \iota(A)$ is 3AP-free in $G$. The map $\iota$ is injective on $\{0, \dots, n - 1\}$, so $|A'| = |A| \ge \varepsilon n$. Since $N \le 3n$,
$$\frac{\varepsilon}{3} N \le \varepsilon n \le |A'|.$$
Also $|G| = N \ge N_0$. The theorem of Roth for groups in Section 3, `roth_3ap_theorem`, with $\varepsilon/3$, says that $A'$ is not 3AP-free. This is a contradiction. Thus $A$ has $a, b, c$ with $a + c = 2b$ and $a \ne b$. Then $a \ne c$, since $a = c$ gives $a = b$. Order $a, c$ so that $a < c$. Then $a < b < c$. $\square$

### Examples

**Example (Affine maps).** Let $c, e \in \mathbb{Z}$ and $f(x) = cx + e$ on $\mathbb{Z}$. For $a_1, \dots, a_n, b_1, \dots, b_n$ with $\sum a_i = \sum b_i$,
$$\sum f(a_i) = c \sum a_i + ne = c \sum b_i + ne = \sum f(b_i).$$
So $f$ is a Freiman homomorphism of each order from $\mathbb{Z}$ to $\mathbb{Z}$. It is not a group homomorphism when $e \ne 0$. If $c \ne 0$, then $f$ is a Freiman isomorphism of each order onto its image, since $\sum f(a_i) = \sum f(b_i)$ gives $c \sum a_i = c \sum b_i$.

**Example (Reduction modulo $5$).** Let $A = \{0, 1, 2, 3, 4\} \subseteq \mathbb{Z}$, and let $\iota : \mathbb{Z} \to \mathbb{Z}/5\mathbb{Z}$ be the reduction. It is a group homomorphism, so it is a Freiman homomorphism of each order from $A$ to $\mathbb{Z}/5\mathbb{Z}$, and it is a bijection. It is not a Freiman isomorphism of order $2$: $\overline{1} + \overline{4} = \overline{0} + \overline{0}$, but $1 + 4 \ne 0 + 0$. The no wrap-around lemma with $m = 2$ and $n = 4$ allows $k \le 2$. The set $\{0, 1, 4\}$ is 3AP-free in $\mathbb{Z}$, but its image is not, since $\overline{1} + \overline{4} = \overline{0} + \overline{0}$. This is why the proofs above use $\mathbb{Z}/(2n + 1)\mathbb{Z}$ and not $\mathbb{Z}/n\mathbb{Z}$.

**Example (Complete tripartite graphs).** Let $G$ be the complete tripartite graph with parts $s, t, u$ of size $a$. Each pair of parts has density $1$, and each pair of subsets of two parts has density $1$, so each pair is $\varepsilon$-uniform for each $\varepsilon > 0$. For $0 < \varepsilon \le 1/2$, the counting lemma gives at least $(1 - 2\varepsilon)\varepsilon^3 a^3$ triangles. The true number is $a^3$. The lemma is far from sharp here.

**Example (A large corner-free set).** Let $A = \{(x, y) : x + y = n - 1\} \subseteq \{0, \dots, n - 1\}^2$. A corner $(x, y)$, $(x, y + d)$, $(x + d, y)$ in $A$ has $x + y = x + y + d$, so $d = 0$. Thus $A$ is corner-free with $n$ elements. The corners theorem in $\mathbb{N}$ shows that $|A| < \varepsilon n^2$ for $n$ large, and indeed $n < \varepsilon n^2$ when $n > 1/\varepsilon$.

**Example (Digits $0$ and $1$ in base $3$).** Let $A_k$ be the set of integers in $\{0, \dots, 3^k - 1\}$ whose digits in base $3$ are all $0$ or $1$. Then $|A_k| = 2^k$. Let $a, b, c \in A_k$ with $a + c = 2b$. The sum $a + c$ has no carries, since each digit sum is at most $2$, and $2b$ has the digits $2b_i$. So $a_i + c_i = 2b_i$ for each digit, and with $a_i, b_i, c_i \in \{0, 1\}$ this gives $a_i = b_i = c_i$. Thus $A_k$ is 3AP-free. Its density $(2/3)^k$ tends to $0$, as the theorem of Roth in $\mathbb{N}$ requires.

### The library around it

The module `Mathlib.Combinatorics.Additive.FreimanHom` defines `IsMulFreimanHom`, `IsAddFreimanHom`, `IsMulFreimanIso` and `IsAddFreimanIso`. It proves the closure properties: `IsAddFreimanHom.comp` for composition, the identity `isAddFreimanHom_id`, the constants `isAddFreimanHom_const`, and the change of order `IsAddFreimanHom.mono` of Section 4. It ends with the no wrap-around lemmas `Fin.isAddFreimanIso_Iic` and `Fin.isAddFreimanIso_Iio`.

The forward forms of the transfer of patterns are `ThreeAPFree.image` and `IsCornerFree.image`, and `IsAddFreimanIso.threeAPFree_congr` says that a Freiman isomorphism of order $2$ keeps 3AP-freeness in both directions. `IsAddFreimanHom.addRothNumber_mono` compares the Roth numbers of two finsets.

The module `Mathlib.Combinatorics.SimpleGraph.Triangle.Counting` has the two forms of the counting lemma. The module `Mathlib.Combinatorics.Additive.Corner.Roth` has `corners_theorem`, `corners_theorem_nat`, `roth_3ap_theorem`, `roth_3ap_theorem_nat` and the bound `cornersTheoremBound`.

### Exercises

1. (A) Show that the map $x \mapsto x \bmod 2$ from $\mathbb{Z}$ to $\mathbb{Z}/2\mathbb{Z}$ is a Freiman homomorphism of order $2$ from $\{0, 1, 2, 3\}$, and that it is not injective there.
2. (A) Let $f$ be a Freiman isomorphism of order $2$ from $A$ to $B$. Show that $A$ is 3AP-free exactly when $B$ is 3AP-free.
3. (B) Show that a Freiman homomorphism of order $2$ from a set $A \subseteq \mathbb{Z}$ to $\mathbb{Z}$ maps each arithmetic progression $a, a + d, \dots, a + (r - 1)d$ in $A$ to an arithmetic progression. Hint: use $(a + jd) + (a + (j + 2)d) = 2(a + (j + 1)d)$.
4. (B) In the no wrap-around lemma, show that the hypothesis $mk \le n$ cannot be replaced by $mk \le n + 1$. Hint: take $m = 2$, $k = 2$ and $n = 3$.
5. (B) Let $G$ be the graph with vertex set $s \cup t \cup u$, three disjoint sets of size $a$, and with all edges between $s$ and $t$ and between $s$ and $u$, and no edges between $t$ and $u$. Show that $G$ has no triangle, and find the hypothesis of the triangle counting lemma that fails.
6. (B) Let $A \subseteq \{0, \dots, n - 1\}$ be 3AP-free, and let $B$ be the set of $(x, y) \in \{0, \dots, 2n - 1\}^2$ with $x \ge y$ and $x - y \in A$. Show that $B$ is corner-free and has at least $n|A|$ elements. Deduce a form of the theorem of Roth in $\mathbb{N}$ from the corners theorem in $\mathbb{N}$, with a worse constant.
7. (B) Let $n \ge 1$. Show that a 3AP-free set $A \subseteq \{0, \dots, n - 1\}$ has a 3AP-free image in $\mathbb{Z}/(2n - 1)\mathbb{Z}$. Use this to prove the theorem of Roth in $\mathbb{N}$ with $\varepsilon/2$ in the place of $\varepsilon/3$, when $2n - 1$ is at least the bound of the corners theorem for $\varepsilon/2$.

### Notes and history

The homomorphisms carry the name of Freiman, and the textbook of Tao and Vu, *Additive Combinatorics*, treats them. The no wrap-around argument is the standard way to pass between $\mathbb{Z}/N\mathbb{Z}$ and the integers. The triangle counting lemma and the deduction of the corners theorem and of the theorem of Roth from the removal lemma follow the argument of Ruzsa and Szemerédi, as in Section 3.

### Reference

<?reference?>
