---
title: The selection theorem of Michael
kind: theory
modules:
  - Mathlib.Topology.Semicontinuity.Michael
explains:
  E3: [LowerHemicontinuous.exists_continuous_selection]
  E2: [HasOpenLowerSections.exists_continuous_selection]
  E1: auto
lower:
  HasOpenLowerSections.exists_continuous_selection: "the first step of the proof of LowerHemicontinuous.exists_continuous_selection, for correspondences with open lower sections"
families: []
requires: [V04, V13.C01, V13.C02, V13.C05, V13.C07, V13.C08]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The selection theorem of Michael

### Overview

A correspondence $F$ from a space $X$ to a space $E$ assigns to each point $x$ a set $F(x) \subseteq E$. A selection of $F$ is a function $f$ with $f(x) \in F(x)$ for each $x$. The axiom of choice gives a selection when each $F(x)$ is nonempty. The question of this section is when there is a continuous selection. Such questions come up in the extension of functions, in economics, where $F(x)$ is a set of admissible choices, and in the theory of fixed points of correspondences.

The selection theorem of Michael gives a clear answer. Let $X$ be paracompact and normal, let $E$ be a complete metrizable locally convex space, such as a Banach space, and let $F$ be lower hemicontinuous with nonempty closed convex values. Then $F$ has a continuous selection. Each hypothesis is needed, and the examples show why.

The proof has two parts. The first part treats correspondences with open lower sections: there a partition of unity glues constant local choices, and convexity keeps the glued value in $F(x)$. The second part approximates $F$ by such correspondences and takes a uniform limit of approximate selections. The completeness of $E$ gives the limit, and the closedness of $F(x)$ keeps the limit in $F(x)$.

The section uses the hemicontinuity of Section 5, the partitions of unity of Chapter 8, Section 3, and the uniform convergence of Chapter 7. It also uses convex sets and topological vector spaces over $\mathbb{R}$, which are outside the subject of this volume.

### Definitions

Let $X$ be a topological space and $E$ a real topological vector space. For sets $A, B \subseteq E$, write $A + B = \{a + b : a \in A, b \in B\}$ and $-A = \{-a : a \in A\}$. A set $V$ is symmetric if $V = -V$.

**Definition (Open lower sections, open graph).** A correspondence $F$ from $X$ to $E$ has open lower sections if for each $y \in E$ the set $\{x \in X : y \in F(x)\}$ is open in $X$. It has an open graph if the set $\{(x, y) : y \in F(x)\}$ is open in $X \times E$.

An open graph gives open lower sections: the lower section at $y$ is the preimage of the graph under the continuous map $x \mapsto (x, y)$. Section 5 defines lower hemicontinuity: $F$ is lower hemicontinuous if for each open $u \subseteq E$ the set $\{x : F(x) \cap u \ne \emptyset\}$ is open. Open lower sections imply lower hemicontinuity (`HasOpenLowerSections.lowerHemicontinuous`), since the set $\{x : F(x) \cap u \ne \emptyset\}$ is the union of the lower sections at the points of $u$. A continuous map $g$ gives the lower hemicontinuous correspondence $x \mapsto \{g(x)\}$: if $g(x) \in u$, then $g(x') \in u$ for $x'$ near $x$.

The library writes these notions as `HasOpenLowerSections F`, `HasOpenCGraph F` and `LowerHemicontinuous F`, for `F : α → Set β`.

### Theorems and proofs

The first lemma is the case of open lower sections. It needs no completeness and no closedness.

**Lemma.** Let $X$ be paracompact and normal, and let $F$ have open lower sections and nonempty convex values. Then $F$ has a continuous selection.

*Proof.* For each $x \in X$, choose $y_x \in F(x)$. The set $U_x = \{x' : y_x \in F(x')\}$ is open, since $F$ has open lower sections, and it contains $x$. So the sets $U_x$ cover $X$. By the existence theorem for partitions of unity of Chapter 8, Section 3, there is a partition of unity $(\rho_x)_{x \in X}$ subordinate to this cover: $\rho_x \ge 0$ is continuous, its support lies in $U_x$, the supports form a locally finite family, and $\sum_x \rho_x = 1$. Define
$$h(x') = \sum_{x \in X} \rho_x(x')\, y_x .$$
Near each point only finitely many $\rho_x$ are nonzero, so $h$ is locally a finite sum of continuous maps, and so it is continuous. Fix $x'$. If $\rho_x(x') \ne 0$, then $x' \in U_x$, so $y_x \in F(x')$. So $h(x')$ is a convex combination of points of $F(x')$, and it lies in $F(x')$ since $F(x')$ is convex. $\square$

::: mathlib
`HasOpenLowerSections.exists_continuous_selection` · `Mathlib.Topology.Semicontinuity.Michael`

The lemma with `[NormalSpace α] [ParacompactSpace α]`, a real module `β` with `[ContinuousSMul ℝ β] [ContinuousAdd β]`, and the hypotheses `HasOpenLowerSections f`, nonempty values and `Convex ℝ (f x)`. The library proof is the one above, with `PartitionOfUnity.exists_isSubordinate` and `Convex.finsum_mem`.

<?decl HasOpenLowerSections.exists_continuous_selection?>
:::

The next lemma makes a lower hemicontinuous correspondence into one with an open graph, by a sum with an open correspondence.

**Lemma.** Let $F$ be lower hemicontinuous, and let $G$ have an open graph. Then $F + G : x \mapsto F(x) + G(x)$ has an open graph.

*Proof.* Let $b \in F(x) + G(x)$, so $b = y + z$ with $y \in F(x)$ and $z \in G(x)$. The graph of $G$ is open, so there are open sets $W \ni x$ and $O \ni z$ with $W \times O$ in the graph of $G$. The map $(y', b') \mapsto b' - y'$ is continuous and sends $(y, b)$ to $z \in O$. So there are open sets $U \ni y$ and $U' \ni b$ with $b' - y' \in O$ for $y' \in U$ and $b' \in U'$. The set $A = \{x' : F(x') \cap U \ne \emptyset\}$ is open by lower hemicontinuity, and it contains $x$. Let $x' \in A \cap W$ and $b' \in U'$. Choose $y' \in F(x') \cap U$, and put $z' = b' - y'$. Then $z' \in O$ and $x' \in W$, so $z' \in G(x')$. So $b' = y' + z' \in F(x') + G(x')$. The open set $(A \cap W) \times U'$ contains $(x, b)$ and lies in the graph of $F + G$. $\square$

**Lemma (Refinement).** Let $X$ be paracompact and normal, and let $F$ be lower hemicontinuous with convex values. Let $V, W \subseteq E$ be open and convex, with $V$ symmetric and $0 \in W$. Let $g$ be continuous with $g(x) \in F(x) + V$ for each $x$. Then there is a continuous $h$ with $h(x) \in F(x) + W$ and $h(x) - g(x) \in V$ for each $x$.

*Proof.* Let $\Phi(x) = (F(x) + W) \cap (g(x) + V)$. A continuous selection of $\Phi$ is the required $h$. The sum and the intersection of convex sets are convex, so $\Phi(x)$ is convex. It is nonempty: write $g(x) = a + v$ with $a \in F(x)$ and $v \in V$. Then $g(x) - v = a + 0 \in F(x) + W$, and $g(x) - v \in g(x) + V$ since $V$ is symmetric. The constant correspondence $x \mapsto W$ has the open graph $X \times W$, and so does $x \mapsto V$. By the last lemma, $x \mapsto F(x) + W$ and $x \mapsto \{g(x)\} + V$ have open graphs. The intersection of two open sets is open, so $\Phi$ has an open graph, and so it has open lower sections. The first lemma gives $h$. $\square$

The last tool is a good basis of neighbourhoods of $0$ in $E$.

**Lemma.** Let $E$ be a real locally convex space with a countable basis of neighbourhoods of $0$. Then there are open convex symmetric sets $V_0 \supseteq V_1 \supseteq \dots$ that form a basis of neighbourhoods of $0$, with $V_{n+1} + V_{n+1} \subseteq V_n$ for each $n$.

*Proof.* Local convexity gives a countable basis $(U_n)$ of open convex neighbourhoods of $0$. Replace $U_n$ by $U_n \cap (-U_n)$: it is still open, convex and a neighbourhood of $0$, and now it is symmetric. Put $V_0 = U_0$ and $V_{n+1} = \frac{1}{2}(V_n \cap U_{n+1})$. Scaling by $\frac{1}{2}$ is a homeomorphism, so each $V_n$ is open, convex, symmetric and contains $0$. For $a, b \in V_{n+1}$, write $a = v/2$ and $b = w/2$ with $v, w \in V_n$. Then $a + b = \frac{1}{2}v + \frac{1}{2}w \in V_n$ by convexity. A convex set $U$ with $0 \in U$ contains $\frac{1}{2}U$, so $V_{n+1} \subseteq U_{n+1}$ and $V_{n+1} \subseteq V_n$. Since $V_n \subseteq U_n$, the $V_n$ form a basis. $\square$

**Theorem (Selection theorem of Michael).** Let $X$ be a paracompact normal space, and let $E$ be a real locally convex space that is complete and has a countable basis of neighbourhoods of $0$. Let $F$ be a lower hemicontinuous correspondence from $X$ to $E$ such that each $F(x)$ is nonempty, convex and closed. Then there is a continuous map $f : X \to E$ with $f(x) \in F(x)$ for each $x \in X$.

*Proof.* Take the sets $V_n$ of the last lemma. The idea is to build continuous maps $h_n$ with $h_n(x) \in F(x) + V_n$ and $h_{n+1}(x) - h_n(x) \in V_n$, and to take their limit.

*Step 1: the first approximation.* The correspondence $x \mapsto F(x) + V_0$ has an open graph by the second lemma, so it has open lower sections. Its values are convex and nonempty. The first lemma gives a continuous $h_0$ with $h_0(x) \in F(x) + V_0$.

*Step 2: the induction.* Let $h_n$ be continuous with $h_n(x) \in F(x) + V_n$. Apply the refinement lemma with $g = h_n$, $V = V_n$ and $W = V_{n+1}$. It gives a continuous $h_{n+1}$ with $h_{n+1}(x) \in F(x) + V_{n+1}$ and $h_{n+1}(x) - h_n(x) \in V_n$.

*Step 3: the sequence is uniformly Cauchy.* Claim: for all $k$, $m$, $x$ and all $j \ge k + 1$, $h_{j+m}(x) - h_j(x) \in V_k$. The proof is by induction on $m$, for all $k$ and $j$ at once. For $m = 0$ the difference is $0 \in V_k$. For the step, write
$$h_{j+1+m}(x) - h_j(x) = \big(h_{j+1}(x) - h_j(x)\big) + \big(h_{j+1+m}(x) - h_{j+1}(x)\big).$$
The first term is in $V_j \subseteq V_{k+1}$, since $j \ge k + 1$. The second term is in $V_{k+1}$ by the induction hypothesis for $k + 1$ and $j + 1 \ge k + 2$. So the sum is in $V_{k+1} + V_{k+1} \subseteq V_k$. Since $V_k$ is symmetric, $h_i(x) - h_j(x) \in V_k$ for all $i, j \ge k + 1$ and all $x$. The sets $\{(a, b) : b - a \in V_k\}$ form a basis of the uniform structure of $E$, so the sequence $(h_n)$ is uniformly Cauchy on $X$.

*Step 4: the limit is a continuous selection.* For each $x$, the sequence $(h_n(x))$ is Cauchy in the complete space $E$, so it has a limit $f(x)$. A uniformly Cauchy sequence converges uniformly to its pointwise limit, and a uniform limit of continuous maps is continuous (Chapter 7). So $f$ is continuous. It remains to show $f(x) \in F(x)$. Suppose not. The set $F(x)$ is closed, so some $V_n$ has $(f(x) + V_n) \cap F(x) = \emptyset$. Choose $m \ge n + 1$ with $h_m(x) - f(x) \in V_{n+1}$. Write $h_m(x) = a + v$ with $a \in F(x)$ and $v \in V_m \subseteq V_{n+1}$. Then
$$a = f(x) + \big(h_m(x) - f(x)\big) - v \in f(x) + V_{n+1} + V_{n+1} \subseteq f(x) + V_n,$$
since $V_{n+1}$ is symmetric. This contradicts the choice of $n$. So $f(x) \in F(x)$. $\square$

::: mathlib
`LowerHemicontinuous.exists_continuous_selection` · `Mathlib.Topology.Semicontinuity.Michael`

The theorem for `f : α → Set β` with `[NormalSpace α] [ParacompactSpace α]` and a uniform additive group `β` with `[ContinuousSMul ℝ β] [LocallyConvexSpace ℝ β] [FirstCountableTopology β] [CompleteSpace β]`: these classes say that $\beta$ is a Fréchet space. The hypotheses are `LowerHemicontinuous f`, nonempty values, `Convex ℝ (f x)` and `IsClosed (f x)`. The library proof follows the four steps above, with the basis of `exists_nhds_hasAntitoneBasis_absConvex_open_add_closure_subset` and the identity `IsClosed.iInter_closure_add_right_eq` for the last step.

<?decl LowerHemicontinuous.exists_continuous_selection?>
:::

The four hypotheses on $F$ are all needed. Without lower hemicontinuity a jump can occur, as in the first counterexample below. Without convexity the glued value of the first lemma can leave $F(x)$, as in the second counterexample. Without closedness the limit of Step 4 can leave $F(x)$. Paracompactness gives the partitions of unity of the first lemma, and completeness gives the limit of Step 4.

### Examples

**Example (An extension theorem).** Let $X$ be a metric space, so paracompact and normal (Chapter 8). Let $A \subseteq X$ be closed and let $g : A \to [a, b]$ be continuous. Define $F(x) = \{g(x)\}$ for $x \in A$ and $F(x) = [a, b]$ for $x \notin A$. The values are nonempty, convex and closed in $\mathbb{R}$. The correspondence is lower hemicontinuous. Let $u$ be open, and let $F(x) \cap u \ne \emptyset$. If $x \notin A$, then $X \setminus A$ is an open neighbourhood of $x$ on which $F = [a, b]$ meets $u$. If $x \in A$, then $g(x) \in u$. By continuity of $g$ there is an open $N \ni x$ with $g(x') \in u$ for $x' \in N \cap A$. For $x' \in N \setminus A$, $F(x') = [a, b]$ contains $g(x) \in u$. So $F(x') \cap u \ne \emptyset$ on $N$. The theorem gives a continuous $f : X \to \mathbb{R}$ with $f = g$ on $A$ and values in $[a, b]$. This is the extension theorem of Tietze for metric spaces, proved in Chapter 8, Section 2 for all normal spaces.

**Example (A strict insertion).** Let $X$ be paracompact and normal, let $l : X \to \mathbb{R}$ be upper semicontinuous and $u : X \to \mathbb{R}$ lower semicontinuous, with $l(x) < u(x)$ for each $x$. Let $F(x) = (l(x), u(x))$, an open interval. The lower section at $y$ is $\{x : l(x) < y\} \cap \{x : y < u(x)\}$. Both sets are open by the definitions of semicontinuity in Section 5. So $F$ has open lower sections and nonempty convex values. The first lemma gives a continuous $f$ with $l < f < u$. For example, let $X = \mathbb{R}$, $l(x) = \lfloor x \rfloor$ and $u(x) = \lceil x \rceil + 1$, the floor and the ceiling. The floor is upper semicontinuous and the ceiling is lower semicontinuous, and $l < u$. Here $f(x) = x + 1/2$ is a continuous function strictly between them. The values of $F$ are not closed, so the theorem does not apply, but the lemma does.

**Counterexample (Lower hemicontinuity is needed).** Let $X = [-1, 1]$ and $F(x) = \{-1\}$ for $x < 0$, $F(0) = [-1, 1]$ and $F(x) = \{1\}$ for $x > 0$. The values are nonempty, convex and closed. A selection $f$ has $f = -1$ on $[-1, 0)$ and $f = 1$ on $(0, 1]$, so it is not continuous at $0$. The correspondence is not lower hemicontinuous at $0$: the open set $u = (-1/2, 1/2)$ meets $F(0)$, but it does not meet $F(x)$ for any $x \ne 0$. It is upper hemicontinuous, so the other half of hemicontinuity does not help.

**Counterexample (Convexity is needed).** Let $X = D$ be the closed unit disc of $\mathbb{R}^2$ and $E = \mathbb{R}^2$. Let $F(x) = \{x\}$ for $|x| = 1$ and $F(x) = S^1$, the unit circle, for $|x| < 1$. The values are nonempty and closed, and $S^1$ is not convex. The correspondence is lower hemicontinuous. At an interior point $x$, the open disc is a neighbourhood on which $F = S^1$. At a point $x$ of the circle, let $u$ be open with $x \in u$. Near $x$ a point $x'$ of the circle has $F(x') = \{x'\} \subseteq u$, and an interior point has $F(x') = S^1$, which meets $u$ at $x$. A continuous selection would be a continuous map $f : D \to S^1$ with $f(x) = x$ on $S^1$, that is a retraction of the disc onto its boundary. No such retraction exists, by the theorem of Brouwer from algebraic topology (Volume 27). With the convex values $F(x) = D$ for $|x| < 1$, the identity map is a selection.

### The library around it

The module `Mathlib.Topology.Semicontinuity.Michael` holds the two selection results and the lemma on sums.

- `HasOpenLowerSections.exists_continuous_selection`: a correspondence with open lower sections and nonempty convex values, on a paracompact normal space, has a continuous selection.
- `LowerHemicontinuous.exists_continuous_selection`: the selection theorem of Michael, for a Fréchet target.
- `LowerHemicontinuous.hasOpenCGraph_of_add_hasOpenCGraph`: the sum of a lower hemicontinuous correspondence and a correspondence with an open graph has an open graph.

The notions of the hypotheses are in `Mathlib.Topology.Semicontinuity.Defs` and `Mathlib.Topology.Semicontinuity.Hemicontinuity`, which Section 5 describes. The characterization `lowerHemicontinuous_iff_isOpen_inter_nonempty` is the form of lower hemicontinuity that the proofs above use. Partitions of unity are in `Mathlib.Topology.PartitionOfUnity`, with the existence theorem `PartitionOfUnity.exists_isSubordinate`.

### Exercises

1. (A) Show that a correspondence with an open graph has open lower sections.
2. (A) Let $g : X \to E$ be continuous. Show that $x \mapsto \{g(x)\}$ is lower hemicontinuous, and that its only continuous selection is $g$.
3. (A) Let $F(x) = [-|x|, |x|]$ on $\mathbb{R}$. Show that $F$ is lower hemicontinuous, and give two different continuous selections.
4. (B) Let $X$ be paracompact and normal, and let $u, v : X \to \mathbb{R}$ be lower semicontinuous and upper semicontinuous with $v < u$. Use the first lemma to find a continuous $f$ with $v < f < u$.
5. (B) Show that the sets $V_n$ of the lemma on bases satisfy $V_{n+1} + V_{n+2} + \dots + V_{n+k} \subseteq V_n$ for each $k \ge 1$.
6. (B) Let $X = [-1, 1]$ and $F(x) = \{-1, 1\}$ for $x \ne 0$ and $F(0) = [-1, 1]$. Is $F$ lower hemicontinuous? Does it have a continuous selection?
7. (C) Let $E$ be a Banach space, $A \subseteq X$ closed in a metric space $X$, and $g : A \to E$ continuous with values in a closed convex set $C$. Prove that $g$ has a continuous extension $X \to C$. (This is a form of the extension theorem of Dugundji.)
8. (C) Let $X$ be a paracompact Hausdorff space, let $F$ satisfy the hypotheses of the theorem, and let $x_0 \in X$ and $y_0 \in F(x_0)$. Show that $F$ has a continuous selection $f$ with $f(x_0) = y_0$. (Apply the theorem to the correspondence that is $\{y_0\}$ at $x_0$ and $F(x)$ elsewhere.)

### Notes and history

The theorem carries the name of Michael, and it is one of a family of selection theorems. The case of open lower sections is the selection lemma behind the fixed point theorem of Browder for correspondences with convex values. The book of Aliprantis and Border, *Infinite Dimensional Analysis*, Chapter 17, treats these theorems in the language of correspondences. The extension theorem of Dugundji, which generalizes the extension theorem of Tietze to locally convex targets, is a direct consequence.

### Reference

<?reference?>
