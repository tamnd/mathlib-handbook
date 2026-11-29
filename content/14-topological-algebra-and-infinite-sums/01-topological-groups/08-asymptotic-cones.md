---
title: Asymptotic cones
kind: theory
modules:
  - Mathlib.Topology.Algebra.AsymptoticCone
explains:
  E3: [asymptoticCone, Convex.smul_vadd_mem_of_isClosed_of_mem_asymptoticCone]
  E2: [AffineSpace.asymptoticNhds, Convex.asymptoticCone, Convex.smul_vadd_mem_of_mem_nhds_of_mem_asymptoticCone]
  E1: auto
lower:
  AffineSpace.asymptoticNhds: "the auxiliary filter of the definition of asymptoticCone: a set meets the cone direction v when it meets this filter frequently"
  Convex.asymptoticCone: "a corollary of Convex.smul_vadd_mem_of_isClosed_of_mem_asymptoticCone: the rays from one point of the closure give convex combinations of directions"
  Convex.smul_vadd_mem_of_mem_nhds_of_mem_asymptoticCone: "the variant of Convex.smul_vadd_mem_of_isClosed_of_mem_asymptoticCone with an interior point in place of the closedness of the set"
families: []
requires: [V05, V13.C01, V13.C04, V13.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Asymptotic cones

### Overview

An unbounded set goes to infinity in some directions and not in others. The closed upper half plane goes to infinity in each direction $(a, b)$ with $b \ge 0$. The strip $\mathbb{R} \times [0, 1]$ goes to infinity only along the horizontal axis. The asymptotic cone of a set $s$ collects these directions. A vector $v$ is in the cone when $s$ has points of the form $t w$ with $t$ large and $w$ close to $v$. In $\mathbb{R}^n$ this says that $v$ is a limit of $x_n / t_n$ with $x_n \in s$ and $t_n \to \infty$.

The definition makes sense for every set, but the cone is most useful for closed convex sets. The main theorem of this section says that a closed convex set contains each ray $p + c v$, $c \ge 0$, that starts at a point $p$ of the set and has a direction $v$ of the cone. So for a closed convex set the asymptotic cone is the recession cone of convex analysis: the set of the directions of the half lines inside the set. Two consequences follow. The cone of a convex set is convex, and the theorem on rays holds for every convex set if the ray starts at an interior point.

Mathlib states the definition with filters. A filter of "neighbourhoods at infinity in the direction $v$" replaces the sequences, and the cone is the set of the directions $v$ for which $s$ meets this filter frequently. Section 4 of this chapter lists the rest of the library of the module.

### Definitions

In this section $k$ is a linearly ordered field with the order topology, such as $\mathbb{Q}$ or $\mathbb{R}$. The space $V$ is a vector space over $k$ with a topology for which $V$ is a topological additive group and the scalar multiplication $k \times V \to V$ is continuous. The space $P$ is an affine space over $V$: the group $V$ acts on $P$ freely and transitively by $(v, p) \mapsto v +_v p$. The main case is $P = V$, with $v +_v p = v + p$.

**Definition (Neighbourhoods at infinity in a direction).** Let $v \in V$. The filter of neighbourhoods at infinity in the direction $v$ is the filter $\mathcal{N}_\infty(v)$ on $P$ of the sets $A$ with this property: for each $p \in P$ there are a number $T \in k$ and a neighbourhood $W$ of $v$ such that $t w +_v p \in A$ for all $t \ge T$ and $w \in W$.

In the language of filters, $\mathcal{N}_\infty(v)$ is the supremum over $p \in P$ of the filters $\mathrm{atTop} \cdot \mathcal{N}(v) +_v \{p\}$. Here $\mathrm{atTop}$ is the filter of the sets of $k$ that contain a half line $[T, \infty)$, and $\mathcal{N}(v)$ is the filter of the neighbourhoods of $v$. A set is in the supremum when it is in each of the filters, which is the condition "for each $p$" of the definition.

::: mathlib
`AffineSpace.asymptoticNhds` · `Mathlib.Topology.Algebra.AsymptoticCone`

The definition is `⨆ p, atTop • 𝓝 v +ᵥ pure p`, for a field `k` with a linear order and an `AddTorsor V P`. The field `k` and the space `P` are explicit arguments: the filter is `AffineSpace.asymptoticNhds k P v`. At this stage no order topology on `k` is needed.

<?decl AffineSpace.asymptoticNhds?>
:::

**Lemma (One base point suffices).** In the definition above, it is enough to ask the condition for one point $p \in P$. That is, $\mathcal{N}_\infty(v) = \mathrm{atTop} \cdot \mathcal{N}(v) +_v \{p\}$ for each $p \in P$.

*Proof.* Let $A$ satisfy the condition at $p$ with $T$ and $W$, and let $q \in P$. Put $u = q -_v p$, so $t w +_v q = t (w + t^{-1} u) +_v p$ for $t \ne 0$. As $t \to \infty$ and $w \to v$, the vector $w + t^{-1} u$ tends to $v$, by the continuity of the operations of $V$. So there are $T'$ and a neighbourhood $W'$ of $v$ such that $t \ge T'$ and $w \in W'$ give $t \ge T$ and $w + t^{-1} u \in W$. Then $t w +_v q \in A$ for these $t$ and $w$, which is the condition at $q$. $\square$

Mathlib states the lemma as `AffineSpace.asymptoticNhds_eq_smul_vadd`. The case $P = V$ is `AffineSpace.asymptoticNhds_eq_smul`.

**Definition (Asymptotic cone).** Let $s \subseteq P$. The asymptotic cone of $s$ is the set $\mathrm{AC}(s) \subseteq V$ of the vectors $v$ such that $s$ meets each set of $\mathcal{N}_\infty(v)$. By the lemma, with a fixed base point $p \in P$, a vector $v$ is in $\mathrm{AC}(s)$ if and only if for each $T \in k$ and each neighbourhood $W$ of $v$ there are $t \ge T$ and $w \in W$ with $t w +_v p \in s$.

The definition answers a simple question: in which directions does $s$ reach infinity? A point $t w +_v p$ with $t$ large and $w$ near $v$ is far from $p$, and seen from $p$ it lies close to the direction of $v$. The first properties follow from the definition.

1. If $s$ is nonempty, then $0 \in \mathrm{AC}(s)$. For $p \in s$, the point $t \cdot 0 +_v p = p$ is in $s$ for each $t$.
2. If $v \in \mathrm{AC}(s)$ and $c > 0$, then $c v \in \mathrm{AC}(s)$. Write $t w = (t / c)(c w)$, and note that $w \mapsto c w$ is a homeomorphism of $V$ that maps $v$ to $c v$. So $\mathrm{AC}(s)$ is a cone.
3. If $s \subseteq s'$, then $\mathrm{AC}(s) \subseteq \mathrm{AC}(s')$.
4. If $s$ is bounded in $\mathbb{R}^n$, say $s \subseteq \{x : |x| \le R\}$, and $v \ne 0$, then $v \notin \mathrm{AC}(s)$. Take $p = 0$, $W = \{w : |w| > |v| / 2\}$ and $T > 2R / |v|$. Then $|t w| > R$ for $t \ge T$ and $w \in W$, so $t w \notin s$.

The library also proves that $\mathrm{AC}(s)$ is closed and that $s$ and its closure have the same cone. These facts are `isClosed_asymptoticCone` and `asymptoticCone_closure`.

::: mathlib
`asymptoticCone` · `Mathlib.Topology.Algebra.AsymptoticCone`

The definition is `{v | ∃ᶠ p in AffineSpace.asymptoticNhds k P v, p ∈ s}`, and `mem_asymptoticCone_iff` unfolds it. The field `k` is explicit, as in `asymptoticCone k s`. The filter form avoids sequences, so the definition works in every topological vector space, also when the topology has no countable basis.

<?decl asymptoticCone?>
:::

### Theorems and proofs

From now on $P = V$, so the base point $p$ and the set $s$ live in $V$. The results of this part need the convexity of $s$: for $x, y \in s$ and $a, b \ge 0$ with $a + b = 1$, the point $a x + b y$ is in $s$.

**Theorem (Rays in a closed convex set).** Let $s \subseteq V$ be closed and convex, let $v \in \mathrm{AC}(s)$, let $p \in s$ and let $c \ge 0$. Then $p + c v \in s$.

*Proof.* If $c = 0$, then $p + c v = p \in s$. So let $c > 0$. Since $s$ is closed, it is enough to show that each neighbourhood $N$ of $p + c v$ meets $s$. The map $w \mapsto p + c w$ is continuous and maps $v$ to $p + c v$. So there is a neighbourhood $W$ of $v$ with $p + c w \in N$ for each $w \in W$.

Use the description of $\mathrm{AC}(s)$ with the base point $p$, with $T = c$ and with this $W$. It gives $t \ge c$ and $w \in W$ such that $p + t w \in s$. Put $a = c / t$. Then $0 < a \le 1$, and

$$p + c w = (1 - a) p + a (p + t w).$$

The right side is a convex combination of the two points $p$ and $p + t w$ of $s$. Since $s$ is convex, $p + c w \in s$. Also $p + c w \in N$, because $w \in W$. So $N$ meets $s$. This holds for each neighbourhood $N$ of $p + c v$, so $p + c v$ is in the closure of $s$, which is $s$. $\square$

The proof has a clear picture. A point $p + t w$ of $s$ far away in a direction $w$ near $v$ gives the whole segment from $p$ to $p + t w$ inside $s$. This segment passes through $p + c w$. As $w$ tends to $v$, these points tend to $p + c v$, and the closedness of $s$ keeps the limit in $s$.

::: mathlib
`Convex.smul_vadd_mem_of_isClosed_of_mem_asymptoticCone` · `Mathlib.Topology.Algebra.AsymptoticCone`

The statement is `c • v +ᵥ p ∈ s` from `Convex k s`, `IsClosed s`, `0 ≤ c`, `v ∈ asymptoticCone k s` and `p ∈ s`. It follows from `StarConvex.smul_vadd_mem_of_isClosed_of_mem_asymptoticCone`, which needs only that $s$ is star convex at $p$: the proof above uses only segments that start at $p$.

<?decl Convex.smul_vadd_mem_of_isClosed_of_mem_asymptoticCone?>
:::

The theorem gives a second description of the cone. For a closed convex set $s$ and a point $p \in s$, the cone $\mathrm{AC}(s)$ is the set of the vectors $v$ with $p + c v \in s$ for each $c \ge 0$. One inclusion is the theorem. For the other one, take $w = v$ in the definition: the points $p + t v$ are in $s$ for all $t \ge 0$. The second description does not depend on the choice of $p$, so all the points of $s$ see the same directions to infinity.

**Proposition.** If $s \subseteq V$ is convex, then $\mathrm{AC}(s)$ is convex.

*Proof.* The closure $\bar s$ is convex, and $\mathrm{AC}(\bar s) = \mathrm{AC}(s)$ by `asymptoticCone_closure`, so it is enough to treat a closed $s$. If $s$ is empty, its cone is empty. Otherwise fix $p \in s$, and let $u, v \in \mathrm{AC}(s)$ and $a, b \ge 0$ with $a + b = 1$. For each $c \ge 0$ the theorem gives $p + c u \in s$ and $p + c v \in s$, so their convex combination $p + c (a u + b v) = a (p + c u) + b (p + c v)$ is in $s$. So all the points $p + t w$ with $t \ge 0$ and $w = a u + b v$ are in $s$, and $a u + b v \in \mathrm{AC}(s)$ by the definition. $\square$

::: mathlib
`Convex.asymptoticCone` · `Mathlib.Topology.Algebra.AsymptoticCone`

A protected theorem with the statement `Convex k s → Convex k (asymptoticCone k s)`. It is used with dot notation, as `hs.asymptoticCone` for `hs : Convex k s`.

<?decl Convex.asymptoticCone?>
:::

**Proposition.** Let $s \subseteq V$ be convex, let $p$ be an interior point of $s$, let $v \in \mathrm{AC}(s)$ and let $c \ge 0$. Then $p + c v \in s$. The set $s$ need not be closed.

*Proof.* Let $q = p + c v$, and let $c > 0$, since the case $c = 0$ is clear. The map $w \mapsto q - c w$ is continuous and maps $v$ to $p$, and $s$ is a neighbourhood of $p$. So there is a neighbourhood $W$ of $v$ with $q - c w \in s$ for $w \in W$. The description of $\mathrm{AC}(s)$ with the base point $q$ gives $t > 0$ and $w \in W$ with $q + t w \in s$. Then

$$q = \frac{t}{t + c} (q - c w) + \frac{c}{t + c} (q + t w)$$

is a convex combination of two points of $s$, so $q \in s$. $\square$

::: mathlib
`Convex.smul_vadd_mem_of_mem_nhds_of_mem_asymptoticCone` · `Mathlib.Topology.Algebra.AsymptoticCone`

The hypothesis that $p$ is interior is `s ∈ 𝓝 p`. The proof in Mathlib rewrites the filter with the base point `c • v +ᵥ p`, as the proof above does.

<?decl Convex.smul_vadd_mem_of_mem_nhds_of_mem_asymptoticCone?>
:::

### Examples

**Example (The integers in the line).** Let $s = \mathbb{Z} \subseteq \mathbb{R}$. Then $\mathrm{AC}(s) = \mathbb{R}$. Let $v \in \mathbb{R}$, $T > 0$ and $\varepsilon > 0$. Take $t \ge \max(T, 1/\varepsilon)$ and let $n$ be an integer with $|n - t v| \le 1/2$. Put $w = n / t$. Then $t w = n \in s$ and $|w - v| \le 1/(2t) < \varepsilon$. So $v \in \mathrm{AC}(s)$. The set $\mathbb{Z}$ is closed but not convex, and the theorem on rays fails for it: $v = 1/2$ is in the cone and $p = 0$ is in $s$, but $0 + 1 \cdot (1/2) \notin \mathbb{Z}$. So the convexity is needed in the theorem.

**Example (A strip).** Let $s = \{(x, y) \in \mathbb{R}^2 : 0 \le y \le 1\}$. Then $\mathrm{AC}(s) = \mathbb{R} \times \{0\}$. If $(a, 0)$ is a direction, take $w = (a, 0)$: then $t w = (t a, 0) \in s$ for all $t$. Conversely let $(a, b)$ be in the cone, with base point $0$. There are $t_n \to \infty$ and $w_n \to (a, b)$ with $t_n w_n \in s$. The second coordinate gives $0 \le t_n w_{n,2} \le 1$, so $0 \le w_{n,2} \le 1 / t_n$, and $b = \lim w_{n,2} = 0$. The strip is closed and convex, and the theorem says that it contains each horizontal half line from each of its points. This is clear in the picture.

**Example (A half plane).** Let $s = \{(x, y) : y \ge 0\}$. Each $c > 0$ maps $s$ into $s$, so a point $(a, b) \in s$ is in the cone: take $w = (a, b)$. Conversely let $(a, b)$ with $b < 0$. Take the base point $0$ and $W = \{w : w_2 < 0\}$. Then $t w$ has a negative second coordinate for each $t > 0$, so $t w \notin s$, and $(a, b) \notin \mathrm{AC}(s)$. So $\mathrm{AC}(s) = s$. In Mathlib this is a case of `asymptoticCone_eq_closure_of_forall_smul_mem`: if $c x \in s$ for all $c > 0$ and $x \in s$, then $\mathrm{AC}(s) = \bar s$.

**Counterexample (Closedness is needed).** Let $s = \{(x, y) : y > 0\} \cup \{(0, 0)\}$. The set $s$ is convex: a segment from $(0, 0)$ to a point with $y > 0$ has $y > 0$ except at its end $(0, 0)$. Its closure is the closed half plane, so $\mathrm{AC}(s) = \{(a, b) : b \ge 0\}$ by `asymptoticCone_closure` and the last example. Take $p = (0, 0) \in s$, $v = (1, 0)$ and $c = 1$. Then $p + c v = (1, 0) \notin s$. So the theorem fails without the closedness. The interior version does not apply either, because $(0, 0)$ is not an interior point of $s$. For an interior point such as $p = (0, 1)$, the ray $(c, 1)$, $c \ge 0$, stays in $s$, as the second proposition says.

### The library around it

The module `Mathlib.Topology.Algebra.AsymptoticCone` works in an affine space `P` over `V` for the general facts and in `V` for the convex ones. The first group of facts is the algebra of the filter.

- `AffineSpace.asymptoticNhds_eq_smul_vadd`: for each base point `p`, the filter is `atTop • 𝓝 v +ᵥ pure p`.
- `AffineSpace.asymptoticNhds_zero`: the filter in the direction $0$ is the top filter, so a set meets it frequently if and only if it is nonempty.
- `zero_mem_asymptoticCone`: $0 \in \mathrm{AC}(s)$ if and only if $s$ is nonempty.
- `smul_mem_asymptoticCone_iff`: for $c > 0$, $c v \in \mathrm{AC}(s)$ if and only if $v \in \mathrm{AC}(s)$.
- `asymptoticCone_asymptoticCone`: the cone of the cone is the cone.
- `asymptoticCone_affineSubspace`: the cone of a nonempty affine subspace is the closure of its direction.

The ray theorem has a form for star convex sets, `StarConvex.smul_vadd_mem_of_isClosed_of_mem_asymptoticCone`, and the convex form is its corollary. A ray of Mathlib is written `c • v +ᵥ p`, with the vector first, as in the notation $c v +_v p$ of this section.

### Exercises

1. (A) Show that $\mathrm{AC}(s \cup s') = \mathrm{AC}(s) \cup \mathrm{AC}(s')$. *Hint:* a set meets a filter frequently if it meets each set of the filter, and $s \cup s'$ fails this only when both $s$ and $s'$ fail it.
2. (A) Let $u \in V$. Show that the translate $u + s$ has the same asymptotic cone as $s$.
3. (A) Let $s = \{p + t u : t \in \mathbb{R}\}$ be a line in $\mathbb{R}^n$ with $u \ne 0$. Show that $\mathrm{AC}(s) = \mathbb{R} u$.
4. (B) Let $s = \{(x, y) \in \mathbb{R}^2 : x > 0, \ x y \ge 1\}$. Show that $s$ is closed and convex, and that $\mathrm{AC}(s)$ is the closed first quadrant $\{(a, b) : a \ge 0, \ b \ge 0\}$.
5. (B) Let $s$ be closed and convex and let $p, q \in s$. Prove from the theorem on rays that $\{v : p + c v \in s \text{ for all } c \ge 0\} = \{v : q + c v \in s \text{ for all } c \ge 0\}$.
6. (B) Let $s = \{(x, 0) : x \ge 0\} \cup \{(0, y) : y \ge 0\}$ in $\mathbb{R}^2$. Show that $\mathrm{AC}(s) = s$, and deduce that the cone of a closed set need not be convex.
7. (B) Let $s$ be convex and let $v \in \mathrm{AC}(s)$. Show that $p + c v \in \bar s$ for each $p \in \bar s$ and $c \ge 0$.
8. (C) Let $s \subseteq \mathbb{R}^n$ be closed and convex, and let $f(x) = \langle a, x \rangle$ be a linear form that is bounded below on $s$. Show that $\langle a, v \rangle \ge 0$ for each $v \in \mathrm{AC}(s)$. Give an example where $f$ is bounded below on $s$, $\langle a, v \rangle = 0$ for some $v \in \mathrm{AC}(s)$, and $f$ has no minimum on $s$.

### Notes and history

In convex analysis the recession cone of a convex set $C$ is the set of the vectors $v$ with $x + c v \in C$ for all $x \in C$ and $c \ge 0$. The theorem of this section says that for a closed convex set the recession cone is the asymptotic cone. Rockafellar's book *Convex Analysis* develops the theory of recession cones, and its results on the existence of minima of convex functions use them. The asymptotic cone is defined for all sets, also outside convex analysis. The geometry of groups uses the name asymptotic cone for a different construction on metric spaces.

### Reference

<?reference?>
