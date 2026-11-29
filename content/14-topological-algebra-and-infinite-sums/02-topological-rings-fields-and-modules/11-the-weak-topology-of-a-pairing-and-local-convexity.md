---
title: The weak topology of a pairing and local convexity
kind: theory
modules:
  - Mathlib.Topology.Algebra.Module.Spaces.WeakBilin
  - Mathlib.Topology.Algebra.Module.LocallyConvex
  - Mathlib.Topology.Algebra.Module.IsWeak
explains:
  E3: [WeakBilin.instTopologicalSpace, LocallyConvexSpace]
  E2: [LinearMap.IsWeak.continuous_eval, LinearMap.IsWeak.continuous_of_continuous_eval, LinearMap.IsWeak.tendsto_iff_forall_eval_tendsto, WeakBilin.continuous_of_continuous_eval, WeakBilin.isWeak, WeakBilin.instContinuousAdd, WeakBilin.instContinuousSMul]
  E1: auto
lower:
  LinearMap.IsWeak.continuous_eval: "part (a) of the universal property of the weak topology WeakBilin.instTopologicalSpace, for a topology with the class LinearMap.IsWeak"
  LinearMap.IsWeak.continuous_of_continuous_eval: "part (b) of the universal property of WeakBilin.instTopologicalSpace, for a topology with the class LinearMap.IsWeak"
  LinearMap.IsWeak.tendsto_iff_forall_eval_tendsto: "the form for limits of part (b) of the universal property of WeakBilin.instTopologicalSpace"
  WeakBilin.continuous_of_continuous_eval: "part (b) of the universal property of WeakBilin.instTopologicalSpace, for the type copy WeakBilin"
  WeakBilin.isWeak: "the link between the type copy WeakBilin and the class LinearMap.IsWeak: true by the definition WeakBilin.instTopologicalSpace"
  WeakBilin.instContinuousAdd: "the additive part of the theorem that WeakBilin.instTopologicalSpace is a vector topology"
  WeakBilin.instContinuousSMul: "the scalar part of the theorem that WeakBilin.instTopologicalSpace is a vector topology"
families: []
requires: [V07, V13.C01, V13.C03, V13.C04, V14.C01]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The weak topology of a pairing and local convexity

### Overview

A pairing $B : E \times F \to \Bbbk$ lets each vector $y \in F$ measure the vectors of $E$ by the numbers $B(x, y)$. The weak topology on $E$ is the coarsest topology in which all these measurements are continuous. This section defines it, proves that it makes $E$ a topological vector space, and proves that it is Hausdorff exactly when the pairing separates the points of $E$. It then defines locally convex spaces, the spaces in which each point has a basis of convex neighbourhoods. Normed spaces and weak topologies are locally convex. A counterexample, the space $\ell^{1/2}$, is a metric topological vector space that is not locally convex.

Section 7 describes the library around these notions: the predicate `LinearMap.IsWeak`, the weak dual and the geometric results on convex sets. This section gives the proofs of the main facts.

### Definitions

Throughout, $\Bbbk$ is a commutative ring with a topology, and $E$ and $F$ are $\Bbbk$-modules. A pairing is a bilinear map $B : E \times F \to \Bbbk$. The pairing separates the points of $E$ if for each $x \ne 0$ in $E$ there is $y \in F$ with $B(x, y) \ne 0$.

**Definition (Weak topology of a pairing).** The weak topology $\sigma(E, F)$ on $E$ is the topology induced by the map $\beta : E \to \Bbbk^F$, $\beta(x) = (B(x, y))_{y \in F}$, where $\Bbbk^F$ carries the product topology. Its open sets are the sets $\beta^{-1}(W)$ with $W$ open in $\Bbbk^F$.

The motivation is the dual space of Section 2. On an infinite-dimensional normed space $E$ the unit ball is not compact, but in the weak topology of the pairing of $E'$ with $E$ the unit ball of $E'$ is compact, by the theorem of Banach and Alaoglu of Volume 16. A coarser topology has fewer open covers, so more sets are compact. The first properties are the four results of the next part: the universal property, the continuity of the operations, the separation criterion and the local convexity over $\mathbb{R}$.

The basic open sets of $\Bbbk^F$ restrict finitely many coordinates. So a set $N \subseteq E$ is a neighbourhood of $x_0$ for $\sigma(E, F)$ if and only if there are $y_1, \dots, y_n \in F$ and neighbourhoods $W_i$ of $B(x_0, y_i)$ in $\Bbbk$ with $\{x : B(x, y_i) \in W_i \text{ for } i \le n\} \subseteq N$. Over $\mathbb{R}$ these sets are $\{x : |B(x - x_0, y_i)| < \varepsilon \text{ for } i \le n\}$.

::: mathlib
`WeakBilin.instTopologicalSpace` · `Mathlib.Topology.Algebra.Module.Spaces.WeakBilin`

The instance `TopologicalSpace (WeakBilin B)` for `B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜` over a `CommSemiring 𝕜` with a topology. It is `TopologicalSpace.induced` of the map `fun x y => WeakBilin.pairing B x y` into `F → 𝕜`, with `Pi.topologicalSpace`: the definition of the text. `WeakBilin B` is a type copy of `E`, so that `E` keeps its own topology, and `WeakBilin.linearEquiv` goes between the two. The instance `WeakBilin.isWeak` records the predicate `LinearMap.IsWeak` of Section 7.

<?decl WeakBilin.instTopologicalSpace?>
:::

Let $\Bbbk$ now carry also a partial order, as $\mathbb{R}$ does.

**Definition (Convex set).** A subset $A$ of a $\Bbbk$-module $E$ is convex if $tx + sy \in A$ for all $x, y \in A$ and all $t, s \ge 0$ in $\Bbbk$ with $t + s = 1$.

**Definition (Locally convex space).** A $\Bbbk$-module $E$ with a topology is locally convex if each neighbourhood of each point $x$ contains a convex neighbourhood of $x$.

Convex neighbourhoods are the sets that the geometric form of the Hahn and Banach theorem needs. A convex open set $U$ and a point outside $U$ can be separated by a continuous linear functional, so a locally convex space has many continuous linear functionals. In a space that is not locally convex, the dual space can be small. The first properties are the criterion at $0$ and the stability under induced topologies and products, proved below. An intersection of convex sets is convex, and a linear map maps convex sets to convex sets and pulls them back to convex sets.

::: mathlib
`LocallyConvexSpace` · `Mathlib.Topology.Algebra.Module.LocallyConvex`

A class for `[Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]` with one field, `LocallyConvexSpace.convex_basis`: for each `x`, the sets `s ∈ 𝓝 x` with `Convex 𝕜 s` form a basis of `𝓝 x`. The class asks nothing about the continuity of the operations; a statement adds `[IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]`. A complex space is usually stated as `LocallyConvexSpace ℝ E`, with the real scalars.

<?decl LocallyConvexSpace?>
:::

### Theorems and proofs

**Theorem (Universal property).** Give $E$ the weak topology $\sigma(E, F)$. (a) Each map $x \mapsto B(x, y)$ is continuous. (b) A map $g : X \to E$ from a topological space is continuous if and only if each map $a \mapsto B(g(a), y)$, $y \in F$, is continuous. (c) $\sigma(E, F)$ is the coarsest topology on $E$ for which each map $x \mapsto B(x, y)$ is continuous.

*Proof.* Let $p_y : \Bbbk^F \to \Bbbk$ be the projection, so that $B(x, y) = p_y(\beta(x))$. (a) The map $\beta$ is continuous for the induced topology, and $p_y$ is continuous. (b) If $g$ is continuous, each $a \mapsto B(g(a), y)$ is continuous by (a). Conversely, for the induced topology, $g$ is continuous if and only if $\beta \circ g$ is continuous, and a map into a product is continuous if and only if each component is (Volume 13, Chapter 1). The component $y$ of $\beta \circ g$ is $a \mapsto B(g(a), y)$. (c) Let $\tau$ be a topology on $E$ for which each $B(\cdot, y)$ is continuous. By (b), applied to the identity map $(E, \tau) \to (E, \sigma(E, F))$, the identity is continuous. So each set that is open for $\sigma(E, F)$ is open for $\tau$. $\square$

In Mathlib part (b) is `WeakBilin.continuous_of_continuous_eval` for one direction, and part (a) is `LinearMap.IsWeak.continuous_eval`.

**Corollary (Weak limits).** Let $\mathcal{L}$ be a filter on a set $A$, $f : A \to E$ and $x \in E$. For $\sigma(E, F)$, $f$ tends to $x$ along $\mathcal{L}$ if and only if $B(f(t), y)$ tends to $B(x, y)$ along $\mathcal{L}$ for each $y \in F$.

*Proof.* For the topology induced by $\beta$, the neighbourhoods of $x$ are the sets $\beta^{-1}(W)$ with $W$ a neighbourhood of $\beta(x)$. So $f$ tends to $x$ if and only if $\beta \circ f$ tends to $\beta(x)$ in $\Bbbk^F$. A map into a product tends to a point if and only if each component tends to the component of the point. The component $y$ of $\beta \circ f$ is $t \mapsto B(f(t), y)$. $\square$

The Mathlib form of the corollary also asks that $x \mapsto B(x, \cdot)$ is injective. The proof above does not use this hypothesis.

**Proposition.** Let $E_\sigma$ be the module $E$ with the topology $\sigma(E, F)$, and $B_\sigma : E_\sigma \times F \to \Bbbk$ the same pairing. Then the topology of $E_\sigma$ is the weak topology of $B_\sigma$.

*Proof.* Both topologies are induced by the same map $\beta$ into $\Bbbk^F$. $\square$

The proposition lets each result on a topology that is weak for a pairing (the class `LinearMap.IsWeak` of Section 7) apply to the type copy `WeakBilin B`.

**Theorem (The weak topology is a vector topology).** Let $\Bbbk$ be a commutative topological ring. With $\sigma(E, F)$, the module $E$ is a topological module over $\Bbbk$: the addition $E \times E \to E$, the negation and the scalar multiplication $\Bbbk \times E \to E$ are continuous.

*Proof.* Apply part (b) of the universal property. For the addition, $X = E \times E$ and $g(x, x') = x + x'$. For each $y$, $B(x + x', y) = B(x, y) + B(x', y)$. This is the composite of the continuous map $(x, x') \mapsto (B(x, y), B(x', y))$ into $\Bbbk \times \Bbbk$ and of the addition of $\Bbbk$, so it is continuous. For the negation, $B(-x, y) = -B(x, y)$ is continuous in $x$ by (a). For the scalar multiplication, $X = \Bbbk \times E$ and $B(cx, y) = cB(x, y)$. This is the composite of $(c, x) \mapsto (c, B(x, y))$ and of the multiplication of $\Bbbk$, so it is continuous. $\square$

These are the instances `WeakBilin.instContinuousAdd`, `WeakBilin.instIsTopologicalAddGroup` and `WeakBilin.instContinuousSMul`.

**Theorem (Separation).** Let $\Bbbk$ be a Hausdorff topological ring. The weak topology $\sigma(E, F)$ is Hausdorff if and only if $B$ separates the points of $E$.

*Proof.* Let $B$ separate the points, and let $x \ne x'$ in $E$. There is $y$ with $B(x - x', y) \ne 0$, so $B(x, y) \ne B(x', y)$. As $\Bbbk$ is Hausdorff, there are disjoint open sets $W \ni B(x, y)$ and $W' \ni B(x', y)$. Their preimages under the continuous map $B(\cdot, y)$ are disjoint open sets around $x$ and $x'$. Conversely, let $x \ne 0$ with $B(x, y) = 0$ for each $y$. Each neighbourhood $N$ of $0$ contains a set $\{z : B(z, y_i) \in W_i \text{ for } i \le n\}$ with $W_i$ a neighbourhood of $B(0, y_i) = 0$. The point $x$ lies in this set, since $B(x, y_i) = 0 \in W_i$. So each neighbourhood of $0$ contains $x$, and $0$ and $x$ cannot be separated. $\square$

From now on, $\Bbbk$ is an ordered field such as $\mathbb{R}$.

**Proposition (Local convexity at zero).** Let $E$ be a topological additive group with a $\Bbbk$-module structure. Then $E$ is locally convex if and only if each neighbourhood of $0$ contains a convex neighbourhood of $0$.

*Proof.* One direction is the case $x = 0$ of the definition. For the other, let $N$ be a neighbourhood of $x_0$. The translation $T(x) = x_0 + x$ is a homeomorphism (Chapter 1, Section 1), so $T^{-1}(N) = N - x_0$ is a neighbourhood of $0$. It contains a convex neighbourhood $C$ of $0$, and $T(C) = x_0 + C$ is a neighbourhood of $x_0$ inside $N$. The set $x_0 + C$ is convex: for $c, c' \in C$ and $t + s = 1$, $t(x_0 + c) + s(x_0 + c') = x_0 + (tc + sc')$, and $tc + sc' \in C$. $\square$

This is `locallyConvexSpace_iff_zero`, and `LocallyConvexSpace.ofBasisZero` builds the class from a basis of convex neighbourhoods of $0$.

**Theorem (Induced topologies and products).** (a) Let $f : E \to G$ be a linear map into a locally convex space $G$, and give $E$ the topology induced by $f$. Then $E$ is locally convex. (b) A product $\prod_{i \in I} G_i$ of locally convex spaces, with the product topology, is locally convex.

*Proof.* (a) A neighbourhood $N$ of $x$ for the induced topology contains a set $f^{-1}(M)$ with $M$ a neighbourhood of $f(x)$ in $G$. Choose a convex neighbourhood $M' \subseteq M$ of $f(x)$. Then $f^{-1}(M')$ is a neighbourhood of $x$ inside $N$. It is convex: for $u, v \in f^{-1}(M')$ and $t + s = 1$, $f(tu + sv) = tf(u) + sf(v) \in M'$. (b) A neighbourhood $N$ of $x$ in the product contains a box $\prod_i M_i$, where $M_i$ is a neighbourhood of $x_i$ and $M_i = G_i$ for all $i$ outside a finite set $J$. For $i \in J$ choose a convex neighbourhood $M'_i \subseteq M_i$ of $x_i$, and let $M'_i = G_i$ for $i \notin J$. The box $\prod_i M'_i$ is a neighbourhood of $x$ inside $N$. It is convex, because the operations of the product act by components and each $M'_i$ is convex. $\square$

The two parts are `LocallyConvexSpace.induced` and `Pi.locallyConvexSpace`, with the form `Prod.locallyConvexSpace` for two factors.

**Corollary (Weak topologies are locally convex).** Let $E$ and $F$ be real vector spaces and $B : E \times F \to \mathbb{R}$ a pairing. Then $E$ with $\sigma(E, F)$ is locally convex.

*Proof.* The field $\mathbb{R}$ is locally convex over itself: each neighbourhood of $a$ contains an interval $(a - \varepsilon, a + \varepsilon)$, and an interval is convex. By part (b), $\mathbb{R}^F$ is locally convex. The map $\beta : E \to \mathbb{R}^F$ is linear, because $B$ is linear in its first variable. The weak topology is induced by $\beta$, so part (a) applies. $\square$

For a complex pairing the same proof works over the real scalars, with the discs of $\mathbb{C}$ in place of the intervals. Mathlib has this as the instance `WeakBilin.locallyConvexSpace`, which gives `LocallyConvexSpace ℝ (WeakBilin B)` over a normed field that is a normed space over `ℝ`.

### Examples

**Example (All sequences paired with finite sequences).** Let $E = \mathbb{R}^{\mathbb{N}}$ be the space of all real sequences and $F = c_{00}$ the space of sequences with finitely many nonzero terms. Let $B(x, y) = \sum_n x_n y_n$, a finite sum. For the unit vector $e_n$, $B(x, e_n) = x_n$ is the coordinate $n$. Each $B(\cdot, y)$ is a finite linear combination of coordinates, so it is continuous for the product topology. By part (c) of the universal property, $\sigma(E, F)$ is coarser than the product topology. Each coordinate is continuous for $\sigma(E, F)$, so the product topology is coarser than $\sigma(E, F)$. The two topologies are equal. So a sequence $x^{(k)}$ tends to $x$ weakly if and only if $x^{(k)}_n \to x_n$ for each $n$. For example $e_k \to 0$ weakly, since the coordinate $n$ of $e_k$ is $0$ for $k > n$. The pairing separates points, as the separation theorem predicts: if $x \ne 0$, then $x_n \ne 0$ for some $n$, and $B(x, e_n) \ne 0$.

**Example (Finite dimension).** Let $E = F = \mathbb{R}^n$ with $B(x, y) = \sum_i x_i y_i$. The same argument shows that $\sigma(E, F)$ is the product topology of $\mathbb{R}^n$, the usual topology: the maps $B(\cdot, y)$ are the linear functionals, and the coordinates are among them. This agrees with Section 3, which says that $\mathbb{R}^n$ has only one Hausdorff vector topology.

**Example (Normed spaces are locally convex).** Let $E$ be a real normed space. The ball $\{x : \|x\| < r\}$ is convex: for $\|x\|, \|x'\| < r$ and $t, s \ge 0$ with $t + s = 1$, $\|tx + sx'\| \le t\|x\| + s\|x'\| < (t + s)r = r$. The balls around $0$ form a basis of the neighbourhoods of $0$, so $E$ is locally convex by the proposition at zero. In Mathlib this is the instance `NormedSpace.toLocallyConvexSpace`, and the convexity of a ball is `convex_ball`.

**Counterexample (A degenerate pairing).** Let $B = 0$ on $E \times F$. Each map $B(\cdot, y)$ is constant, so the weak topology is the indiscrete topology $\{\emptyset, E\}$. For $E \ne \{0\}$ it is not Hausdorff. The pairing does not separate points, so the separation theorem needs its hypothesis.

**Counterexample (The space $\ell^{1/2}$).** Let $E = \ell^{1/2}$ be the space of real sequences with $\sum_n |x_n|^{1/2} < \infty$, with the metric $d(x, x') = \sum_n |x_n - x'_n|^{1/2}$. It is a topological vector space (Exercise 4). It is not locally convex. Let $B_r = \{x : d(x, 0) < r\}$, and suppose that the neighbourhood $B_1$ contains a convex neighbourhood $V$ of $0$. Then $V \supseteq B_r$ for some $r > 0$. Let $s = r^2/4$. Then $d(se_n, 0) = s^{1/2} = r/2 < r$, so $se_n \in V$ for each $n$. A convex set contains each convex combination of its points (Exercise 5), so $z_N = \frac{1}{N}(se_1 + \dots + se_N) \in V$. But $d(z_N, 0) = N (s/N)^{1/2} = (sN)^{1/2}$, which is greater than $1$ for $N > 1/s$. So $z_N \notin B_1$, a contradiction. The square root is the cause: it makes the distance of an average of $N$ far apart vectors grow like $\sqrt N$.

### The library around it

Section 7 lists the library around both notions. The predicate `LinearMap.IsWeak` separates the weak topology from the type, so that a space can have its weak topology as its own topology. The type copies `WeakSpace` and `WeakDual` are the two main cases of `WeakBilin`, for the pairing of a topological vector space with its dual, read in the two directions. Over a field such as $\mathbb{R}$ with its order, `LinearOrderedSemiring.toLocallyConvexSpace` gives the local convexity of the field over itself, the first step of the corollary. The separation result `Disjoint.exists_open_convexes` puts a compact convex set and a disjoint closed convex set into disjoint open convex sets of a locally convex space. It is the first step of the geometric form of the Hahn and Banach theorem.

- `LinearMap.IsWeak.continuous_eval`: for a topology with `LinearMap.IsWeak B`, each map `fun x ↦ B x y` is continuous, part (a) of the universal property.
- `LinearMap.IsWeak.continuous_of_continuous_eval`: for such a topology, a map `f : α → E` is continuous if each map `fun x ↦ B (f x) y` is continuous, part (b).
- `WeakBilin.continuous_of_continuous_eval`: the same criterion for a map `g : α → WeakBilin B`, with the pairing `WeakBilin.pairing B`.
- `LinearMap.IsWeak.tendsto_iff_forall_eval_tendsto`: the corollary on weak limits, with the hypothesis `Function.Injective B`.
- `WeakBilin.isWeak`: the instance `LinearMap.IsWeak (WeakBilin.pairing B)`, the proposition above.
- `WeakBilin.instContinuousAdd`: the instance `ContinuousAdd (WeakBilin B)` from `ContinuousAdd 𝕜`.
- `WeakBilin.instContinuousSMul`: the instance `ContinuousSMul 𝕜 (WeakBilin B)` from `ContinuousSMul 𝕜 𝕜`.

### Exercises

1. (A) Let $E = \mathbb{R}^2$, $F = \mathbb{R}$ and $B(x, y) = x_1 y$. Show that the open sets of $\sigma(E, F)$ are the sets $U \times \mathbb{R}$ with $U \subseteq \mathbb{R}$ open, the topology of the counterexample of Section 3, and that $B$ does not separate points.
2. (A) Let $B : E \times F \to \Bbbk$ be a pairing and $F_0 \subseteq F$ a subset that spans $F$. Show that $\sigma(E, F)$ is the coarsest topology for which each $B(\cdot, y)$, $y \in F_0$, is continuous.
3. (B) Show that in $\mathbb{R}^{\mathbb{N}}$ with the product topology each neighbourhood of $0$ contains a nonzero subspace. Deduce that this topology does not come from a norm.
4. (B) Show that $|a + b|^{1/2} \le |a|^{1/2} + |b|^{1/2}$ for real $a, b$. Deduce that $d$ is a metric on $\ell^{1/2}$, and show that addition and scalar multiplication are continuous for $d$.
5. (A) Show that an intersection of convex sets is convex, and that a convex set contains $t_1 x_1 + \dots + t_N x_N$ for $x_i$ in the set and $t_i \ge 0$ with $\sum_i t_i = 1$. *Hint:* induction on $N$.
6. (B) Show that the closure of a convex set in a topological vector space over $\mathbb{R}$ is convex.
7. (C) Let $B : E \times F \to \mathbb{R}$ be a pairing and $\ell : E \to \mathbb{R}$ a linear functional that is continuous for $\sigma(E, F)$. Show that $\ell = B(\cdot, y)$ for some $y \in F$. *Hint:* $|\ell| \le 1$ on a set $\{x : |B(x, y_i)| < \varepsilon, i \le n\}$, so $\ell$ vanishes on $\bigcap_i \ker B(\cdot, y_i)$; then use the linear algebra of finitely many functionals.

### Notes and history

The notation $\sigma(E, F)$ for the weak topology of a pairing is the one of the textbooks of Bourbaki and of Schaefer. Locally convex spaces are the setting of the Hahn and Banach theorem in its geometric form, of the theorem of Banach and Alaoglu and of the theorem of Krein and Milman. The spaces $\ell^p$ with $0 < p < 1$ are the standard examples of complete metric topological vector spaces that are not locally convex.

### Reference

<?reference?>
