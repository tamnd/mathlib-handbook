---
title: Metric spaces and their topology
kind: theory
modules:
  - Mathlib.Topology.MetricSpace.Pseudo.Defs
  - Mathlib.Topology.MetricSpace.Defs
  - Mathlib.Topology.MetricSpace.Pseudo.Constructions
  - Mathlib.Topology.EMetricSpace.Defs
  - Mathlib.Topology.Bornology.Basic
  - Mathlib.Topology.MetricSpace.Basic
explains:
  E3: [PseudoMetricSpace, MetricSpace, Metric.ball, EMetricSpace, Bornology, Metric.isOpen_iff, Metric.tendsto_atTop, Metric.uniformContinuous_iff, Real.metricSpace, metricSpacePi]
  E2: [Dist, dist_self, dist_comm, dist_triangle, dist_nonneg, dist_eq_zero, Metric.mem_ball, Metric.closedBall, Metric.sphere, Metric.isOpen_ball, Metric.nhds_basis_ball, Metric.mem_nhds_iff, Metric.eventually_nhds_iff, Metric.mem_closure_iff, Metric.continuous_iff, Metric.continuousAt_iff, Metric.tendsto_nhds, Real.dist_eq, Bornology.IsBounded, Metric.isBounded_iff, Prod.pseudoMetricSpaceMax, Prod.dist_eq, Subtype.pseudoMetricSpace, PseudoEMetricSpace, EDist]
  E1: auto
lower:
  dist_triangle: "an axiom of PseudoMetricSpace, stated as a lemma; the section states it with the definition"
  dist_nonneg: "a two step consequence of the axioms, proved in the remarks of the definition"
  dist_eq_zero: "the axiom of separation of MetricSpace in the form of an equivalence"
  Metric.nhds_basis_ball: "the definition of the metric topology in the language of filter bases"
  Metric.mem_closure_iff: "part 3 of the epsilon delta theorem of the section, proved there"
  Metric.continuous_iff: "part 2 of the epsilon delta theorem of the section, proved there"
  Bornology.IsBounded: "the predicate of the bornology; the section gives E3 to Bornology and the metric form Metric.isBounded_iff"
families: []
requires: [V02, V04, V13.C01, V13.C02]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Metric spaces and their topology

### Overview

A metric on a set is a distance function that satisfies the triangle inequality. Each metric gives a topology, whose open sets are the sets that contain a ball around each of their points. In this topology the neighbourhood filter of a point has the balls as a basis, and so each filter statement of Chapter 2 has an $\varepsilon$ form.

Mathlib makes three choices that a student must know. First, the basic class is the pseudometric space, which allows distance $0$ between distinct points; a metric space is a pseudometric space with one more axiom. Second, a metric space carries its topology as data, and also a uniform structure (Chapter 7) and a bornology, the family of bounded sets. Third, the distance on a product is the maximum of the distances, not the Euclidean distance. The section also defines bornologies, the structures that record bounded sets, and gives the $\varepsilon$ forms of limits of sequences and of uniform continuity.

### Definitions

**Definition (Metric space).** A pseudometric on a set $X$ is a map $d : X \times X \to \mathbb{R}$ such that for all $x, y, z \in X$:

1. $d(x, x) = 0$;
2. $d(x, y) = d(y, x)$;
3. $d(x, z) \le d(x, y) + d(y, z)$.

It is a metric if also $d(x, y) = 0$ implies $x = y$.

*Remarks.* The axioms give $d(x, y) \ge 0$: by 3, 2 and 1, $0 = d(x, x) \le d(x, y) + d(y, x) = 2 d(x, y)$. So nonnegativity is not an axiom. An extended metric takes values in $[0, \infty]$. It permits points at infinite distance, as in the space of all functions $\mathbb{N} \to \mathbb{R}$ with the sup distance.

::: mathlib
`PseudoMetricSpace` · `Mathlib.Topology.MetricSpace.Pseudo.Defs`

The class has the field `dist` from the class `Dist`, the axioms `dist_self`, `dist_comm` and `dist_triangle`, and three more fields: an extended distance `edist`, a uniform structure `toUniformSpace` and a bornology `toBornology`, each with a proof that it agrees with `dist`. The extra fields are there so that a product or a subtype gets a topology equal by definition to the topology from its own instances. When a user builds an instance, the extra fields have default values.

<?decl PseudoMetricSpace?>
:::

::: mathlib
`MetricSpace` · `Mathlib.Topology.MetricSpace.Defs`

A metric space extends a pseudometric space with `eq_of_dist_eq_zero`. The lemma `dist_eq_zero` states `dist x y = 0 ↔ x = y`.

<?decl MetricSpace?>
:::

::: mathlib
`dist_triangle` · `Mathlib.Topology.MetricSpace.Pseudo.Defs`

The triangle inequality, `dist x z ≤ dist x y + dist y z`. Its variants `dist_triangle_left` and `dist_triangle_right` permute the points.

<?decl dist_triangle?>
:::

::: mathlib
`dist_nonneg` · `Mathlib.Topology.MetricSpace.Pseudo.Defs`

The distance is nonnegative, by the proof in the remarks.

<?decl dist_nonneg?>
:::

::: mathlib
`Real.dist_eq` · `Mathlib.Topology.MetricSpace.Pseudo.Defs`

On `ℝ` the distance is `|x - y|`.

<?decl Real.dist_eq?>
:::

**Definition (Balls).** Let $(X, d)$ be a pseudometric space, $x \in X$ and $r \in \mathbb{R}$. The open ball is $B(x, r) = \{y : d(y, x) < r\}$, the closed ball is $\bar B(x, r) = \{y : d(y, x) \le r\}$, and the sphere is $S(x, r) = \{y : d(y, x) = r\}$.

::: mathlib
`Metric.ball` · `Mathlib.Topology.MetricSpace.Pseudo.Defs`

`ball x ε = {y | dist y x < ε}`. Note the order `dist y x`. The lemma `mem_ball` unfolds membership. A ball of radius `ε ≤ 0` is empty, and no positivity hypothesis is needed to form it.

<?decl Metric.ball?>
:::

::: mathlib
`Metric.closedBall` · `Mathlib.Topology.MetricSpace.Pseudo.Defs`

The closed ball. It is closed by `Metric.isClosed_closedBall`. In a general metric space it need not be the closure of the open ball.

<?decl Metric.closedBall?>
:::

**Definition (Metric topology).** A set $U \subseteq X$ is open for $d$ if for each $x \in U$ there is an $\varepsilon > 0$ with $B(x, \varepsilon) \subseteq U$.

**Definition (Bounded set).** A set $A \subseteq X$ is bounded if there is a $C$ with $d(x, y) \le C$ for all $x, y \in A$.

::: mathlib
`Bornology.IsBounded` · `Mathlib.Topology.Bornology.Basic`

Mathlib defines boundedness through a bornology, a family of "bounded" sets closed under subsets and finite unions. A pseudometric space carries the bornology of the metrically bounded sets, and `Metric.isBounded_iff` gives the definition of the text. The bornology lets one notion of boundedness serve metric spaces and other structures.

<?decl Bornology.IsBounded?>
:::

::: mathlib
`Metric.isBounded_iff` · `Mathlib.Topology.MetricSpace.Pseudo.Defs`

A set is bounded if the distances between its points are bounded.

<?decl Metric.isBounded_iff?>
:::

**Definition (Bornology).** A bornology on a set $X$ is a family $\mathfrak{B}$ of subsets of $X$, called the bounded sets, such that: the empty set is bounded; each subset of a bounded set is bounded; the union of two bounded sets is bounded; and each singleton $\{x\}$ is bounded. The family of the complements $X \setminus A$ of the bounded sets $A$ is the cobounded filter.

Boundedness is not a topological property: the metrics $d$ and $\min(d, 1)$ give the same topology and different bounded sets (Exercise 4). Many theorems still need it, for example the theorem of Heine and Borel in Chapter 5. A bornology records boundedness as a structure of its own, as a topology records nearness. The first properties are in the proposition on bornologies below: finite sets are bounded, the cobounded family is a filter, and the bounded sets of a pseudometric space form a bornology.

::: mathlib
`Bornology` · `Mathlib.Topology.Bornology.Basic`

Mathlib turns the definition around: the class holds the filter `cobounded α` with the axiom `Bornology.le_cofinite`, that is, each cofinite set is cobounded. A set is bounded if its complement is in the filter, `Bornology.isBounded_def`. The constructor `Bornology.ofBounded` builds a bornology from the four axioms of the text, and each pseudometric space carries the instance `PseudoMetricSpace.toBornology`.

<?decl Bornology?>
:::

### Theorems and proofs

**Theorem (The metric topology).** The open sets of a pseudometric space form a topology. Each open ball is open, and for each $x$ the balls $B(x, \varepsilon)$ with $\varepsilon > 0$ form a basis of $\mathcal{N}(x)$. In particular, a set $U$ is open if and only if for each $x \in U$ there is an $\varepsilon > 0$ with $B(x, \varepsilon) \subseteq U$.

*Proof.* The sets $\emptyset$ and $X$ are open. If each $U_i$ is open and $x \in \bigcup U_i$, then $x \in U_j$ for some $j$, and a ball around $x$ in $U_j$ lies in the union. If $U, V$ are open and $x \in U \cap V$, choose $B(x, \varepsilon) \subseteq U$ and $B(x, \varepsilon') \subseteq V$; then $B(x, \min(\varepsilon, \varepsilon')) \subseteq U \cap V$.

Let $y \in B(x, r)$ and $\varepsilon = r - d(y, x) > 0$. For $z \in B(y, \varepsilon)$, the triangle inequality gives $d(z, x) \le d(z, y) + d(y, x) < \varepsilon + d(y, x) = r$. So $B(y, \varepsilon) \subseteq B(x, r)$, and $B(x, r)$ is open.

Each ball $B(x, \varepsilon)$ with $\varepsilon > 0$ is open and contains $x$, so it is a neighbourhood of $x$. If $N$ is a neighbourhood of $x$, then $N$ contains an open $U$ with $x \in U$, and $U$ contains some $B(x, \varepsilon)$. $\square$

::: mathlib
`Metric.isOpen_iff` · `Mathlib.Topology.MetricSpace.Pseudo.Defs`

The criterion for open sets in the theorem: `IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ball x ε ⊆ s`. In the text it is the definition of the metric topology. In Mathlib the topology comes from the uniform structure, and this lemma is proved from it.

<?decl Metric.isOpen_iff?>
:::

::: mathlib
`Metric.isOpen_ball` · `Mathlib.Topology.MetricSpace.Pseudo.Defs`

An open ball is open.

<?decl Metric.isOpen_ball?>
:::

::: mathlib
`Metric.nhds_basis_ball` · `Mathlib.Topology.MetricSpace.Pseudo.Defs`

`(𝓝 x).HasBasis (fun ε ↦ 0 < ε) (ball x)`. With `Filter.HasBasis.tendsto_iff` of Chapter 2, it gives each $\varepsilon$-$\delta$ statement below. The lemmas `Metric.mem_nhds_iff` and `Metric.eventually_nhds_iff` are its two direct forms.

<?decl Metric.nhds_basis_ball?>
:::

::: mathlib
`Metric.mem_nhds_iff` · `Mathlib.Topology.MetricSpace.Pseudo.Defs`

A set is a neighbourhood of `x` if it contains a ball around `x`.

<?decl Metric.mem_nhds_iff?>
:::

::: mathlib
`Metric.eventually_nhds_iff` · `Mathlib.Topology.MetricSpace.Pseudo.Defs`

A property holds near `x` if it holds at each `y` with `dist y x < ε`, for some `ε > 0`.

<?decl Metric.eventually_nhds_iff?>
:::

**Theorem ($\varepsilon$-$\delta$ forms).** Let $X$ and $Y$ be pseudometric spaces, $f : X \to Y$, $a \in X$, $b \in Y$ and $A \subseteq X$.

1. $\mathrm{Tendsto}\ f\ \mathcal{N}(a)\ \mathcal{N}(b)$ if and only if for each $\varepsilon > 0$ there is a $\delta > 0$ with $d(f(x), b) < \varepsilon$ whenever $d(x, a) < \delta$.
2. $f$ is continuous if and only if for each $a$ and each $\varepsilon > 0$ there is a $\delta > 0$ with $d(f(x), f(a)) < \varepsilon$ whenever $d(x, a) < \delta$.
3. $a \in \overline{A}$ if and only if for each $\varepsilon > 0$ there is a $y \in A$ with $d(a, y) < \varepsilon$.

*Proof.* (1) By the basis criterion for `Tendsto` with the bases of balls of $\mathcal{N}(a)$ and $\mathcal{N}(b)$, the statement says that for each $\varepsilon > 0$ there is a $\delta > 0$ with $f(B(a, \delta)) \subseteq B(b, \varepsilon)$.

(2) By Chapter 2, $f$ is continuous if and only if it tends to $\mathcal{N}(f(a))$ along $\mathcal{N}(a)$ for each $a$. Apply 1 with $b = f(a)$.

(3) By Chapter 2, $a \in \overline{A}$ if and only if each neighbourhood of $a$ meets $A$. Since the balls form a basis of $\mathcal{N}(a)$, this holds if and only if each ball $B(a, \varepsilon)$ meets $A$. $\square$

::: mathlib
`Metric.tendsto_nhds` · `Mathlib.Topology.MetricSpace.Pseudo.Defs`

For a general source filter: `Tendsto u f (𝓝 a) ↔ ∀ ε > 0, ∀ᶠ x in f, dist (u x) a < ε`. This form is often the most convenient.

<?decl Metric.tendsto_nhds?>
:::

::: mathlib
`Metric.continuousAt_iff` · `Mathlib.Topology.MetricSpace.Pseudo.Defs`

Continuity at a point in $\varepsilon$-$\delta$ form.

<?decl Metric.continuousAt_iff?>
:::

::: mathlib
`Metric.continuous_iff` · `Mathlib.Topology.MetricSpace.Pseudo.Defs`

Part 2 of the theorem.

<?decl Metric.continuous_iff?>
:::

::: mathlib
`Metric.mem_closure_iff` · `Mathlib.Topology.MetricSpace.Pseudo.Defs`

Part 3 of the theorem.

<?decl Metric.mem_closure_iff?>
:::

**Proposition (Bornologies).** Let $X$ be a set.

1. Let $\mathfrak{B}$ be a bornology on $X$. Each finite set is bounded, and the complements of the bounded sets form a filter that contains each cofinite set.
2. Conversely, let $F$ be a filter on $X$ that contains each cofinite set. The sets $A$ with $X \setminus A \in F$ form a bornology.
3. Let $(X, d)$ be a pseudometric space. The bounded sets of $d$ form a bornology.

*Proof.* 1. A finite set is empty or a finite union of singletons, so it is bounded by induction on the number of its points. The complement of $\emptyset$ is $X$. If $X \setminus A$ and $X \setminus B$ are complements of bounded sets, then their intersection $X \setminus (A \cup B)$ is one. If $X \setminus A \subseteq C$ with $A$ bounded, then $X \setminus C \subseteq A$ is bounded, so $C$ is a complement of a bounded set. So the complements form a filter. A cofinite set is the complement of a finite set, which is bounded.

2. The same steps in the other direction: $X \setminus \emptyset = X \in F$; if $A \subseteq B$ and $X \setminus B \in F$, then $X \setminus A \supseteq X \setminus B$ is in $F$; the complement of $A \cup B$ is the intersection of the two complements; and $X \setminus \{x\}$ is cofinite.

3. The empty set and each singleton are bounded with $C = 0$, and a subset of a set with $d(x, y) \le C$ for its points satisfies the same bound. Let $A$ and $B$ be bounded and nonempty, with bounds $C_A$ and $C_B$, and fix $a \in A$ and $b \in B$. For $x \in A$ and $y \in B$, the triangle inequality gives $d(x, y) \le d(x, a) + d(a, b) + d(b, y) \le C_A + d(a, b) + C_B$. Two points of $A$, or two points of $B$, satisfy a smaller bound. So $A \cup B$ is bounded. If $A$ or $B$ is empty, then $A \cup B$ is the other set. $\square$

::: mathlib
`Bornology.IsBounded.union` · `Mathlib.Topology.Bornology.Basic`

The union axiom in the filter form of Mathlib. The other axioms are `Bornology.isBounded_empty`, `Bornology.IsBounded.subset` and `Bornology.isBounded_singleton`, and part 1 is `Set.Finite.isBounded`. Part 3 is the instance `PseudoMetricSpace.toBornology`, with `Metric.isBounded_iff` as its description.

<?decl Bornology.IsBounded.union?>
:::

**Theorem (Limits of sequences in a pseudometric space).** Let $(X, d)$ be a pseudometric space, $(u_n)$ a sequence in $X$ and $a \in X$. Then $u_n \to a$, that is, $\mathrm{Tendsto}\ u\ \mathrm{atTop}\ \mathcal{N}(a)$, if and only if for each $\varepsilon > 0$ there is an $N$ with $d(u_n, a) < \varepsilon$ for all $n \ge N$. The same holds for a family $(u_n)_{n \in D}$ indexed by a nonempty directed set $D$.

*Proof.* Assume that $u_n \to a$ and let $\varepsilon > 0$. The ball $B(a, \varepsilon)$ is a neighbourhood of $a$, by the theorem on the metric topology. So $\{n : u_n \in B(a, \varepsilon)\} \in \mathrm{atTop}$. A member of $\mathrm{atTop}$ contains a set $\{n : n \ge N\}$, and for $n \ge N$, $d(u_n, a) < \varepsilon$.

Conversely, assume the condition, and let $V \in \mathcal{N}(a)$. The balls form a basis of $\mathcal{N}(a)$, so $B(a, \varepsilon) \subseteq V$ for some $\varepsilon > 0$. Choose $N$ for this $\varepsilon$. For $n \ge N$, $u_n \in B(a, \varepsilon) \subseteq V$. So $\{n : u_n \in V\}$ contains $\{n : n \ge N\}$, and it is in $\mathrm{atTop}$. The proof uses only that the sets $\{n : n \ge N\}$ form a basis of $\mathrm{atTop}$, and this holds on each nonempty directed set (Chapter 2, Section 1). $\square$

This theorem generalises the theorem on limits of sequences of real numbers of Chapter 2, Section 2, which is the case $X = \mathbb{R}$ with $d(x, y) = |x - y|$.

::: mathlib
`Metric.tendsto_atTop` · `Mathlib.Topology.MetricSpace.Pseudo.Defs`

The theorem, for `u : β → α` with `[Nonempty β] [SemilatticeSup β]`: `Tendsto u atTop (𝓝 a) ↔ ∀ ε > 0, ∃ N, ∀ n ≥ N, dist (u n) a < ε`. A semilattice with a supremum of two elements is directed, so the index can be $\mathbb{N}$ or a product $\mathbb{N} \times \mathbb{N}$.

<?decl Metric.tendsto_atTop?>
:::

**Theorem (Uniform continuity in a pseudometric space).** Let $X$ and $Y$ be pseudometric spaces. The uniform structure of $X$ (Chapter 7, Section 1) is the filter $\mathcal{U}_X$ on $X \times X$ whose members are the sets that contain $U_\varepsilon = \{(x, x') : d(x, x') < \varepsilon\}$ for some $\varepsilon > 0$. A map $f : X \to Y$ is uniformly continuous, that is, $f \times f$ tends to $\mathcal{U}_Y$ along $\mathcal{U}_X$, if and only if for each $\varepsilon > 0$ there is a $\delta > 0$ such that $d(f(x), f(x')) < \varepsilon$ for all $x, x'$ with $d(x, x') < \delta$.

*Proof.* Assume that $f$ is uniformly continuous and let $\varepsilon > 0$. The set $U_\varepsilon$ of $Y$ is in $\mathcal{U}_Y$, so $W = \{(x, x') : (f(x), f(x')) \in U_\varepsilon\}$ is in $\mathcal{U}_X$. So $W \supseteq U_\delta$ for some $\delta > 0$. If $d(x, x') < \delta$, then $(x, x') \in U_\delta \subseteq W$, so $d(f(x), f(x')) < \varepsilon$.

Conversely, assume the condition, and let $V \in \mathcal{U}_Y$. Then $V \supseteq U_\varepsilon$ for some $\varepsilon > 0$. Choose $\delta$ for this $\varepsilon$. The preimage of $V$ under $f \times f$ contains $U_\delta$, so it is in $\mathcal{U}_X$. So $f \times f$ tends to $\mathcal{U}_Y$ along $\mathcal{U}_X$. $\square$

The difference from continuity is the order of the quantifiers. For continuity, $\delta$ can depend on $\varepsilon$ and on the point $x$. For uniform continuity, one $\delta$ serves each pair of points.

::: mathlib
`Metric.uniformContinuous_iff` · `Mathlib.Topology.MetricSpace.Pseudo.Defs`

The theorem: `UniformContinuous f ↔ ∀ ε > 0, ∃ δ > 0, ∀ ⦃a b : α⦄, dist a b < δ → dist (f a) (f b) < ε`. The basis of the uniform structure by the sets $U_\varepsilon$ is `Metric.uniformity_basis_dist`.

<?decl Metric.uniformContinuous_iff?>
:::

**Theorem (Products).** Let $(X, d_X)$ and $(Y, d_Y)$ be pseudometric spaces and $d((x, y), (x', y')) = \max(d_X(x, x'), d_Y(y, y'))$. Then $d$ is a pseudometric on $X \times Y$, and its topology is the product topology.

*Proof.* The axioms 1 and 2 are clear. For 3, $d_X(x, x'') \le d_X(x, x') + d_X(x', x'') \le d((x,y),(x',y')) + d((x',y'),(x'',y''))$, and the same for $d_Y$; take the maximum. The ball for $d$ is a product of balls: $B((x, y), r) = B(x, r) \times B(y, r)$. A product of balls is open in the product topology, and each open box $U \times V$ that contains $(x, y)$ contains $B(x, r) \times B(y, r)$ with $r$ the smaller of the two radii for $U$ and $V$. So the two topologies have the same neighbourhood filters, and they are equal. $\square$

::: mathlib
`Prod.pseudoMetricSpaceMax` · `Mathlib.Topology.MetricSpace.Pseudo.Constructions`

The instance on `α × β` uses the max distance, `Prod.dist_eq`. The same holds for finite products `(i : ι) → α i`, with the sup distance. As a consequence, the distance on `ℝ × ℝ` and on `Fin 2 → ℝ` is not the Euclidean distance. The Euclidean space is the separate type `EuclideanSpace ℝ (Fin n)`, in the volume on inner product spaces.

<?decl Prod.pseudoMetricSpaceMax?>
:::

::: mathlib
`Prod.dist_eq` · `Mathlib.Topology.MetricSpace.Pseudo.Constructions`

The distance on a product is the maximum of the two distances.

<?decl Prod.dist_eq?>
:::

::: mathlib
`Subtype.pseudoMetricSpace` · `Mathlib.Topology.MetricSpace.Pseudo.Constructions`

A subtype gets the restricted distance. Its topology is the subspace topology of Chapter 1, by definition of the instance through `PseudoMetricSpace.induced`.

<?decl Subtype.pseudoMetricSpace?>
:::

**Theorem (The real line and finite products).**

1. The map $d(x, y) = |x - y|$ is a metric on $\mathbb{R}$. Its balls are the intervals $B(x, r) = (x - r, x + r)$, and its topology is the topology of $\mathbb{R}$ of Chapter 1, Section 2.
2. Let $I$ be a finite set and $(X_i, d_i)$ metric spaces for $i \in I$. Then $d(x, y) = \max_{i \in I} d_i(x_i, y_i)$, with $d(x, y) = 0$ for $I = \emptyset$, is a metric on $\prod_i X_i$. Its balls are the products of balls, $B(x, r) = \prod_i B(x_i, r)$, and its topology is the product topology.

*Proof.* 1. The value $|x - y|$ is $\ge 0$, and it is $0$ if and only if $x = y$. It is symmetric, since $|x - y| = |y - x|$. The triangle inequality $|x - z| \le |x - y| + |y - z|$ is the inequality $|s + t| \le |s| + |t|$ for $s = x - y$ and $t = y - z$. The condition $|y - x| < r$ means $x - r < y < x + r$, so $B(x, r) = (x - r, x + r)$. A set $U$ is open for $d$ if and only if each point of $U$ is the centre of an open interval in $U$. The open intervals are a basis of the topology of $\mathbb{R}$, and each open interval $(c, e)$ around $x$ contains the interval $(x - r, x + r)$ with $r = \min(x - c, e - x)$. So the two topologies have the same open sets.

2. The maximum exists since $I$ is finite. The value $d(x, y)$ is $\ge 0$, it is symmetric, and it is $0$ if and only if $d_i(x_i, y_i) = 0$ for each $i$, that is, $x = y$. For the triangle inequality, fix $i$: $d_i(x_i, z_i) \le d_i(x_i, y_i) + d_i(y_i, z_i) \le d(x, y) + d(y, z)$. Take the maximum over $i$. The condition $d(y, x) < r$ means $d_i(y_i, x_i) < r$ for each $i$, so $B(x, r) = \prod_i B(x_i, r)$. Since $I$ is finite, this product is a finite intersection of the sets $\pi_i^{-1}(B(x_i, r))$, so it is open in the product topology. Conversely, a basic open set $\bigcap_{k} \pi_{i_k}^{-1}(V_k)$ of the product topology that contains $x$ contains $\prod_i B(x_i, r)$ for $r$ the smallest of the finitely many radii with $B(x_{i_k}, r) \subseteq V_k$. So the two topologies have the same neighbourhood filters, and they are equal. $\square$

Both uses of finiteness in part 2 are needed. For $I = \mathbb{N}$ and $X_i = \mathbb{R}$, the supremum $\sup_i |x_i - y_i|$ can be $\infty$, and the product of the balls $B(0, 1)$ is not open in the product topology (Chapter 1, Section 3), since a basic open set restricts only finitely many coordinates.

::: mathlib
`Real.metricSpace` · `Mathlib.Topology.MetricSpace.Basic`

Part 1, as the instance on `ℝ`, with `Real.dist_eq`: `dist x y = |x - y|`. The instance is built from the pseudometric instance and the axiom that distance $0$ means equality. Mathlib then proves that its topology is the order topology.

<?decl Real.metricSpace?>
:::

::: mathlib
`metricSpacePi` · `Mathlib.Topology.MetricSpace.Basic`

Part 2, as the instance on `(b : β) → X b` with `[Fintype β]`. The distance is the supremum of the coordinate distances, and `dist_pi_lt_iff` says that `dist f g < r` holds if and only if `dist (f b) (g b) < r` for each `b`, for `r > 0`. So the distance on `Fin n → ℝ` is the max distance, not the Euclidean distance.

<?decl metricSpacePi?>
:::

### Examples

**Example (The discrete metric).** On any set put $d(x, y) = 1$ for $x \ne y$ and $d(x, x) = 0$. The ball $B(x, 1/2)$ is $\{x\}$, so each set is open, and the topology is discrete. The closed ball $\bar B(x, 1)$ is the whole space, while the closure of $B(x, 1) = \{x\}$ is $\{x\}$. So a closed ball need not be the closure of the open ball with the same radius.

**Example (A pseudometric that is not a metric).** On $\mathbb{R}^2$ put $d((x, y), (x', y')) = |x - x'|$. It satisfies 1 to 3, but $d((0, 0), (0, 1)) = 0$. The open sets are the sets $U \times \mathbb{R}$ with $U$ open in $\mathbb{R}$. The topology is not $T_0$ (Chapter 4): the points $(0, 0)$ and $(0, 1)$ have the same neighbourhoods.

**Counterexample (The cofinite topology is not metrizable).** Let $X$ be infinite with the cofinite topology. Two nonempty open sets $X \setminus F$ and $X \setminus G$, with $F$ and $G$ finite, meet, since $X$ is not the finite set $F \cup G$. In a metric space two distinct points $x$ and $y$ have the disjoint balls $B(x, r)$ and $B(y, r)$ with $r = d(x, y)/2$. So no metric on $X$ gives the cofinite topology.

**Example (Extended metrics).** On the set of all bounded and unbounded sequences $\mathbb{N} \to \mathbb{R}$, the value $\sup_n |u_n - v_n|$ can be $\infty$. It is an extended metric, and the predicate "at finite distance" is an equivalence relation whose classes are open.

::: mathlib
`EMetricSpace` · `Mathlib.Topology.EMetricSpace.Defs`

The class of extended metric spaces, with `edist : α → α → ℝ≥0∞`. Each metric space is an extended metric space with `edist x y = ENNReal.ofReal (dist x y)`. Several results, such as the Baire theorem and the theory of Lipschitz maps, are proved once for extended metrics.

<?decl EMetricSpace?>
:::

::: mathlib
`PseudoEMetricSpace` · `Mathlib.Topology.EMetricSpace.Defs`

The extended pseudometric spaces, the base class of the hierarchy.

<?decl PseudoEMetricSpace?>
:::

**Example (Open and not open sets of $\mathbb{R}$ and $\mathbb{R}^2$).** In $\mathbb{R}$, the set $(0, 1]$ is not open: each ball $(1 - r, 1 + r)$ around $1$ contains $1 + r/2 \notin (0, 1]$. The set $(0, \infty)$ is open: for $x > 0$, the ball $B(x, x)$ is $(0, 2x)$. In $\mathbb{R}^2$ with the max distance, the upper half plane $H = \{(x, y) : y > 0\}$ is open. For $(x, y) \in H$, the ball $B((x, y), y)$ is the open square $(x - y, x + y) \times (0, 2y)$, which lies in $H$. By the criterion for open sets, $H$ is open.

**Example (A limit in $\mathbb{R}^2$).** Let $u_n = (1/(n+1), 1 - 1/(n+1))$ in $\mathbb{R}^2$ with the max distance, and $a = (0, 1)$. Then $d(u_n, a) = \max(1/(n+1), 1/(n+1)) = 1/(n+1)$. For $\varepsilon > 0$, choose $N$ with $N \varepsilon > 1$. For $n \ge N$, $d(u_n, a) < 1/N < \varepsilon$. By the theorem on limits of sequences, $u_n \to a$. A family over the directed set $\mathbb{N} \times \mathbb{N}$: $v_{m, n} = 1/(m+1) + 1/(n+1)$ tends to $0$, since $v_{m, n} < \varepsilon$ when $m, n \ge N$ with $N \varepsilon > 2$.

**Example (The square is not uniformly continuous).** The map $f(x) = x^2$ on $\mathbb{R}$ is continuous. It is not uniformly continuous. Let $\varepsilon = 1$ and $\delta > 0$. Choose $x \ge 1/\delta$ and $x' = x + \delta/2$. Then $|x - x'| < \delta$, and $|x'^2 - x^2| = \delta x + \delta^2/4 > 1$. So no $\delta$ serves for $\varepsilon = 1$. The square root on $[0, \infty)$ is uniformly continuous. For $0 \le x \le x'$, $(\sqrt{x'} - \sqrt{x})^2 \le (\sqrt{x'} - \sqrt{x})(\sqrt{x'} + \sqrt{x}) = x' - x$. So $|\sqrt{x'} - \sqrt{x}| \le \sqrt{|x' - x|}$, and $\delta = \varepsilon^2$ serves for each $\varepsilon$.

**Example (Three bornologies).** On $\mathbb{R}$ with $d(x, y) = |x - y|$, a set is bounded if and only if it lies in an interval $[-C, C]$, and its complement then contains $\mathbb{R} \setminus [-C, C]$. On $\mathbb{R}$ with the metric $\min(|x - y|, 1)$, each set is bounded, and the cobounded filter has the empty set as a member. On any set, the finite sets form a bornology, and its cobounded filter is the cofinite filter. This is the smallest bornology, since each bornology contains the finite sets.

**Example (Balls in $\mathbb{R}^3$).** In $\mathbb{R}^3 = \prod_{i \in \{1, 2, 3\}} \mathbb{R}$ with the max distance, the ball $B(0, 1)$ is the open cube $(-1, 1)^3$, by part 2 of the theorem on the real line and finite products. The cube contains the Euclidean ball of radius $1$, since $x^2 + y^2 + z^2 < 1$ gives $|x|, |y|, |z| < 1$. The cube $(-1/\sqrt 3, 1/\sqrt 3)^3$ lies in the Euclidean ball of radius $1$, since there $x^2 + y^2 + z^2 < 3 \cdot (1/3) = 1$. The same holds around each centre and for each radius. So each ball of one metric contains a ball of the other with the same centre, and the two metrics give the same topology.

### The library around it

The classes are in `Mathlib.Topology.MetricSpace.Pseudo.Defs`, `Mathlib.Topology.MetricSpace.Defs` and `Mathlib.Topology.EMetricSpace.Defs`. The hierarchy is: `PseudoEMetricSpace` below `PseudoMetricSpace` and `EMetricSpace`, which are both below `MetricSpace`. The names of the balls and the metric lemmas live in the namespace `Metric`, so a file writes `open Metric` to use `ball` and `closedBall` without prefix. The extended analogues live in `EMetric`.

To build a metric space instance on a new type, give `dist` and the axioms; the defaults fill the topology and the uniformity. When a type already has a topology, an instance that forgets it creates two different topologies. The fix is to replace the fields with the existing ones, using `PseudoMetricSpace.replaceTopology` or `PseudoMetricSpace.replaceUniformity`.

The reference table at the end of the section lists the declarations of the modules.

### Exercises

1. (A) Show that $|d(x, z) - d(y, z)| \le d(x, y)$, and deduce that $x \mapsto d(x, z)$ is continuous.
2. (A) Show that closed balls are closed, and that the sphere $S(x, r)$ is closed.
3. (A) Show that in $\mathbb{R}$ the closure of $B(x, r)$ is $\bar B(x, r)$ for $r > 0$.
4. (B) Show that $d'(x, y) = \min(d(x, y), 1)$ is a metric with the same topology as $d$. Deduce that boundedness is not a topological property.
5. (B) Show that each metric space is first countable, and that a separable metric space is second countable.
6. (B) Show that the max distance, the sum distance $d_X + d_Y$ and the Euclidean distance on $X \times Y$ give the same topology.
7. (C) Let $X$ be a pseudometric space and $x \sim y$ if $d(x, y) = 0$. Show that $\sim$ is an equivalence relation and that $d$ induces a metric on $X/{\sim}$ whose topology is the quotient topology.
8. (A) Show that the open unit disc $\{(x, y) : x^2 + y^2 < 1\}$ is open in $\mathbb{R}^2$ with the max distance, with the criterion for open sets.
9. (A) Show with the theorem on limits of sequences that $((-1)^n/(n+1), 2^{-n}) \to (0, 0)$ in $\mathbb{R}^2$.
10. (B) Show that $f(x) = 1/x$ is uniformly continuous on $[1, \infty)$ and not uniformly continuous on $(0, 1]$.
11. (B) Let $X$ be an uncountable set. Show that the countable subsets of $X$ form a bornology. Describe its cobounded filter, and show that it is not the bornology of any metric on $X$. (Hint: $X$ is the union of the balls $B(x, n)$ for $n \in \mathbb{N}$.)
12. (A) Show that a sequence in a finite product $\prod_i X_i$ of metric spaces with the max distance tends to $x$ if and only if each coordinate sequence tends to $x_i$.

### Notes and history

Metric spaces were defined by Fréchet in his thesis of 1906, under the name "classes (E)", and named by Hausdorff in 1914. The choice of the max distance on products in Mathlib makes the product of metric spaces agree, as a uniform space, with the product of uniform spaces by definition, and it works for each finite product in the same way. The extra fields of `PseudoMetricSpace` are the "forgetful inheritance" pattern of Mathlib: a structure that determines another one carries it as a field, with a proof of agreement, so that two paths through the class hierarchy give equal instances by definition.

### Reference

<?reference?>
