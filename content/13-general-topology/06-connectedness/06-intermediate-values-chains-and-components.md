---
title: Intermediate values, chain arguments and the number of components
kind: theory
modules:
  - Mathlib.Topology.Order.IntermediateValue
  - Mathlib.Topology.Connected.Clopen
  - Mathlib.Topology.Connected.CardComponents
  - Mathlib.Topology.DiscreteQuotient
explains:
  E2: [IsPreconnected.intermediate_value, intermediate_value_univ, intermediate_value_Icc', PreconnectedSpace.induction₂, IsOpenMap.enatCard_connectedComponents_le_encard_preimage_singleton, DiscreteQuotient.ofLE]
  E1: auto
lower:
  IsPreconnected.intermediate_value: "the form of intermediate_value_Icc for any preconnected set in any space; its proof is the first half of the proof of the intermediate value theorem in Section 1"
  intermediate_value_univ: "the special case of IsPreconnected.intermediate_value with the set univ of a preconnected space"
  intermediate_value_Icc': "a variant of intermediate_value_Icc with the interval Icc (f b) (f a) for a decreasing direction"
  PreconnectedSpace.induction₂: "a form of the clopen characterisation preconnectedSpace_iff_clopen for relations, used to propagate a local property along a connected space"
  IsOpenMap.enatCard_connectedComponents_le_encard_preimage_singleton: "the counting step behind IsOpenMap.finite_connectedComponents_of_finite_preimage_singleton of Section 5"
  DiscreteQuotient.ofLE: "the API of the order on DiscreteQuotient: the transition map between two comparable discrete quotients, used to state DiscreteQuotient.exists_of_compat"
families: []
requires: [V04, V13.C01, V13.C02, V13.C04, V13.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Intermediate values, chain arguments and the number of components

### Overview

Section 1 proves that a continuous image of a preconnected set is preconnected, and that the preconnected subsets of $\mathbb{R}$ are the intervals. Together the two facts give the intermediate value theorem. This section collects the supporting results that a student uses each time connectedness enters a proof. They fall into three groups.

The first group is the intermediate value theorem in its general form. The source can be any preconnected set in any space, and the target can be any linear order with a closed order relation. The textbook form on $[a, b]$ and its variants are special cases. The second group is the chain principle. On a connected space, a relation that holds between near points and that is symmetric and transitive holds between all points. This is the abstract form of the arguments "a locally constant function is constant" and "each two points are joined by a chain of small steps". The third group counts components. An open and closed map onto a connected space hits each component of its source, so each fiber has at least as many points as the source has components. The section ends with the transition maps between discrete quotients, which describe how the clopen partitions of a space refine each other.

The proofs use only Section 1 and the definitions of Sections 4 and 5. They are short, and each one isolates one idea.

### Definitions

The target of the intermediate value theorem need not be $\mathbb{R}$. A linear order $\alpha$ with a topology has an *order closed topology* when the set $\{(x, y) : x \le y\}$ is closed in $\alpha \times \alpha$. Then each ray $\{x : x \le c\}$ is closed, so each ray $\{x : x > c\}$ and each ray $\{x : x < c\}$ is open. The class is `OrderClosedTopology`. The order topology of a linear order is order closed, so $\mathbb{R}$, $\mathbb{Q}$ and $[0, \infty]$ are examples.

A *discrete quotient* of $X$ is an equivalence relation on $X$ whose classes are open, so that the quotient space is discrete. Section 4 describes the structure `DiscreteQuotient` and its order: $A \le B$ when the relation of $A$ implies the relation of $B$, so that $A$ is the finer partition.

**Definition (Transition map).** Let $A \le B$ be discrete quotients of $X$. The transition map $X/A \to X/B$ sends the class $[x]_A$ to the class $[x]_B$. It is well defined because $A \le B$: if $x$ and $x'$ are related by $A$, they are related by $B$.

The transition maps are the bonding maps of the inverse system of all discrete quotients. They compose: the map for $A \le B$ followed by the map for $B \le C$ is the map for $A \le C$. On a compact space the map from the space to the limit of this system is surjective, and Section 4 states this as `DiscreteQuotient.exists_of_compat`.

::: mathlib
`DiscreteQuotient.ofLE` · `Mathlib.Topology.DiscreteQuotient`

The map takes the proof `h : A ≤ B` as an argument. The lemma `DiscreteQuotient.ofLE_proj` says that it sends `A.proj x` to `B.proj x`, and `DiscreteQuotient.ofLE_comp_ofLE` gives the composition rule.

<?decl DiscreteQuotient.ofLE?>
:::

### Theorems and proofs

#### The intermediate value theorem in general form

**Proposition.** Let $X$ be a topological space and let $\alpha$ be a linear order with an order closed topology. Let $S \subseteq X$ be preconnected, let $a, b \in S$, and let $f : X \to \alpha$ be continuous on $S$. Then $[f(a), f(b)] \subseteq f(S)$.

*Proof.* The image $f(S)$ is preconnected by the theorem on images of Section 1. Let $f(a) \le c \le f(b)$ and suppose that $c \notin f(S)$. The rays $U = \{x < c\}$ and $V = \{x > c\}$ are open, because the topology is order closed. They cover $f(S)$. Since $c \notin f(S)$, $f(a) \neq c$, so $f(a) < c$ and $f(S)$ meets $U$ at $f(a)$. In the same way $f(S)$ meets $V$ at $f(b)$. Since $U \cap V = \emptyset$, this contradicts the preconnectedness of $f(S)$. So $c \in f(S)$. $\square$

The proof is the first half of the proof of the intermediate value theorem in Section 1. The second half, that $[a, b]$ is preconnected, is the only place where the completeness of $\mathbb{R}$ enters.

::: mathlib
`IsPreconnected.intermediate_value` · `Mathlib.Topology.Order.IntermediateValue`

The hypotheses are `IsPreconnected s`, `a ∈ s`, `b ∈ s` and `ContinuousOn f s`, and the conclusion is `Icc (f a) (f b) ⊆ f '' s`. The step "a preconnected subset of the target contains the interval between two of its points" is `IsPreconnected.Icc_subset`.

<?decl IsPreconnected.intermediate_value?>
:::

**Corollary.** Let $X$ be a preconnected space, let $f : X \to \alpha$ be continuous, and let $a, b \in X$. Then each value between $f(a)$ and $f(b)$ is a value of $f$: $[f(a), f(b)] \subseteq f(X)$.

*Proof.* Apply the proposition to $S = X$, which is preconnected by hypothesis. $\square$

::: mathlib
`intermediate_value_univ` · `Mathlib.Topology.Order.IntermediateValue`

The class `PreconnectedSpace X` replaces the set, and the conclusion uses `Set.range f`. The form `intermediate_value_univ₂` compares two functions $f$ and $g$ and gives a point with $f(x) = g(x)$.

<?decl intermediate_value_univ?>
:::

**Corollary.** Let $\alpha$ be a densely ordered conditionally complete linear order with the order topology, let $a \le b$ in $\alpha$, and let $f$ be continuous on $[a, b]$. Then $[f(b), f(a)] \subseteq f([a, b])$.

*Proof.* The interval $[a, b]$ is preconnected by the theorem on intervals of Section 1, and it contains $a$ and $b$. Apply the proposition with the two points in the order $b, a$. $\square$

This is the form for a function that decreases from $f(a)$ to $f(b)$. The textbook statement "each value between $f(a)$ and $f(b)$ is taken" is the union of this corollary and the theorem of Section 1.

::: mathlib
`intermediate_value_Icc'` · `Mathlib.Topology.Order.IntermediateValue`

The same hypotheses as `intermediate_value_Icc`, with `Icc (f b) (f a)` in the conclusion. The unordered form is `intermediate_value_uIcc`.

<?decl intermediate_value_Icc'?>
:::

#### The chain principle

**Proposition.** Let $X$ be a preconnected space and let $P$ be a symmetric and transitive relation on $X$. Suppose that for each $x \in X$ the relation $P(x, y)$ holds for all $y$ in some neighbourhood of $x$. Then $P(x, y)$ holds for all $x, y \in X$.

*Proof.* Fix $x$ and let $A = \{y : P(x, y)\}$. Some $y$ near $x$ satisfies $P(x, y)$, and then $P(y, x)$ by symmetry, so $P(x, x)$ by transitivity and $x \in A$. The set $A$ is open: if $y \in A$ and $P(y, z)$ holds for all $z$ in a neighbourhood $W$ of $y$, then $P(x, z)$ holds on $W$ by transitivity. The set $A$ is closed: let $y \in \overline{A}$ and let $W$ be a neighbourhood of $y$ on which $P(y, \cdot)$ holds. Then $W$ meets $A$ at some $z$, so $P(x, z)$ and $P(z, y)$ hold, and $P(x, y)$ follows. A nonempty clopen set of a preconnected space is the whole space, by the clopen characterisation of Section 1. So $A = X$. $\square$

The principle turns a local statement into a global one. For a function $f$, the relation $f(x) = f(y)$ is symmetric and transitive, so a locally constant function on a preconnected space is constant. For a cover by open sets, the relation "$x$ and $y$ are joined by a finite chain of sets of the cover" is symmetric and transitive, and it holds near each point, so it holds everywhere.

::: mathlib
`PreconnectedSpace.induction₂` · `Mathlib.Topology.Connected.Clopen`

The symmetry is the class `Std.Symm P` and the transitivity is `IsTrans X P`. The local hypothesis is `∀ᶠ y in 𝓝 x, P x y`. The form `PreconnectedSpace.induction₂'` drops the symmetry and asks for `P x y ∧ P y x` near each point instead.

<?decl PreconnectedSpace.induction₂?>
:::

#### Counting components

**Proposition.** Let $f : X \to Y$ be an open and closed map, and let $Y$ be connected. Then for each $y \in Y$ the number of connected components of $X$ is at most the number of points of $f^{-1}(y)$, as cardinals in $\{0, 1, 2, \dots, \infty\}$.

*Proof.* Let $X = U_1 \cup \dots \cup U_n$ be a partition of $X$ into nonempty clopen sets. Each image $f(U_i)$ is open, since $f$ is open, and closed, since $f$ is closed. It is nonempty, and $Y$ is connected, so $f(U_i) = Y$ by the clopen characterisation of Section 1. So the fiber $f^{-1}(y)$ meets each $U_i$, and the sets $U_i$ are disjoint, so the fiber has at least $n$ points. If $X$ has finitely many components, each component is clopen, and the components form such a partition. If $X$ has infinitely many components, then for each $n$ there is a partition of $X$ into $n$ nonempty clopen sets, so the fiber is infinite. Indeed, suppose that $k$ is the largest number of pieces of such a partition, and take a partition $U_1, \dots, U_k$. A clopen subset of $U_i$ is clopen in $X$, so a proper nonempty one would give a partition with $k + 1$ pieces. So each $U_i$ is connected and clopen, so it is a component, and $X$ has only $k$ components. $\square$

The proof uses no continuity of $f$: openness and closedness alone force each clopen piece to map onto $Y$. Section 5 deduces from this proposition that $X$ has finitely many components when $f$ is also continuous, $Y$ has finitely many components and each fiber is finite. Covering maps with finite fibers are the main example.

::: mathlib
`IsOpenMap.enatCard_connectedComponents_le_encard_preimage_singleton` · `Mathlib.Topology.Connected.CardComponents`

The number of components is `ENat.card (ConnectedComponents X)` and the size of the fiber is `Set.encard (f ⁻¹' {y})`, both in `ℕ∞`. The finite form for one connected target is `IsOpenMap.finite_connectedComponents_of_finite_preimage_singleton_of_connectedSpace`.

<?decl IsOpenMap.enatCard_connectedComponents_le_encard_preimage_singleton?>
:::

### Examples

**Example (Antipodal points of the circle).** Let $T : S^1 \to \mathbb{R}$ be continuous, for example a temperature on the equator. Then some point $p$ has $T(p) = T(-p)$. Let $g(p) = T(p) - T(-p)$. The circle is connected, as Section 1 shows, and $g$ is continuous. Choose any $p_0$. Then $g(-p_0) = -g(p_0)$, so $0$ lies between $g(p_0)$ and $g(-p_0)$. The corollary for a preconnected space gives $p$ with $g(p) = 0$. The domain is the circle, which is not an interval, so the general form of the theorem is necessary here.

**Example (A decreasing function).** Let $f(x) = \cos x$ on $[0, \pi]$. Then $f(0) = 1$ and $f(\pi) = -1$, so $f(0) > f(\pi)$. The theorem of Section 1 with $[f(a), f(b)] = [1, -1] = \emptyset$ says nothing. The corollary for the interval $[f(b), f(a)] = [-1, 1]$ gives, for each $y \in [-1, 1]$, a point $x \in [0, \pi]$ with $\cos x = y$.

**Example (Locally constant functions).** Let $X$ be preconnected and let $f : X \to Y$ be locally constant. Let $P(x, y)$ be the relation $f(x) = f(y)$. It is symmetric and transitive. For each $x$ there is a neighbourhood on which $f$ is constant, so $P(x, y)$ holds for $y$ near $x$. The chain principle gives $f(x) = f(y)$ for all $x, y$. This is the proof of `IsLocallyConstant.apply_eq_of_isPreconnected` of Section 4 for the whole space.

**Example (Chains of discs).** Let $X \subseteq \mathbb{R}^2$ be open and connected. Say that $x \sim y$ when there are points $x = x_0, x_1, \dots, x_n = y$ of $X$ such that each segment $[x_{i-1}, x_i]$ lies in $X$. The relation is symmetric and transitive. Each $x$ has a disc $B(x, \varepsilon) \subseteq X$, and each $y$ in the disc satisfies $x \sim y$ with one segment. The chain principle gives $x \sim y$ for all $x, y \in X$. So each two points of a connected open set of the plane are joined by a polygonal path, which is the main step of the theorem on open connected sets in Section 2.

**Example (A product with a finite set).** Let $Y$ be connected and let $F$ be a finite discrete space with $k$ points. The projection $f : Y \times F \to Y$ is open. It is closed: a closed set of $Y \times F$ is a finite union of sets $C_j \times \{j\}$ with $C_j$ closed, and its image is the finite union of the sets $C_j$. Each fiber has $k$ points, and $Y \times F$ has exactly $k$ components, the sets $Y \times \{j\}$. So the bound of the proposition is sharp.

**Counterexample (A map that is open and not closed).** Let $X = (0, 1) \cup (1, 2)$ and $Y = (0, 2)$, and let $f$ be the inclusion. The map is open, since $X$ is open in $Y$. It is not closed, since $X$ is closed in $X$ and not closed in $Y$. The space $X$ has $2$ components, and the fiber $f^{-1}(1)$ is empty. So the proposition fails without the closedness of $f$.

### The library around it

- `IsPreconnected.intermediate_value`: a function continuous on a preconnected set takes each value between two of its values on the set.
- `intermediate_value_univ`: the same for a continuous function on a preconnected space, with `Set.range f` as the conclusion.
- `intermediate_value_Icc'`: the intermediate value theorem on `Icc a b` with the reversed interval `Icc (f b) (f a)`.
- `PreconnectedSpace.induction₂`: a symmetric and transitive relation that holds near each point of a preconnected space holds everywhere.
- `IsOpenMap.enatCard_connectedComponents_le_encard_preimage_singleton`: for an open and closed map onto a connected space, the number of components of the source is at most the size of each fiber.
- `DiscreteQuotient.ofLE`: the map between the quotients by two comparable discrete quotients.

The two point forms `IsPreconnected.intermediate_value₂` and `intermediate_value_univ₂` give a point where two functions agree. The constant form for maps into a discrete space is `Continuous.isConst_of_preconnectedSpace`. The map between discrete quotients along a continuous map is `DiscreteQuotient.map`, with the hypothesis `DiscreteQuotient.LEComap`.

### Exercises

1. (A) Show that a continuous function $f : S^1 \to \mathbb{R}$ is not injective.
2. (A) Let $f : [0, 1] \to [0, 1]$ be continuous with $f(0) = 1$ and $f(1) = 0$. Use the reversed form of the theorem to show that $f$ is surjective.
3. (B) Let $X$ be a connected space and let $\mathcal{U}$ be an open cover of $X$. Use the chain principle to show that for all $x, y \in X$ there are sets $U_1, \dots, U_n$ of $\mathcal{U}$ with $x \in U_1$, $y \in U_n$ and $U_i \cap U_{i+1} \neq \emptyset$.
4. (B) Show that the chain principle fails without symmetry: give a preconnected space and a transitive relation $P$ such that $P(x, y)$ holds for $y$ near $x$, but not for all $x, y$. Hint: on $\mathbb{R}$, consider the relation "$x \le 0$ or $y > 0$".
5. (B) Let $f : X \to Y$ be open, closed and continuous, with $Y$ connected and each fiber of size $2$. Show that $X$ has at most $2$ components, and give examples with $1$ and $2$ components.
6. (A) Let $A \le B \le C$ be discrete quotients of $X$. Show that the transition map for $A \le C$ is the composition of the maps for $A \le B$ and $B \le C$.

### Notes and history

The general form of the intermediate value theorem shows that the theorem has two parts: a statement about connectedness, valid in any space, and a statement about the real line, that intervals are connected. The chain principle is the topological form of the method of analytic continuation along chains of discs. The bound on the number of components by the size of a fiber is a lemma of the Stacks project on open and closed maps.

### Reference

<?reference?>
