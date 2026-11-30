---
title: Balanced and absolutely convex hulls
kind: theory
modules:
  - Mathlib.Analysis.LocallyConvex.Basic
  - Mathlib.Analysis.LocallyConvex.BalancedCoreHull
  - Mathlib.Analysis.LocallyConvex.AbsConvex
explains:
  E3: [Balanced, absConvexHull_eq_convexHull_balancedHull]
  E2: [balancedCore_eq_iInter, IsClosed.balancedCore, IsOpen.balancedHull, nhds_basis_closed_balanced, absConvexHull, closedAbsConvexHull, IsOpen.absConvexHull, Set.Nonempty.absConvexHull, TotallyBounded.absConvexHull, closedAbsConvexHull_closure_eq_closedAbsConvexHull, convexHull_union_neg_eq_absConvexHull, Absorbent.submodule_eq_top]
  E1: auto
lower:
  balancedCore_eq_iInter: "a formula for the balanced core, proved in a few lines from the definition of a balanced set"
  IsClosed.balancedCore: "a direct consequence of the formula for the balanced core, an intersection of closed sets"
  IsOpen.balancedHull: "a direct consequence of the formula for the balanced hull, a union of open sets"
  nhds_basis_closed_balanced: "a corollary of the facts on the balanced core of a neighborhood and of a closed set"
  absConvexHull: "a closure operator on sets, described by the theorem on the convex hull of the balanced hull"
  closedAbsConvexHull: "a closure operator on sets, the closed form of the absolutely convex hull"
  IsOpen.absConvexHull: "a direct consequence of the formula for the hull and of the openness of a convex hull"
  Set.Nonempty.absConvexHull: "a one line consequence of the inclusion of a set in its hull"
  TotallyBounded.absConvexHull: "a corollary of the convex hull of a totally bounded set and of the formula over the reals"
  closedAbsConvexHull_closure_eq_closedAbsConvexHull: "a general fact on closure operators, proved in two lines"
  convexHull_union_neg_eq_absConvexHull: "a corollary of the formula for the hull, with one convex combination"
  Absorbent.submodule_eq_top: "a short argument with one scalar, from the definition of an absorbent set"
families: []
requires: [V07, V13, V14, V16.C01]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Balanced and absolutely convex hulls

### Overview

A ball of a seminorm at $0$ is balanced: if $x$ is in the ball and $|a| \le 1$, then $a x$ is in the ball. The neighborhoods of $0$ in a locally convex space are made from such sets, so the balanced sets are the first tool of the theory. This section defines balanced sets and proves the facts on them that the rest of the chapter uses.

Each set $s$ has a largest balanced subset, the balanced core, and a smallest balanced superset, the balanced hull. The core is an intersection of multiples of $s$ and the hull is a union of multiples of $s$. From these two formulas come the topological facts: the core of a closed set is closed, the hull of an open set that contains $0$ is open, and in each topological vector space the closed balanced neighborhoods of $0$ form a basis. A set that is balanced and convex is absolutely convex. The absolutely convex hull of $s$ is the convex hull of its balanced hull, and over $\mathbb{R}$ it is the convex hull of $s \cup (-s)$.

Section 2 of this chapter lists the library around these sets. This section proves the main facts in full.

### Definitions

In this section, $\mathbb{K}$ is a normed field and $E$ is a vector space over $\mathbb{K}$. For a scalar $a$ and a set $s \subseteq E$, the set $a s$ is $\{a x \mid x \in s\}$. When $E$ has a topology, it is a topological vector space: addition and the scalar multiplication $\mathbb{K} \times E \to E$ are continuous. A field is nontrivially normed if it has an element $c$ with $0 < |c| < 1$.

**Definition (balanced set).** A set $s \subseteq E$ is balanced if $a s \subseteq s$ for each scalar $a$ with $|a| \le 1$.

So $s$ is balanced when $a x \in s$ for all $x \in s$ and all $a$ with $|a| \le 1$. For $a = 0$ the condition says that a nonempty balanced set contains $0$. For $a = -1$ it says that a balanced set is symmetric: $-s = s$. Over $\mathbb{R}$, a convex set is balanced if and only if it is symmetric, since $a x$ is on the segment from $-x$ to $x$ when $|a| \le 1$.

::: mathlib
`Balanced` · `Mathlib.Analysis.LocallyConvex.Basic`

The predicate `Balanced 𝕜 s` is defined over a seminormed ring `𝕜` with a scalar action on `E`, as `∀ a : 𝕜, ‖a‖ ≤ 1 → a • s ⊆ s`. The lemma `balanced_iff_smul_mem` gives the form with elements, `Balanced.zero_mem` gives $0 \in s$ for a nonempty balanced set, `Balanced.neg_eq` gives $-s = s$, and `balanced_iff_neg_mem` gives the criterion for convex sets over $\mathbb{R}$. The balls of a seminorm at $0$ are balanced by `Seminorm.balanced_ball_zero`.

<?decl Balanced?>
:::

**Definition (balanced core and balanced hull).** The balanced core of a set $s$ is the union of all balanced subsets of $s$. The balanced hull of $s$ is the intersection of all balanced sets that contain $s$.

Unions and intersections of balanced sets are balanced. So the core is the largest balanced subset of $s$ and the hull is the smallest balanced superset of $s$. Mathlib defines `balancedCore 𝕜 s` as the union, and `balancedHull 𝕜` as the `ClosureOperator` on sets of the predicate `Balanced 𝕜`.

**Definition (absolutely convex set and hulls).** A set is absolutely convex if it is balanced and convex. The absolutely convex hull of $s$ is the intersection of all absolutely convex sets that contain $s$. When $E$ has a topology, the closed absolutely convex hull of $s$ is the intersection of all closed absolutely convex sets that contain $s$.

An intersection of absolutely convex sets is absolutely convex, so the absolutely convex hull is the smallest absolutely convex superset of $s$. The same holds for the closed hull.

::: mathlib
`absConvexHull` · `Mathlib.Analysis.LocallyConvex.AbsConvex`

The predicate `AbsConvex 𝕜 s` is `Balanced 𝕜 s ∧ Convex 𝕜 s`. The hulls `absConvexHull 𝕜` and `closedAbsConvexHull 𝕜` are closure operators on `Set E`, so the general lemmas on closure operators give monotonicity and idempotence. The lemmas `subset_absConvexHull`, `absConvex_absConvexHull` and `absConvexHull_min` state that the hull contains $s$, is absolutely convex and is the smallest such set.

<?decl absConvexHull?>
<?decl closedAbsConvexHull?>
:::

### Theorems and proofs

**Theorem (balanced core).** Let $s \subseteq E$ with $0 \in s$. Then the balanced core of $s$ is
$$\bigcap_{|r| \ge 1} r s.$$

*Proof.* Let $T$ be the intersection. First, $T \subseteq s$, since $r = 1$ is one of the scalars. Next, $T$ is balanced. Let $x \in T$ and $|a| \le 1$. If $a = 0$, then $a x = 0$, and $0 = r \cdot 0 \in r s$ for each $r$, so $0 \in T$. If $a \ne 0$, let $|r| \ge 1$. Then $|a^{-1} r| \ge 1$, so $x \in (a^{-1} r) s$, and $a x \in r s$. So $a x \in T$. Last, $T$ contains each balanced subset $t$ of $s$. Let $x \in t$ and $|r| \ge 1$. Then $|r^{-1}| \le 1$, so $r^{-1} x \in t \subseteq s$, and $x = r (r^{-1} x) \in r s$. So $T$ is a balanced subset of $s$ that contains all the others, and it is the balanced core. $\square$

If $0 \notin s$, the core is empty, by `balancedCore_nonempty_iff`.

::: mathlib
`balancedCore_eq_iInter` · `Mathlib.Analysis.LocallyConvex.BalancedCoreHull`

The statement is `balancedCore 𝕜 s = ⋂ (r : 𝕜) (_ : 1 ≤ ‖r‖), r • s` under the hypothesis `(0 : E) ∈ s`, over a normed division ring.

<?decl balancedCore_eq_iInter?>
:::

**Corollary (core of a closed set).** If $E$ is a topological vector space and $U \subseteq E$ is closed, then the balanced core of $U$ is closed.

*Proof.* If the core is empty, it is closed. If not, it contains $0$, so $0 \in U$ and the theorem gives the core as the intersection of the sets $r U$ with $|r| \ge 1$. For $r \ne 0$, the map $x \mapsto r x$ is a homeomorphism of $E$ with inverse $x \mapsto r^{-1} x$, so $r U$ is closed. An intersection of closed sets is closed. $\square$

**Theorem (balanced hull).** For each $s \subseteq E$, the balanced hull of $s$ is
$$\bigcup_{|a| \le 1} a s.$$

*Proof.* Let $B$ be the union. It contains $s = 1 \cdot s$. It is balanced: if $|b| \le 1$ and $|a| \le 1$, then $b (a x) = (b a) x$ and $|b a| \le 1$. Each balanced set $t$ with $s \subseteq t$ contains $a s$ for $|a| \le 1$, so it contains $B$. So $B$ is the smallest balanced superset of $s$. $\square$

**Corollary (hull of an open set).** If $s \subseteq E$ is open and $0 \in s$, then the balanced hull of $s$ is open.

*Proof.* The term $a = 0$ of the union is $\{0\}$, and $\{0\} \subseteq s = 1 \cdot s$. So the hull is the union of the sets $a s$ with $0 < |a| \le 1$. Each of them is open, since $x \mapsto a x$ is a homeomorphism. $\square$

::: mathlib
`IsOpen.balancedHull` · `Mathlib.Analysis.LocallyConvex.BalancedCoreHull`

The formula is `balancedHull_eq_iUnion`, over a seminormed ring with `‖1‖ = 1`. The two corollaries are `IsClosed.balancedCore`, which needs a continuous scalar multiplication, and `IsOpen.balancedHull`, which needs only that each map `x ↦ a • x` is continuous.

<?decl IsClosed.balancedCore?>
<?decl IsOpen.balancedHull?>
:::

**Theorem (balanced neighborhoods).** Let $E$ be a topological vector space over a nontrivially normed field. If $U$ is a neighborhood of $0$, then the balanced core of $U$ is a neighborhood of $0$. If $E$ is a regular space, then the closed balanced neighborhoods of $0$ form a basis of the neighborhoods of $0$.

*Proof.* The scalar multiplication is continuous at $(0, 0)$ and $0 \cdot 0 = 0$. So there are $\rho > 0$ and a neighborhood $V$ of $0$ such that $c y \in U$ for all $|c| < \rho$ and $y \in V$. Since $\mathbb{K}$ is nontrivially normed, it has an element $c_0$ with $0 < |c_0| < \rho$. The set $W = c_0 V$ is a neighborhood of $0$, since $x \mapsto c_0 x$ is a homeomorphism that fixes $0$. For $|a| \le 1$, the set $a W = (a c_0) V$ is in $U$, since $|a c_0| < \rho$. So the balanced hull of $W$, the union of these sets, is a balanced subset of $U$. It is in the core of $U$, and the core contains the neighborhood $W$.

For the second claim, let $U$ be a neighborhood of $0$. Since $E$ is regular, $U$ contains a closed neighborhood $F$ of $0$. The core of $F$ is a neighborhood of $0$ by the first claim, it is closed by the corollary on closed sets, it is balanced, and it is in $F \subseteq U$. $\square$

Each topological group is a regular space, by the instance `IsTopologicalAddGroup.regularSpace`.

::: mathlib
`nhds_basis_closed_balanced` · `Mathlib.Analysis.LocallyConvex.BalancedCoreHull`

The first claim is `balancedCore_mem_nhds_zero`. The library replaces the nontrivially normed field by the condition that the filter of punctured neighborhoods of $0$ in `𝕜` is not trivial. The lemmas `nhds_basis_balanced` and `nhds_basis_open_balanced` give the bases of all balanced and of open balanced neighborhoods. The proof of `nhds_basis_closed_balanced` in the library takes the closure of a balanced neighborhood, with `Balanced.closure`, in place of the core of a closed one.

<?decl nhds_basis_closed_balanced?>
:::

**Theorem (absolutely convex hull).** For each $s \subseteq E$, the absolutely convex hull of $s$ is the convex hull of the balanced hull of $s$.

*Proof.* Let $C$ be the convex hull of the balanced hull $B$ of $s$. It is convex and contains $s$. It is balanced: a point of $C$ is $\sum_i t_i x_i$ with $x_i \in B$, $t_i \ge 0$ and $\sum_i t_i = 1$, and for $|a| \le 1$ the point $a \sum_i t_i x_i = \sum_i t_i (a x_i)$ is again in $C$, since $a x_i \in B$. So $C$ contains the absolutely convex hull $A$ of $s$. Conversely, $A$ is balanced and contains $s$, so it contains $B$. It is convex, so it contains $C$. $\square$

::: mathlib
`absConvexHull_eq_convexHull_balancedHull` · `Mathlib.Analysis.LocallyConvex.AbsConvex`

The statement holds over a nontrivially normed field with an order, since `convexHull 𝕜` needs an ordered field of scalars. The step for convex combinations is `Balanced.convexHull`. In the other order the inclusion is strict in general: `balancedHull_convexHull_subset_absConvexHull` gives only an inclusion, and the examples below show a strict one.

<?decl absConvexHull_eq_convexHull_balancedHull?>
:::

**Corollary (real case).** If $E$ is a real vector space, then the absolutely convex hull of $s$ is the convex hull of $s \cup (-s)$.

*Proof.* By the theorem, it is enough to show that $s \cup (-s)$ and the balanced hull $B$ of $s$ have the same convex hull. Since $\pm 1$ have norm $1$, $s \cup (-s) \subseteq B$. Conversely, a point of $B$ is $r x$ with $x \in s$ and $|r| \le 1$, and
$$r x = \tfrac{1 + r}{2} \, x + \tfrac{1 - r}{2} \, (-x)$$
is a convex combination of $x$ and $-x$. So $B$ is in the convex hull of $s \cup (-s)$. $\square$

::: mathlib
`convexHull_union_neg_eq_absConvexHull` · `Mathlib.Analysis.LocallyConvex.AbsConvex`

The statement is `convexHull ℝ (s ∪ -s) = absConvexHull ℝ s`, a `simp` lemma. The inclusion of the balanced hull is `balancedHull_subset_convexHull_union_neg`, with the same convex combination.

<?decl convexHull_union_neg_eq_absConvexHull?>
:::

**Corollary (open hulls).** Let $E$ be a topological vector space over an ordered normed field. If $s$ is open and $0 \in s$, then the absolutely convex hull of $s$ is open.

*Proof.* The balanced hull $B$ of $s$ is open, by the corollary on open sets. The convex hull of an open set is open: if $y = \sum_i t_i u_i$ is a convex combination of points of $B$ with $t_1 > 0$, then the set $y + t_1 (B - u_1)$ is open, contains $y$, and is in the convex hull, since its points are the convex combinations with $u_1$ replaced by a point of $B$. The theorem on the absolutely convex hull ends the proof. $\square$

::: mathlib
`IsOpen.absConvexHull` · `Mathlib.Analysis.LocallyConvex.AbsConvex`

The step on convex hulls is `IsOpen.convexHull`. The hypothesis $0 \in s$ is needed: the balanced hull of an open set that does not contain $0$ contains $\{0\} = 0 \cdot s$ and need not be open.

<?decl IsOpen.absConvexHull?>
:::

**Proposition (closed hulls).** Let $E$ be a topological vector space. The closed absolutely convex hull of the closure of $s$ is the closed absolutely convex hull of $s$. If $s$ is nonempty, its absolutely convex hull is nonempty.

*Proof.* Let $\overline{A}$ be the closed absolutely convex hull of $s$. It is closed and contains $s$, so it contains the closure of $s$. It is closed and absolutely convex, so it contains the closed absolutely convex hull of the closure. The other inclusion follows from $s \subseteq \overline{s}$ and the monotonicity of the hull. The second claim follows from the inclusion of $s$ in its hull. $\square$

::: mathlib
`closedAbsConvexHull_closure_eq_closedAbsConvexHull` · `Mathlib.Analysis.LocallyConvex.AbsConvex`

The first claim is a `simp` lemma. The second is `Set.Nonempty.absConvexHull`, one direction of `absConvexHull_nonempty`. The lemma `closedAbsConvexHull_eq_closure_absConvexHull` gives the closed hull as the closure of the hull, from `AbsConvex.closure`.

<?decl closedAbsConvexHull_closure_eq_closedAbsConvexHull?>
<?decl Set.Nonempty.absConvexHull?>
:::

**Proposition (totally bounded sets).** Let $E$ be a real locally convex space. If $s \subseteq E$ is totally bounded, then its absolutely convex hull is totally bounded.

*Proof idea.* The map $x \mapsto -x$ is uniformly continuous, so $s \cup (-s)$ is totally bounded. By the real case, it is enough to show that the convex hull of a totally bounded set $t$ is totally bounded. Let $V$ be a convex neighborhood of $0$. There is a finite set $F$ with $t \subseteq F + V$. Since $F + V$ is in the convex set $\operatorname{conv}(F) + V$, the convex hull of $t$ is in it. The set $\operatorname{conv}(F)$ is compact, as the image of a simplex, so it is in $G + V$ for a finite set $G$. So the convex hull of $t$ is in $G + V + V$, and $V + V$ is small when $V$ is small. $\square$

::: mathlib
`TotallyBounded.absConvexHull` · `Mathlib.Analysis.LocallyConvex.AbsConvex`

The step for convex hulls is `TotallyBounded.convexHull`, and the equivalence is `totallyBounded_absConvexHull`. With a completeness hypothesis, `isCompact_closedAbsConvexHull_of_totallyBounded` states that the closed absolutely convex hull of a totally bounded set is compact.

<?decl TotallyBounded.absConvexHull?>
:::

**Proposition (absorbent subspaces).** Let $\mathbb{K}$ be nontrivially normed. If a subspace $V$ of $E$ is absorbent, then $V = E$.

*Proof.* Let $x \in E$. Since $V$ absorbs $x$, there is $\rho$ with $x \in c V$ for all $|c| \ge \rho$. Since $\mathbb{K}$ is nontrivially normed, there is such a $c$, and $c \ne 0$. Then $x = c v$ with $v \in V$, and $x \in V$ since $V$ is a subspace. $\square$

So an absorbent set spans $E$, and a linear map is surjective when its image contains an absorbent set. This is `Absorbent.subset_range_iff_surjective`.

::: mathlib
`Absorbent.submodule_eq_top` · `Mathlib.Analysis.LocallyConvex.Basic`

The library proves the general form `Absorbent.eq_univ_of_smulMemClass` for each set closed under scalar multiplication, and deduces the statement for a `Submodule`.

<?decl Absorbent.submodule_eq_top?>
:::

### Examples

**Example (balanced sets of the line).** Over $\mathbb{R}$, the balanced subsets of $\mathbb{R}$ are $\emptyset$, $\{0\}$, the intervals $(-\rho, \rho)$ and $[-\rho, \rho]$ with $\rho > 0$, and $\mathbb{R}$. Indeed, if $x$ is in a balanced set $s$, then $s$ contains $a x$ for $|a| \le 1$, so it contains $[-|x|, |x|]$. So $s$ is a union of symmetric intervals, and such a union is one of the sets of the list. The balanced core of $[-1, 2]$ is $[-1, 1]$, and the balanced hull of $\{2\}$ is $[-2, 2]$.

**Example (the field matters).** In $\mathbb{R}^2$ over $\mathbb{R}$, the union of the two axes is balanced and not convex. In $\mathbb{C}$ over $\mathbb{R}$, the real line is balanced. In $\mathbb{C}$ over $\mathbb{C}$ it is not, since $i \cdot 1 \notin \mathbb{R}$ and $|i| = 1$. Over $\mathbb{C}$, a balanced set $s$ with $z \in s$ contains the closed disc of radius $|z|$, so the balanced subsets of $\mathbb{C}$ are the open and closed discs at $0$, $\emptyset$ and $\mathbb{C}$.

**Example (a disc that is not balanced).** The open disc of center $(1, 0)$ and radius $2$ in $\mathbb{R}^2$ contains $0$ and is not balanced, since it contains $(2.5, 0)$ and not $(-2.5, 0)$. For a convex set $s$ that contains $0$, the set $s \cap (-s)$ is balanced and contains each balanced subset of $s$. So the core of this disc is the set of points at distance less than $2$ from both $(1, 0)$ and $(-1, 0)$.

**Example (the order of the hulls).** In $\mathbb{R}^2$, let $s = \{(-1, 1), (1, 1)\}$. The real case gives the absolutely convex hull of $s$ as the convex hull of the four points $(\pm 1, \pm 1)$, the square $[-1, 1]^2$. The convex hull of $s$ is the segment from $(-1, 1)$ to $(1, 1)$, and its balanced hull is the set of points $a (x, 1)$ with $|a| \le 1$ and $|x| \le 1$, which is $\{(u, v) \mid |u| \le |v| \le 1\}$. This set is not convex: it contains $(1, 1)$ and $(1, -1)$ and not $(1, 0)$. So the balanced hull of the convex hull is in general smaller than the absolutely convex hull.

**Example (the unit ball of the first norm).** In $\mathbb{R}^n$, the absolutely convex hull of the basis vectors $e_1, \dots, e_n$ is the convex hull of the $2 n$ points $\pm e_i$, which is the set where $\sum_i |x_i| \le 1$.

### The library around it

Section 2 of this chapter lists the general lemmas on balanced sets: unions, intersections, images and closures. The type `AbsConvexOpenSets 𝕜 E` of the module `Mathlib.Analysis.LocallyConvex.AbsConvexOpen` uses the open hulls of this section, and the gauges of these sets give the seminorms of a locally convex space. In `Mathlib.Analysis.LocallyConvex.AbsConvex`, the lemmas `nhds_hasBasis_absConvex` and `nhds_hasBasis_absConvex_closed` give bases of absolutely convex neighborhoods of $0$ in a locally convex space.

### Exercises

1. (A) Show that the balanced core of $s$ is in $s$ and that $s$ is balanced if and only if its core is $s$, with `Balanced.balancedCore_eq`.
2. (A) Compute the balanced hull and the absolutely convex hull of the segment from $(1, 0)$ to $(1, 1)$ in $\mathbb{R}^2$.
3. (B) Give a set $s \subseteq \mathbb{R}$ with $0 \notin s$ for which the intersection of the sets $r s$ with $|r| \ge 1$ is not empty. Compare with the theorem on the balanced core.
4. (B) Show that the closure of a balanced set in a topological vector space is balanced. Deduce the second claim of the theorem on balanced neighborhoods from this fact, as in the library.
5. (B) Over $\mathbb{C}$, describe the absolutely convex hull of $\{1\}$ in $\mathbb{C}$, and the absolutely convex hull of $\{e_1, e_2\}$ in $\mathbb{C}^2$.
6. (C) Show that the open disc of center $(2, 0)$ and radius $1$ in $\mathbb{R}^2$ has a balanced hull that is not open, and find the point where it fails.

### Notes and history

Balanced sets, often called circled sets, and absolutely convex sets, often called disks, are the basic sets of the theory of topological vector spaces in the books of Bourbaki and of Schaefer. The facts of this section are the first steps of those books.

### Reference

<?reference?>
