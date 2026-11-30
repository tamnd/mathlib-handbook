---
title: Perfect sets and the Cantor-Bendixson theorem
kind: theory
modules:
  - Mathlib.Topology.Perfect
explains:
  E3: [exists_countable_union_perfect_of_isClosed]
  E2: [preperfect_iff_perfect_closure, Perfect.splitting]
  E1: auto
lower:
  preperfect_iff_perfect_closure: "the converse of Preperfect.perfect_closure of Section 1 in a T1 space, a tool for the proof of exists_countable_union_perfect_of_isClosed"
  Perfect.splitting: "the first step of the construction of a Cantor set inside a perfect set, used by Perfect.exists_nat_bool_injection"
families: []
requires: [V01, V04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Perfect sets and the Cantor-Bendixson theorem

### Overview

Section 1 of this chapter defines a perfect set: a closed set with no isolated points. The Cantor set and each closed interval $[a, b]$ with $a < b$ are perfect. A finite set and the set $\mathbb{Z}$ are not perfect, since each of their points is isolated. This section asks how far an arbitrary closed set is from a perfect set.

The answer is the Cantor-Bendixson theorem. In a second countable space, each closed set $C$ is the union of a countable set and a perfect set. So a closed set is a perfect set together with a small remainder. For a closed subset of $\mathbb{R}$ this has a striking consequence. A nonempty perfect subset of $\mathbb{R}$ has the cardinality of the continuum. So a closed subset of $\mathbb{R}$ is either countable or of the cardinality of $\mathbb{R}$. The continuum hypothesis holds for closed sets of reals.

The section has three results. The first says that a set is preperfect if and only if its closure is perfect, in a $T_1$ space. The second is the Cantor-Bendixson theorem itself. The third splits a nonempty perfect set into two disjoint nonempty perfect sets. Repeated splitting builds a copy of the Cantor set inside each nonempty perfect set of a complete metric space, and this gives the cardinality statement above. Section 10 of this chapter describes the finer analysis of Cantor and Bendixson by derived sets indexed by ordinals.

### Definitions

The definitions are those of Section 1. A point $x$ is an accumulation point of a set $C$ if each open set $U$ with $x \in U$ contains a point $y \in C$ with $y \ne x$. A set $C$ is preperfect if each point of $C$ is an accumulation point of $C$. A set is perfect if it is closed and preperfect.

A space is second countable if its topology has a countable basis. Section 2 of this chapter defines this axiom. The space $\mathbb{R}$ is second countable: the open intervals with rational end points form a countable basis.

**Definition (Condensation point).** Let $C$ be a subset of a space $X$. A point $x \in X$ is a condensation point of $C$ if $U \cap C$ is uncountable for each open set $U$ with $x \in U$.

A condensation point of $C$ is an accumulation point of $C$, since an uncountable set $U \cap C$ has a point other than $x$. The converse fails: $0$ is an accumulation point of $\{1/n : n \ge 1\}$, but not a condensation point, since the set is countable. The proof of the Cantor-Bendixson theorem shows that the perfect part of a closed set $C$ is the set of the condensation points of $C$ that lie in $C$.

A space $X$ is a $T_{2\frac12}$ space if each two distinct points $x \ne y$ have open neighbourhoods $U \ni x$ and $V \ni y$ with $\overline{U} \cap \overline{V} = \emptyset$. Each metric space has this property: for $r = d(x, y)/3$ the closed balls of radius $r$ around $x$ and $y$ are disjoint. Chapter 4 studies this axiom in the hierarchy of separation axioms. Here it is used only in the splitting lemma.

### Theorems and proofs

The first result compares a set with its closure. Section 1 proved one direction in each space: the closure of a preperfect set is perfect. The other direction needs that points are closed.

**Proposition.** Let $X$ be a $T_1$ space and $C \subseteq X$. Then $C$ is preperfect if and only if $\overline{C}$ is perfect.

*Proof.* If $C$ is preperfect, then $\overline{C}$ is perfect by part 2 of the proposition on perfect sets in Section 1. Conversely, let $\overline{C}$ be perfect, let $x \in C$ and let $U$ be open with $x \in U$. Since $x \in \overline{C}$ and $\overline{C}$ is preperfect, $U$ contains a point $y \in \overline{C}$ with $y \ne x$. In a $T_1$ space the set $\{x\}$ is closed, so $U \setminus \{x\}$ is open, and it contains $y$. A point of the closure of $C$ lies in no open set that misses $C$, so $U \setminus \{x\}$ meets $C$. A point of $C \cap (U \setminus \{x\})$ is a point of $C$ in $U$ other than $x$. So $x$ is an accumulation point of $C$. $\square$

::: mathlib
`preperfect_iff_perfect_closure` · `Mathlib.Topology.Perfect`

The equivalence for a set `C` in a space with `[T1Space α]`. The direction from left to right is `Preperfect.perfect_closure`, which needs no separation axiom.

<?decl preperfect_iff_perfect_closure?>
:::

The hypothesis $T_1$ is needed. Let $X = \{a, b\}$ carry the indiscrete topology and let $C = \{a\}$. The only open set that contains $a$ is $X$, and it contains $b \ne a$, but $b \notin C$. So $a$ is an isolated point of $C$ and $C$ is not preperfect. The closure of $C$ is $X$, and $X$ is perfect: each open set that contains a point contains the other point.

The main theorem follows. The idea of the proof is to remove from $C$ each point that has a neighbourhood with only countably many points of $C$. A countable basis shows that the removed points form a countable set. What remains is closed, and it has no isolated points, because an isolated point would have a neighbourhood with only one point of the remainder and so with only countably many points of $C$.

**Theorem (Cantor and Bendixson).** Let $X$ be a second countable space and let $C \subseteq X$ be closed. There are sets $V$ and $D$ with $V$ countable, $D$ perfect and $C = V \cup D$.

*Proof.* Let $\mathcal{B}$ be a countable basis of $X$. Let $\mathcal{B}_0$ be the set of the $B \in \mathcal{B}$ such that $B \cap C$ is countable. Put

$$V = \bigcup_{B \in \mathcal{B}_0} (B \cap C), \qquad D = C \setminus V.$$

Then $C = V \cup D$, since $V \subseteq C$. Three steps prove the properties of $V$ and $D$.

*Step 1: $V$ is countable.* The set $\mathcal{B}_0$ is countable, since it is a subset of $\mathcal{B}$. Each set $B \cap C$ with $B \in \mathcal{B}_0$ is countable by the choice of $\mathcal{B}_0$. A countable union of countable sets is countable. So $V$ is countable.

*Step 2: $D$ is closed.* Let $W = \bigcup \mathcal{B}_0$. This is a union of open sets, so it is open. A point of $C$ lies in $V$ if and only if it lies in $W$. So $D = C \setminus W = C \cap (X \setminus W)$. This is the intersection of two closed sets, so it is closed.

*Step 3: $D$ has no isolated points.* Let $x \in D$ and let $U$ be open with $x \in U$. Assume that $U \cap D \subseteq \{x\}$, and derive a contradiction. Since $\mathcal{B}$ is a basis, there is $B \in \mathcal{B}$ with $x \in B \subseteq U$. Then

$$B \cap C \subseteq (B \cap V) \cup (B \cap D) \subseteq V \cup \{x\}.$$

The right side is countable by Step 1. So $B \cap C$ is countable, and $B \in \mathcal{B}_0$. Then $x \in B \cap C \subseteq V$, which contradicts $x \in D = C \setminus V$. So $U$ contains a point of $D$ other than $x$, and $x$ is an accumulation point of $D$.

By Steps 2 and 3, $D$ is perfect, and by Step 1, $V$ is countable. $\square$

::: mathlib
`exists_countable_union_perfect_of_isClosed` · `Mathlib.Topology.Perfect`

The theorem for a closed set `C` in a space with `[SecondCountableTopology α]`. It gives `V` and `D` with `V.Countable`, `Perfect D` and `C = V ∪ D`. The proof in Mathlib takes a countable basis with `TopologicalSpace.exists_countable_basis`, as above. The union need not be disjoint in the statement, but the proof gives a disjoint one.

<?decl exists_countable_union_perfect_of_isClosed?>
:::

The proof gives more than the statement. The set $D$ is exactly the set of the points of $C$ that are condensation points of $C$. Let $x \in D$ and let $U$ be open with $x \in U$. Some $B \in \mathcal{B}$ has $x \in B \subseteq U$, and $B \notin \mathcal{B}_0$ since $x \notin V$. So $B \cap C$ is uncountable, and so is $U \cap C$. Conversely a point of $V$ lies in some $B \in \mathcal{B}_0$, and $B$ is an open set that meets $C$ in a countable set.

The perfect part need not be the largest perfect subset of $C$. In the space $\mathbb{Q}$ with the topology of $\mathbb{R}$, the closed set $C = \mathbb{Q}$ is perfect, since each rational number is a limit of other rational numbers. But each basic set meets $C$ in a countable set, so the proof gives $V = \mathbb{Q}$ and $D = \emptyset$. Section 10 of this chapter gives the largest perfect subset in each space, as the perfect kernel.

**Corollary.** Let $X$ be second countable and let $C \subseteq X$ be closed and uncountable. Then $C$ contains a nonempty perfect set.

*Proof.* Write $C = V \cup D$ by the theorem. If $D$ were empty, then $C = V$ would be countable. So $D$ is a nonempty perfect subset of $C$. $\square$

The library states this corollary as `exists_perfect_nonempty_of_isClosed_of_not_countable`.

The third result is the splitting lemma. It is the first step of the construction of a Cantor set inside a perfect set.

**Lemma (Splitting).** Let $X$ be a $T_{2\frac12}$ space and let $C \subseteq X$ be a nonempty perfect set. There are nonempty perfect sets $C_0, C_1 \subseteq C$ with $C_0 \cap C_1 = \emptyset$.

*Proof.* Let $x \in C$. Since $x$ is an accumulation point of $C$, there is $y \in C$ with $y \ne x$. Take open sets $U \ni x$ and $V \ni y$ with $\overline{U} \cap \overline{V} = \emptyset$. Put $C_0 = \overline{U \cap C}$ and $C_1 = \overline{V \cap C}$. First, $U \cap C$ is preperfect. Let $z \in U \cap C$ and let $W$ be open with $z \in W$. Then $W \cap U$ is open and contains $z$, so it contains a point of $C$ other than $z$, and this point lies in $U \cap C$. By part 2 of the proposition on perfect sets in Section 1, $C_0$ is perfect. It contains $x$, so it is nonempty. Since $C$ is closed and $U \cap C \subseteq C$, also $C_0 \subseteq C$. The same argument applies to $C_1$. Finally $C_0 \subseteq \overline{U}$ and $C_1 \subseteq \overline{V}$, so $C_0 \cap C_1 = \emptyset$. $\square$

::: mathlib
`Perfect.splitting` · `Mathlib.Topology.Perfect`

The lemma with the class `[T25Space α]`. The two steps of the proof are `Preperfect.open_inter` and `Perfect.closure_nhds_inter`. In a metric space the version `Perfect.small_diam_splitting` also makes the two pieces of diameter at most a given $\varepsilon > 0$.

<?decl Perfect.splitting?>
:::

In a complete metric space the splitting can go on forever. Split $C$ into $C_0$ and $C_1$, split each $C_i$ into $C_{i0}$ and $C_{i1}$, and so on, with diameters at most $2^{-n}$ at level $n$. Each infinite path $s \in \{0, 1\}^{\mathbb{N}}$ gives a decreasing sequence of nonempty closed sets with diameters that tend to $0$. Their intersection is a single point $f(s)$. Different paths give disjoint pieces from some level on, so $f$ is injective. This is `Perfect.exists_nat_bool_injection`: a nonempty perfect set in a complete metric space contains a continuous injective image of the Cantor space. In particular it has at least the cardinality of $\{0, 1\}^{\mathbb{N}}$, the continuum.

### Examples

**Example.** Let $C = \{0\} \cup \{1/n : n \ge 1\} \cup [2, 3]$ in $\mathbb{R}$. The set $C$ is closed: its complement is a union of open intervals, and the only accumulation point of the sequence $1/n$ is $0 \in C$. Take the basis of open intervals with rational end points. An interval that meets $[2, 3]$ in more than one point meets $C$ in an uncountable set. Each point $1/n$ lies in a rational interval that meets $C$ only in $\{1/n\}$. The point $0$ lies in the interval $(-1/2, 1/2)$, and this interval meets $C$ in the countable set $\{0\} \cup \{1/n : n \ge 3\}$. So the proof gives $V = \{0\} \cup \{1/n : n \ge 1\}$ and $D = [2, 3]$. The perfect part is the interval, and the countable part is the sequence with its limit.

**Example.** Let $C = \mathbb{Z}$ in $\mathbb{R}$. Each integer $k$ lies in the interval $(k - 1/2, k + 1/2)$, which meets $C$ only in $\{k\}$. So $V = \mathbb{Z}$ and $D = \emptyset$. A countable closed set has an empty perfect part in this decomposition.

**Example.** Let $K \subseteq [0, 1]$ be the Cantor set, the set of the numbers with a ternary expansion that uses only the digits $0$ and $2$. Let $x \in K$ and let $U$ be an open interval with $x \in U$. For $n$ large, $U$ contains the interval of length $3^{-n}$ of level $n$ of the construction that contains $x$. The part of $K$ in this interval is a copy of $K$ scaled by $3^{-n}$, so it is uncountable. Thus each point of $K$ is a condensation point of $K$, and the decomposition is $V = \emptyset$, $D = K$.

**Example.** The splitting lemma for $C = [0, 1]$ with $x = 0$ and $y = 1$ can use $U = (-1/3, 1/3)$ and $V = (2/3, 4/3)$. Their closures are disjoint. The pieces are $C_0 = \overline{U \cap C} = [0, 1/3]$ and $C_1 = [2/3, 1]$. Both are nonempty and perfect. The next level splits each piece again in the same way, and the points that survive each level form the Cantor set.

**Counterexample.** The theorem needs second countability. Let $X$ be an uncountable set with the discrete topology, and let $C = X$. Each point of $X$ is isolated, since $\{x\}$ is open. So the only perfect subset of $X$ is $\emptyset$. A decomposition $C = V \cup D$ would need $D = \emptyset$ and $V = X$, but $X$ is not countable. The space is not second countable: each basis contains each singleton $\{x\}$, and there are uncountably many of them.

### The library around it

The module `Mathlib.Topology.Perfect` defines `Preperfect C` and the structure `Perfect C`, with the two projections `Perfect.isClosed` and `Perfect.preperfect`. The criterion `preperfect_iff_nhds` states the definition with neighbourhoods. A space whose whole set of points is preperfect is a `PerfectSpace`. The steps of this section have these names.

| Lean name | Statement |
|---|---|
| `Preperfect.open_inter` | the trace of a preperfect set on an open set is preperfect |
| `Preperfect.perfect_closure` | the closure of a preperfect set is perfect |
| `Perfect.closure_nhds_inter` | for a perfect $C$ and an open $U$ that meets it, $\overline{U \cap C}$ is perfect and nonempty |
| `exists_perfect_nonempty_of_isClosed_of_not_countable` | an uncountable closed set in a second countable space contains a nonempty perfect set |

The metric part is in `Mathlib.Topology.MetricSpace.Perfect`. There `Perfect.small_diam_splitting` splits with small diameters, `Perfect.exists_nat_bool_injection` embeds the Cantor space in a nonempty perfect set of a complete metric space, and `IsClosed.exists_nat_bool_injection_of_not_countable` does the same for an uncountable closed set of a Polish space. Chapter 9 describes Polish spaces. The ordinal analysis of the derived sets is in `Mathlib.Topology.CantorBendixson`, with the perfect kernel `perfectKernel`. Section 10 describes it.

### Exercises

1. (A) Find the decomposition $C = V \cup D$ of the proof for $C = [0, 1] \cup \{2\}$ in $\mathbb{R}$.
2. (A) Show that a perfect set in a $T_1$ space with at least one point is infinite.
3. (B) Show that each nonempty perfect subset of $\mathbb{R}$ is uncountable. Hint: use the splitting lemma with small diameters and the completeness of $\mathbb{R}$.
4. (B) Let $X$ be second countable. Show that the set of isolated points of $X$ is countable.
5. (B) Let $X$ be second countable and let $C$ be closed. Show that the set $D$ of the proof does not depend on the choice of the countable basis. Hint: $D$ is the set of the points of $C$ that are condensation points of $C$.
6. (B) Show that each closed subset of $\mathbb{R}$ is countable or has the cardinality of $\mathbb{R}$.
7. (C) Find a countable closed subset $C$ of $\mathbb{R}$ such that the derived set $C'$, the derived set $C''$ of $C'$, and so on, are all nonempty. Hint: use the points $1/m + 1/n$ and their generalizations with more terms.

### Notes and history

The theorem carries the names of Cantor and Bendixson. The derived set of a set of reals comes from the study of trigonometric series, and its iteration along the ordinals is one of the sources of the ordinal numbers. The decomposition into a perfect set and a countable set is the first case of the perfect set property, which descriptive set theory extends from closed sets to Borel and analytic sets. The splitting construction is the standard proof that a nonempty perfect Polish space contains a copy of the Cantor space.

### Reference

<?reference?>
