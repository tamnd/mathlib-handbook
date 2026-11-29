---
title: Partitions of an element of a complete lattice
kind: theory
modules:
  - Mathlib.Order.Partition.Basic
explains:
  E3: [Partition]
  E2: [Partition.existsUnique_of_mem_le, Partition.partOf, Partition.mem_iff_exists, sSupIndep_iff_pairwiseDisjoint]
  E1: auto
families: []
requires: [V01, V04.C01]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Partitions of an element of a complete lattice

### Overview

A partition of a set $u$ is a family of nonempty, pairwise disjoint subsets whose union is $u$. Mathlib states this notion once, for an element $s$ of an arbitrary complete lattice: a partition of $s$ is a set of nonzero, independent elements whose supremum is $s$. In the lattice of the subsets of a type, it is a partition of a set in the usual sense. In other lattices it gives decompositions of a number into coprime factors and of a vector space into a direct sum.

This section defines the structure `Partition s`, proves that independence of sets is pairwise disjointness, proves that each point of $u$ lies in exactly one part of a partition of $u$, and proves that refinement is a partial order. Section 10 of this chapter describes the other forms of partitions in the library. The section uses independence from Section 9.

A *complete lattice* is a partial order in which each set $S$ has a supremum $\bigsqcup S$ and an infimum. Chapter 4 studies them. This section uses only the definition and two examples: the subsets of a type, with the union as supremum, and each finite lattice. Two elements $x$ and $y$ are *disjoint* if $x \sqcap y = \bot$.

### Definitions

**Definition (Independent set).** Let $\alpha$ be a complete lattice. A set $P \subseteq \alpha$ is *independent* if each $x \in P$ is disjoint from $\bigsqcup (P \setminus \{x\})$.

Two distinct elements $x, y$ of an independent set are disjoint, since $y \le \bigsqcup (P \setminus \{x\})$ and so $x \sqcap y \le x \sqcap \bigsqcup (P \setminus \{x\}) = \bot$. The converse is false in general, as the counterexample below shows.

**Definition (Partition).** Let $\alpha$ be a complete lattice and let $s \in \alpha$. A *partition* of $s$ is a set $P \subseteq \alpha$ of *parts* such that

1. $P$ is independent;
2. $\bot \notin P$;
3. $\bigsqcup P = s$.

Each part $x \in P$ satisfies $\bot < x \le s$, since $x \ne \bot$ and $x \le \bigsqcup P$.

::: mathlib
`Partition` · `Mathlib.Order.Partition.Basic`

The structure `Partition s` has the fields `parts : Set α`, `sSupIndep'`, `bot_notMem'` and `sSup_eq'`, for `[CompleteLattice α]` and `s : α`. It is a `SetLike` type, so `x ∈ P` means that $x$ is a part, and the lemmas `Partition.sSupIndep`, `Partition.bot_notMem` and `Partition.sSup_eq` give the three conditions.

<?decl Partition?>
:::

**Example (The partitions of a set with three elements).** In the lattice of the subsets of $\{1, 2, 3\}$, a partition of $\{1, 2, 3\}$ is a partition in the usual sense, by the theorems below. There are five of them:
$$\{\{1, 2, 3\}\},\ \{\{1\}, \{2, 3\}\},\ \{\{2\}, \{1, 3\}\},\ \{\{3\}, \{1, 2\}\},\ \{\{1\}, \{2\}, \{3\}\}.$$
The first is the partition with one part, and the last is the partition into singletons.

**Example (Coprime factorizations).** Let $\alpha$ be the lattice of the divisors of $30$ under divisibility, with $\sqcup = \operatorname{lcm}$, $\sqcap = \gcd$ and $\bot = 1$. It is finite, so it is complete. Two divisors are disjoint when they are coprime. A set $P$ of divisors is independent when $\gcd(x, \operatorname{lcm}(P \setminus \{x\})) = 1$ for each $x \in P$, that is, when the elements of $P$ are pairwise coprime. So a partition of $30$ is a set of pairwise coprime divisors greater than $1$ with least common multiple $30$, for example $\{2, 15\}$ or $\{2, 3, 5\}$. The partitions of $30$ correspond to the partitions of the set $\{2, 3, 5\}$ of its prime factors, so there are five of them.

**Counterexample (Pairwise disjoint but not independent).** Let $\alpha$ be the lattice of the linear subspaces of $\mathbb{R}^2$, with $\bot = \{0\}$ and with the sum of subspaces as supremum. Let $\ell_1$, $\ell_2$, $\ell_3$ be three distinct lines through $0$. Any two of them meet only in $0$, so they are pairwise disjoint. But $\ell_2 + \ell_3 = \mathbb{R}^2$, so $\ell_1 \sqcap (\ell_2 \sqcup \ell_3) = \ell_1 \ne \bot$, and the set $\{\ell_1, \ell_2, \ell_3\}$ is not independent. So it is not a partition of $\mathbb{R}^2$, while $\{\ell_1, \ell_2\}$ is one.

### Theorems and proofs

**Theorem (Independence in a lattice of sets).** Let $\beta$ be a type and let $P$ be a set of subsets of $\beta$. Then $P$ is independent in the lattice of the subsets of $\beta$ if and only if its elements are pairwise disjoint.

*Proof.* An independent set is pairwise disjoint, by the remark after the definition. Conversely, let the elements of $P$ be pairwise disjoint, and let $x \in P$. Suppose $z \in x \cap \bigcup (P \setminus \{x\})$. Then $z \in y$ for some $y \in P$ with $y \ne x$, so $z \in x \cap y = \emptyset$, which is false. So $x \cap \bigcup (P \setminus \{x\}) = \emptyset$. $\square$

The proof uses that $\cap$ distributes over arbitrary unions. The same proof works in each lattice where $\sqcap$ distributes over arbitrary suprema, a *frame*. The lattice of subspaces is not a frame, which explains the counterexample.

**Theorem (Partitions of a set).** Let $u$ be a subset of a type $\beta$. A set $P$ of subsets of $\beta$ is a partition of $u$ in the lattice of the subsets of $\beta$ if and only if its elements are nonempty, pairwise disjoint and have union $u$. In this case each $a \in u$ lies in exactly one part of $P$.

*Proof.* In this lattice, $\bot = \emptyset$ and $\bigsqcup P = \bigcup P$. So the condition $\bot \notin P$ says that the parts are nonempty, the condition $\bigsqcup P = u$ says that their union is $u$, and independence is pairwise disjointness by the previous theorem. Let $a \in u$. Since $u = \bigcup P$, there is a part $t$ with $a \in t$. If also $a \in t'$ for a part $t'$, then $a \in t \cap t'$, so $t$ and $t'$ are not disjoint, and $t = t'$. $\square$

**Definition (The relation of a partition).** Let $P$ be a partition of a set $u$. Two elements $a, b$ are *related*, $a \sim_P b$, if some part contains both of them. The *part* of $a$ is $\{b \mid a \sim_P b\}$.

**Theorem (Parts as classes).** Let $P$ be a partition of a set $u \subseteq \beta$. The relation $\sim_P$ is symmetric and transitive, and $a \sim_P a$ if and only if $a \in u$. For $a \in u$, the part of $a$ is the unique part of $P$ that contains $a$.

*Proof.* Symmetry is clear from the definition. Let $a \sim_P b$ and $b \sim_P c$, with $a, b \in t$ and $b, c \in t'$ for parts $t, t'$. Then $b \in t \cap t'$, so $t = t'$ by the previous theorem, and $a, c \in t$. So $a \sim_P c$. Next, $a \sim_P a$ if and only if $a$ lies in some part, that is $a \in \bigcup P = u$. Let $a \in u$ and let $t$ be the part with $a \in t$. If $b \in t$, then $a \sim_P b$. If $a \sim_P b$, then $a, b \in t'$ for a part $t'$, and $t' = t$, so $b \in t$. So the part of $a$ is $t$. $\square$

So $\sim_P$ is an equivalence relation on $u$, and its classes are the parts. It is not reflexive on $\beta$ when $u \ne \beta$: an element outside $u$ is not related to itself.

**Definition (Refinement).** Let $P$ and $Q$ be partitions of $s$. Then $P \le Q$, and $P$ *refines* $Q$, if each part of $P$ is below some part of $Q$.

**Theorem (Refinement is a partial order).** Let $\alpha$ be a complete lattice and $s \in \alpha$.

1. If $P \le Q$ and $x \in P$, the part $y \in Q$ with $x \le y$ is unique.
2. The relation $\le$ is a partial order on the partitions of $s$.
3. If $s \ne \bot$, the set $\{s\}$ is a partition of $s$, and it is the greatest partition.

*Proof.* 1. Let $x \le y$ and $x \le y'$ with $y, y' \in Q$ and $y \ne y'$. The parts $y$ and $y'$ are disjoint, so $x \le y \sqcap y' = \bot$, and $x = \bot$. This is false, since $x \in P$. So $y = y'$.

2. Reflexivity and transitivity are clear. Let $P \le Q$ and $Q \le P$, and let $x \in P$. There is $y \in Q$ with $x \le y$, and there is $x' \in P$ with $y \le x'$. Then $x \le x'$, and also $x \le x$, with $x, x' \in P$. Part 1, applied to $P \le P$, gives $x = x'$. So $x \le y \le x$, and $x = y \in Q$. So $P \subseteq Q$, and by symmetry $Q \subseteq P$.

3. A set with one element is independent, since $\bigsqcup \emptyset = \bot$. The element $s$ is not $\bot$, and $\bigsqcup \{s\} = s$. So $\{s\}$ is a partition. Each part $x$ of a partition of $s$ satisfies $x \le s$, so each partition is below $\{s\}$. $\square$

In the lattice of the subsets of $\{1, 2, 3\}$, the partition into singletons is the least partition, and the partition $\{\{1, 2, 3\}\}$ is the greatest. In a lattice of sets, $P \le Q$ if and only if $\sim_P$ implies $\sim_Q$.

### Examples

**Example (The partition of the bottom element).** The element $\bot$ has exactly one partition, the empty set. Indeed, each part $x$ of a partition of $\bot$ satisfies $\bot < x \le \bot$, which is false, so there are no parts. The empty set is independent, does not contain $\bot$ and has supremum $\bot$. For $s \ne \bot$ the empty set is not a partition of $s$.

**Example (Refinement of the partitions of 30).** In the divisors of $30$, the partition $\{2, 3, 5\}$ refines $\{2, 15\}$, since $2 \mid 2$, $3 \mid 15$ and $5 \mid 15$. The partitions $\{2, 15\}$ and $\{3, 10\}$ are not comparable: $15$ divides neither $3$ nor $10$, and $10$ divides neither $2$ nor $15$.

**Example (Direct sums).** Let $V = \mathbb{R}^3$ in the lattice of its subspaces. The set of the three coordinate axes is a partition of $V$: each axis meets the plane spanned by the other two only in $0$, and the sum of the three axes is $V$. The set $\{\ell, W\}$ with a line $\ell$ and a plane $W$ that does not contain $\ell$ is also a partition of $V$. In general, a set of nonzero subspaces is a partition of $V$ when $V$ is their direct sum.

### The library around it

The module `Mathlib.Order.Partition.Basic` has the API: `Partition.disjoint` and `Partition.pairwiseDisjoint` for the parts, `Partition.le_def` and `Partition.existsUnique_of_mem_le` for refinement, `Partition.parts_top` for the greatest partition, and `Partition.removeBot`, which removes $\bot$ from an independent set. For partitions of a set, `Partition.sUnion_eq`, `Partition.mem_iff_exists`, `Partition.Rel`, `Partition.rel_rfl_iff`, `Partition.partOf`, `Partition.partOf_mem` and `Partition.rel_le_iff_le` are the statements of the theorems above. The theorem on independence of sets is `sSupIndep_iff_pairwiseDisjoint`, for an `Order.Frame`. Section 10 of this chapter compares `Partition` with `Setoid.IsPartition` and with `Finpartition`.

### Exercises

1. (A) Show that the set $\{1, 2, 3, 4\}$ has $15$ partitions.
2. (A) List the five partitions of $30$ in the lattice of its divisors, and draw their refinement order.
3. (B) Let $P$ and $Q$ be partitions of a set $u$. Show that $P \le Q$ if and only if $a \sim_P b$ implies $a \sim_Q b$ for all $a, b$.
4. (B) Find a partition of $\mathbb{R}^2$ in the lattice of its subspaces with two parts, and show that a partition of $\mathbb{R}^2$ has at most two parts.
5. (B) Let $\alpha$ be a finite distributive lattice. Show that a set of elements of $\alpha$ is independent if and only if its elements are pairwise disjoint.
6. (C) Let $V$ be a finite-dimensional vector space and let $P$ be a finite set of nonzero subspaces. Show that $P$ is a partition of $V$ if and only if each $v \in V$ is a sum $\sum_{W \in P} w_W$ with $w_W \in W$ in exactly one way.

### Notes and history

The notion of a partition of an element of a lattice unifies the partitions of sets, the coprime factorizations of numbers and the direct sum decompositions of modules. Independent sets in a complete lattice are a part of the theory of modular lattices in Birkhoff, *Lattice Theory*.

### Reference

<?reference?>
