---
title: Partitions of an element of a complete lattice
kind: theory
modules:
  - Mathlib.Order.Partition.Basic
  - Mathlib.Order.Partition.Equipartition
explains:
  E3: [Partition]
  E2: [Partition.existsUnique_of_mem_le, Partition.partOf, Partition.mem_iff_exists, sSupIndep_iff_pairwiseDisjoint, Partition.removeBot, Partition.instOrderTop, Partition.instSemilatticeInf, Partition.IsRepFun, Finpartition.IsEquipartition.exists_partPreservingEquiv]
  E1: auto
lower:
  Partition.removeBot: "a constructor of Partition from an independent set, used to build Partition.instOrderTop and Partition.instSemilatticeInf"
  Partition.instOrderTop: "the greatest element for the refinement order on Partition, the set with the one part s"
  Partition.instSemilatticeInf: "the meet of two partitions for the refinement order on Partition, in a frame"
  Partition.IsRepFun: "a tool to select one element in each class of Partition.Rel, which is at E2 in Section 10"
  Finpartition.IsEquipartition.exists_partPreservingEquiv: "a consequence of Finpartition.isEquipartition_iff_card_parts_eq_average for the definition Finpartition.IsEquipartition"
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

This section defines the structure `Partition s`, proves that independence of sets is pairwise disjointness, proves that each point of $u$ lies in exactly one part of a partition of $u$, and proves that refinement is a partial order. It then gives the greatest partition, the meet of two partitions in a frame, representative functions, and a numbering of the points of an equipartition. Section 10 of this chapter describes the other forms of partitions in the library. The section uses independence from Section 9.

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

**Proposition (Removing the bottom element).** Let $\alpha$ be a complete lattice, let $s \in \alpha$, and let $P \subseteq \alpha$ be an independent set with $\bigsqcup P = s$. Then $P \setminus \{\bot\}$ is a partition of $s$.

*Proof.* A subset $Q$ of an independent set $P$ is independent: for $x \in Q$, $\bigsqcup (Q \setminus \{x\}) \le \bigsqcup (P \setminus \{x\})$, so $x$ is disjoint from it. The set $P \setminus \{\bot\}$ does not contain $\bot$. Its supremum is $\bigsqcup P = s$, because $\bot$ does not change a supremum. $\square$

**Corollary (The greatest partition).** For each $s$ in a complete lattice, the set $\{s\} \setminus \{\bot\}$ is the greatest partition of $s$. It is $\{s\}$ if $s \ne \bot$, and it is $\emptyset$ if $s = \bot$.

*Proof.* The set $\{s\}$ is independent with supremum $s$, so the proposition gives a partition. If $s \ne \bot$, it is the greatest partition by part 3 of the theorem. If $s = \bot$, the empty set is the only partition of $\bot$, by the first example below, so it is the greatest. $\square$

**Proposition (The meet of two partitions in a frame).** Let $\alpha$ be a frame, that is a complete lattice with $x \sqcap \bigsqcup S = \bigsqcup_{y \in S} (x \sqcap y)$ for all $x$ and $S$. Let $P$ and $Q$ be partitions of $s$. Then
$$P \sqcap Q = \{p \sqcap q \mid p \in P,\ q \in Q,\ p \sqcap q \ne \bot\}$$
is a partition of $s$, and it is the greatest lower bound of $P$ and $Q$ for refinement.

*Proof.* Let $R$ be the set of all $p \sqcap q$ with $p \in P$ and $q \in Q$. Two distinct elements $p \sqcap q$ and $p' \sqcap q'$ of $R$ have $p \ne p'$ or $q \ne q'$, so they are disjoint, because distinct parts of a partition are disjoint. In a frame, a pairwise disjoint set is independent, by the remark after the theorem on independence in a lattice of sets. So $R$ is independent. The law of the frame, used two times, gives $\bigsqcup R = (\bigsqcup P) \sqcap (\bigsqcup Q) = s \sqcap s = s$. So $P \sqcap Q = R \setminus \{\bot\}$ is a partition, by the proposition on removing the bottom element. Each of its parts is below a part of $P$ and below a part of $Q$, so $P \sqcap Q \le P$ and $P \sqcap Q \le Q$. Let $T \le P$ and $T \le Q$, and let $x \in T$. Then $x \le p$ and $x \le q$ for some parts $p \in P$ and $q \in Q$. So $x \le p \sqcap q$, and $p \sqcap q \ne \bot$ because $x \ne \bot$. So $T \le P \sqcap Q$. $\square$

The lattice of the subsets of a type is a frame. So two partitions of a set have a meet, the partition into the nonempty intersections of their parts. A family of infinitely many partitions need not have a meet in a frame. The documentation of the module gives the frame of the open subsets of the Cantor space as an example.

**Definition (Representative function).** Let $P$ be a partition of a set $u \subseteq \beta$. A function $f : \beta \to \beta$ is a *representative function* for $P$ if $f(a) = a$ for $a \notin u$, $a \sim_P f(a)$ for $a \in u$, and $a \sim_P b$ gives $f(a) = f(b)$.

A representative function selects one element of each part. It makes the choice explicit, so that a construction that uses representatives can state its hypotheses on them.

**Proposition (Representative functions).** Let $P$ be a partition of a set $u \subseteq \beta$. A representative function $f$ for $P$ exists. For each such $f$ and $a \in u$, $f(a) = f(b)$ holds if and only if $a \sim_P b$, and $f(f(a)) = f(a)$ for each $a \in \beta$.

*Proof.* For existence, choose an element $r_t$ in each part $t$, by the axiom of choice. Put $f(a) = r_t$ for $a \in t$ and $f(a) = a$ for $a \notin u$. This is well defined because each $a \in u$ lies in exactly one part, and it satisfies the three conditions because the parts are the classes of $\sim_P$. Now let $f$ be a representative function and $a \in u$. If $a \sim_P b$, then $f(a) = f(b)$. Conversely, let $f(a) = f(b)$. Then $a \sim_P f(a)$. If $b \notin u$, then $f(b) = b$, so $a \sim_P b$. If $b \in u$, then $b \sim_P f(b) = f(a)$, and $a \sim_P b$ by symmetry and transitivity. Last, for $a \in u$ the relation $a \sim_P f(a)$ gives $f(a) = f(f(a))$, and for $a \notin u$ both sides are $a$. $\square$

**Proposition (Dealing an equipartition).** Let $s$ be a finite set with $n$ elements, and let $P$ be a finite partition of $s$ into $k$ parts such that the sizes of two parts differ by at most $1$. Then there is a bijection $f$ from $s$ to $\{0, 1, \dots, n - 1\}$ such that $a$ and $b$ lie in the same part if and only if $f(a) \bmod k = f(b) \bmod k$.

*Proof.* Write $n = qk + r$ with $0 \le r < k$. By Section 10, each part has $q$ or $q + 1$ elements, and since the sizes add up to $n$, exactly $r$ parts have $q + 1$ elements. Number the parts $t_0, \dots, t_{k-1}$ with the large parts first, and the elements of $t_i$ as $a_{i, 0}, a_{i, 1}, \dots$. Put $f(a_{i, j}) = jk + i$, as a dealer gives cards to $k$ players in turn. The values with $j < q$ are $0, \dots, qk - 1$, and the values with $j = q$ come from the $r$ large parts and are $qk, \dots, n - 1$. So $f$ is a bijection, and $f(a) \bmod k$ is the index of the part of $a$. $\square$

### Examples

**Example (The partition of the bottom element).** The element $\bot$ has exactly one partition, the empty set. Indeed, each part $x$ of a partition of $\bot$ satisfies $\bot < x \le \bot$, which is false, so there are no parts. The empty set is independent, does not contain $\bot$ and has supremum $\bot$. For $s \ne \bot$ the empty set is not a partition of $s$.

**Example (Refinement of the partitions of 30).** In the divisors of $30$, the partition $\{2, 3, 5\}$ refines $\{2, 15\}$, since $2 \mid 2$, $3 \mid 15$ and $5 \mid 15$. The partitions $\{2, 15\}$ and $\{3, 10\}$ are not comparable: $15$ divides neither $3$ nor $10$, and $10$ divides neither $2$ nor $15$.

**Example (Direct sums).** Let $V = \mathbb{R}^3$ in the lattice of its subspaces. The set of the three coordinate axes is a partition of $V$: each axis meets the plane spanned by the other two only in $0$, and the sum of the three axes is $V$. The set $\{\ell, W\}$ with a line $\ell$ and a plane $W$ that does not contain $\ell$ is also a partition of $V$. In general, a set of nonzero subspaces is a partition of $V$ when $V$ is their direct sum.

### The library around it

The module `Mathlib.Order.Partition.Basic` has the API: `Partition.disjoint` and `Partition.pairwiseDisjoint` for the parts, `Partition.le_def` and `Partition.existsUnique_of_mem_le` for refinement, `Partition.parts_top` for the greatest partition, and `Partition.removeBot`, which removes $\bot$ from an independent set. For partitions of a set, `Partition.sUnion_eq`, `Partition.mem_iff_exists`, `Partition.Rel`, `Partition.rel_rfl_iff`, `Partition.partOf`, `Partition.partOf_mem` and `Partition.rel_le_iff_le` are the statements of the theorems above. The theorem on independence of sets is `sSupIndep_iff_pairwiseDisjoint`, for an `Order.Frame`. Section 10 of this chapter compares `Partition` with `Setoid.IsPartition` and with `Finpartition`.

- `Partition.removeBot`: the partition `P \ {⊥}` of `s` built from a set `P` with `sSupIndep P` and `sSup P = s`, with the lemma `Partition.mem_removeBot`.
- `Partition.instOrderTop`: the greatest partition is `removeBot {s}`, by `Partition.top_def`, and `Partition.mem_top_iff` describes its parts.
- `Partition.instSemilatticeInf`: for an `Order.Frame`, the partitions of `s` form a meet-semilattice, and `Partition.mem_inf_iff` says that the parts of `P ⊓ Q` are the nonzero `p ⊓ q`.
- `Partition.IsRepFun`: the structure with the fields `Partition.IsRepFun.apply_of_notMem`, `Partition.IsRepFun.rel_apply` and `Partition.IsRepFun.apply_eq_apply`; the lemmas `Partition.IsRepFun.nonempty`, `Partition.IsRepFun.apply_eq_apply_iff_rel` and `Partition.IsRepFun.idem` are the proposition on representative functions.
- `Finpartition.IsEquipartition.exists_partPreservingEquiv`: for an equipartition `P` of a finset `s`, there is an equivalence `f` from `s` to `Fin` of the size of `s` such that `P.part a = P.part b` if and only if `f a` and `f b` have the same remainder modulo the number of parts.

### Exercises

1. (A) Show that the set $\{1, 2, 3, 4\}$ has $15$ partitions.
2. (A) List the five partitions of $30$ in the lattice of its divisors, and draw their refinement order.
3. (B) Let $P$ and $Q$ be partitions of a set $u$. Show that $P \le Q$ if and only if $a \sim_P b$ implies $a \sim_Q b$ for all $a, b$.
4. (B) Find a partition of $\mathbb{R}^2$ in the lattice of its subspaces with two parts, and show that a partition of $\mathbb{R}^2$ has at most two parts.
5. (B) Let $\alpha$ be a finite distributive lattice. Show that a set of elements of $\alpha$ is independent if and only if its elements are pairwise disjoint.
6. (B) In the lattice of the subsets of $\{1, 2, 3, 4\}$, compute the meet of the partitions $\{\{1, 2\}, \{3, 4\}\}$ and $\{\{1, 3\}, \{2, 4\}\}$, and of $\{\{1, 2, 3\}, \{4\}\}$ and $\{\{1, 2\}, \{3, 4\}\}$.
7. (A) Find the bijection of the proposition on dealing an equipartition for the partition $\{\{1, 2, 3\}, \{4, 5\}, \{6, 7\}\}$ of $\{1, \dots, 7\}$.
8. (C) Let $V$ be a finite-dimensional vector space and let $P$ be a finite set of nonzero subspaces. Show that $P$ is a partition of $V$ if and only if each $v \in V$ is a sum $\sum_{W \in P} w_W$ with $w_W \in W$ in exactly one way.

### Notes and history

The notion of a partition of an element of a lattice unifies the partitions of sets, the coprime factorizations of numbers and the direct sum decompositions of modules. Independent sets in a complete lattice are a part of the theory of modular lattices in Birkhoff, *Lattice Theory*.

### Reference

<?reference?>
