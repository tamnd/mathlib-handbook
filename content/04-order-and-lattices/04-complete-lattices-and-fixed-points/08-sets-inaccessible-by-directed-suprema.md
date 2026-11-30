---
title: Sets inaccessible by directed suprema
kind: theory
modules:
  - Mathlib.Order.DirSupClosed
explains:
  E2: [DirSupInacc]
  E1: auto
lower:
  DirSupInacc: "the complement form of DirSupClosed: by dirSupClosed_compl a set is inaccessible exactly when its complement is closed under directed suprema"
families: []
requires: [V04.C01, V04.C03]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Sets inaccessible by directed suprema

### Overview

Section 7 of this chapter describes the sets that are closed under directed suprema: if a nonempty directed subset of the set has a least upper bound, then the set contains that bound. This section treats the complementary notion. A set $s$ is *inaccessible by directed suprema* if a directed family cannot reach a point of $s$ from outside $s$. If the least upper bound of a nonempty directed set $d$ is in $s$, then $d$ meets $s$.

The two notions are dual: a set is inaccessible exactly when its complement is closed. The inaccessible sets are the open sets of a topology on the order, and the inaccessible upper sets are the open sets of the Scott topology of domain theory. They also describe compact elements: an element $k$ is compact exactly when the set of the elements above $k$ is inaccessible.

The section proves the first properties of inaccessible sets. It proves the duality with closed sets, a stronger form of the definition with a tail of the directed set, the stability under unions and finite intersections, and the result that each lower set is inaccessible. In a linear order the condition "directed" is automatic. The section ends with the link to compact elements and to the Scott topology.

### Definitions

Let $P$ be a preorder. Recall from Chapter 1 that a set $d \subseteq P$ is *directed* if each two elements of $d$ have an upper bound in $d$. A least upper bound of $d$ is an upper bound of $d$ that is below each upper bound of $d$. In a preorder a set can have several least upper bounds, and any two of them are equivalent: each is below the other.

**Definition (Set inaccessible by directed suprema).** A set $s \subseteq P$ is *inaccessible by directed suprema* if for each nonempty directed set $d \subseteq P$ and each least upper bound $a$ of $d$ with $a \in s$, the intersection $d \cap s$ is nonempty.

The definition says that $s$ is a neighbourhood of each of its points for the convergence along directed sets. If a directed set "converges" to a point of $s$, then the directed set enters $s$. The open sets of a topology have the same property for convergent nets, and this is the reason for the link with the Scott topology below.

::: mathlib
`DirSupInacc` · `Mathlib.Order.DirSupClosed`

`DirSupInacc s` takes a set `s : Set α` of a preorder `α`. The definition quantifies over each nonempty set `d` with `DirectedOn (· ≤ ·) d` and each `a` with `IsLUB d a`, and asks for `(d ∩ s).Nonempty` when `a ∈ s`. The relative form `DirSupInaccOn D s` asks this only for the sets `d` of a family `D`, and `dirSupInaccOn_univ` says that the two forms agree for `D = univ`.

<?decl DirSupInacc?>
:::

The empty set and the set $P$ are inaccessible (`DirSupInacc.empty` and `DirSupInacc.univ`). For the empty set there is no point $a \in s$. For $s = P$, the set $d \cap P = d$ is nonempty.

### Theorems and proofs

Let $P$ be a preorder, and let $s, t \subseteq P$. Write $s^c$ for the complement $P \setminus s$.

**Proposition.** The set $s$ is inaccessible by directed suprema if and only if $s^c$ is closed under directed suprema.

*Proof.* Suppose that $s$ is inaccessible. Let $d \subseteq s^c$ be nonempty and directed with a least upper bound $a$. If $a \in s$, then $d \cap s$ is nonempty, but $d \subseteq s^c$. So $a \in s^c$. Conversely, suppose that $s^c$ is closed. Let $d$ be nonempty and directed with a least upper bound $a \in s$. If $d \cap s$ is empty, then $d \subseteq s^c$, so $a \in s^c$, a contradiction. $\square$

This proposition is `dirSupClosed_compl`, and its two directions are `DirSupInacc.compl` and `DirSupInacc.of_compl`. By this duality, each result about inaccessible sets gives a result about closed sets, and the converse is also true.

**Proposition (Tail form).** The set $s$ is inaccessible by directed suprema if and only if for each nonempty directed set $d$ with a least upper bound $a \in s$ there is $b \in d$ such that each $x \in d$ with $b \le x$ is in $s$.

*Proof.* The condition implies the definition: the element $b$ itself is in $d \cap s$. For the converse, let $s$ be inaccessible, and let $d$ be nonempty and directed with a least upper bound $a \in s$. Suppose that no $b$ has the property. Then for each $b \in d$ there is $x \in d \setminus s$ with $b \le x$. Let $e = d \setminus s$. The set $e$ is nonempty, because $d$ is nonempty. It is directed: for $x, y \in e$ there is $z \in d$ above $x$ and $y$, and then there is $w \in e$ with $z \le w$. Each element of $d$ is below an element of $e$, and $e \subseteq d$, so $d$ and $e$ have the same upper bounds. Thus $a$ is a least upper bound of $e$. Since $s$ is inaccessible, $e \cap s$ is nonempty. But $e \cap s = \emptyset$ by the definition of $e$, a contradiction. $\square$

The tail form is `dirSupInacc_iff_inter_subset`, with the set $\{x \in d \mid b \le x\}$ written as `Ici b ∩ d`. The proof shows a general principle: a cofinal part of a directed set is directed and has the same least upper bounds.

**Proposition.** If $s$ and $t$ are inaccessible by directed suprema, then $s \cup t$ and $s \cap t$ are inaccessible. The union of any family of inaccessible sets is inaccessible.

*Proof.* Let $d$ be nonempty and directed with a least upper bound $a$. For a family $(s_i)$ of inaccessible sets, suppose that $a \in \bigcup_i s_i$. Then $a \in s_i$ for some $i$, so $d \cap s_i$ is nonempty, and $d$ meets the union. The union $s \cup t$ is a special case. For the intersection, let $a \in s \cap t$. By the tail form, there are $b_1, b_2 \in d$ such that the elements of $d$ above $b_1$ are in $s$ and the elements of $d$ above $b_2$ are in $t$. Since $d$ is directed, there is $c \in d$ with $b_1 \le c$ and $b_2 \le c$. Then $c \in s \cap t$, so $d$ meets $s \cap t$. $\square$

Mathlib states these results as `DirSupInacc.union`, `DirSupInacc.inter`, `DirSupInacc.sUnion` and `DirSupInacc.iUnion`. Together with the empty set and $P$, they say that the inaccessible sets are the open sets of a topology on $P$. The intersection of an infinite family of inaccessible sets need not be inaccessible: see Example 2 below.

**Proposition.** Each lower set of $P$ is inaccessible by directed suprema. In particular, the set $\{x \in P \mid x \le c\}$ is inaccessible for each $c \in P$.

*Proof.* Let $s$ be a lower set. Let $d$ be nonempty and directed with a least upper bound $a \in s$. Take any $x \in d$. Then $x \le a$, because $a$ is an upper bound of $d$, and $s$ is a lower set, so $x \in s$. Thus $x \in d \cap s$. $\square$

This is `IsLowerSet.dirSupInacc`, and the form for the interval $(-\infty, c]$ is `DirSupInacc.Iic`. The dual statement is `IsUpperSet.dirSupClosed`: each upper set is closed under directed suprema.

**Proposition.** Let $P$ be a linear order. Then each subset of $P$ is directed. So $s$ is inaccessible by directed suprema if and only if each nonempty set $d$ with a least upper bound in $s$ meets $s$. In particular, the set $\{x \in P \mid c < x\}$ is inaccessible for each $c \in P$.

*Proof.* For $x, y \in d$, the larger of $x$ and $y$ is an upper bound of both in $d$, so $d$ is directed. For the last statement, the complement of $\{x \mid c < x\}$ is $\{x \mid x \le c\}$. It is closed under directed suprema: if $d \subseteq \{x \mid x \le c\}$, then $c$ is an upper bound of $d$, so each least upper bound $a$ of $d$ satisfies $a \le c$. By the first proposition, $\{x \mid c < x\}$ is inaccessible. $\square$

The criterion is `dirSupInacc_iff_of_linearOrder`, and the last statement is `DirSupInacc.Ioi`. The closedness of $(-\infty, c]$ that the proof uses is `DirSupClosed.Iic`, which holds in each preorder.

**Proposition (Compact elements).** An element $k$ of $P$ is compact if and only if the set $\{x \in P \mid k \le x\}$ is inaccessible by directed suprema.

*Proof.* By Section 7 of this chapter, $k$ is compact when for each nonempty directed set $d$ with a least upper bound $a$ and $k \le a$, some $x \in d$ satisfies $k \le x$. Let $u = \{x \mid k \le x\}$. The condition $k \le a$ says $a \in u$, and an element $x \in d$ with $k \le x$ is an element of $d \cap u$. So the two definitions are the same statement. $\square$

**Proposition.** Let $s$ be inaccessible by directed suprema, and let $a \le b$ and $b \le a$. Then $a \in s$ if and only if $b \in s$.

*Proof.* The set $\{a\}$ is nonempty and directed. The element $b$ is an upper bound of $\{a\}$, and each upper bound $c$ of $\{a\}$ satisfies $b \le a \le c$. So $b$ is a least upper bound of $\{a\}$. If $b \in s$, then $\{a\} \cap s$ is nonempty, so $a \in s$. The same argument with $a$ and $b$ exchanged gives the converse. $\square$

This is `DirSupInacc.mem_iff_of_antisymmRel`. In a partial order it says nothing, but in a preorder it shows that an inaccessible set is a union of classes of equivalent elements.

### Examples

**Example (The natural numbers).** In $\mathbb{N}$ with the usual order, each subset is inaccessible by directed suprema. Let $d \subseteq \mathbb{N}$ be nonempty with a least upper bound $a$. An infinite subset of $\mathbb{N}$ has no upper bound, so $d$ is finite. A nonempty finite set of natural numbers has a largest element $m$, and $m$ is its least upper bound, so $a = m \in d$. If $a \in s$, then $a \in d \cap s$. By the duality, each subset of $\mathbb{N}$ is also closed under directed suprema.

**Example (The real numbers).** In $\mathbb{R}$, the set $\{1\}$ is not inaccessible. The set $d = \{x \mid 0 \le x < 1\}$ is nonempty and directed, its least upper bound is $1$, and $d \cap \{1\} = \emptyset$. The same set $d$ shows that the interval $\{x \mid 1 \le x\}$ is not inaccessible. But for each $n \ge 1$ the set $s_n = \{x \mid 1 - 1/n < x\}$ is inaccessible, by the proposition for linear orders. The intersection of all the sets $s_n$ is $\{x \mid 1 \le x\}$. So an infinite intersection of inaccessible sets need not be inaccessible.

**Example (Compact elements of a power set).** Let $X$ be a set and let $P$ be the set of subsets of $X$, ordered by inclusion. A directed family $d$ of subsets has the union $\bigcup d$ as its least upper bound. Let $k = \{x\}$ be a singleton. If $\{x\} \subseteq \bigcup d$, then $x$ is in some member $A$ of $d$, and $\{x\} \subseteq A$. So the set of the subsets that contain $x$ is inaccessible, and $\{x\}$ is compact. Now let $A \subseteq X$ be infinite, and let $d$ be the family of the finite subsets of $A$. It is nonempty and directed, because the union of two finite subsets of $A$ is a finite subset of $A$. Its union is $A$, but no member of $d$ contains $A$. So the set of the subsets that contain $A$ is not inaccessible, and $A$ is not compact.

### The library around it

The file `Mathlib.Order.DirSupClosed` gives each result in two forms: for all nonempty directed sets, and for the nonempty directed sets of a family $D$. The relative forms have the suffix `On`, such as `DirSupInaccOn`, and `DirSupInacc.dirSupInaccOn` passes from the first form to the second. A smaller family gives a weaker condition, by `DirSupInaccOn.mono`. Several results of the relative form need the hypothesis that $D$ is a lower set of `Set (Set α)`, so that a part of a member of $D$ is again in $D$. The family `univ` of all sets is a lower set, so these results apply to it.

- `dirSupClosed_compl`: the complement of a set is closed under directed suprema exactly when the set is inaccessible.
- `dirSupInacc_compl`: the dual form, for the complement of a closed set.
- `DirSupInacc.of_inter_subset`: the tail condition implies that the set is inaccessible.
- `DirSupInacc.sUnion`: a union of a set of inaccessible sets is inaccessible.
- `DirSupInacc.mem_iff_of_antisymmRel`: an inaccessible set contains $a$ exactly when it contains each element equivalent to $a$.
- `dirSupInacc_iff_of_linearOrder`: in a linear order, the definition without the hypothesis that $d$ is directed.

The topology on the inaccessible sets is the *Scott-Hausdorff topology* `Topology.scottHausdorff`. Its definition uses the tail form, so the proposition about the tail form is exactly what identifies its open sets. The class `Topology.IsScottHausdorff` says that a topology is this one, and `Topology.IsScottHausdorff.isOpen_iff_dirSupInacc` states that its open sets are the inaccessible sets. The interior of each set is then inaccessible (`Topology.IsScottHausdorff.dirSupInacc_interior`). The Scott topology `Topology.IsScott` has fewer open sets: by `Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn`, a set is open exactly when it is an upper set and it is inaccessible. Dually, `Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed` describes the closed sets. These files belong to the topology of ordered spaces, a later volume of the handbook.

### Exercises

1. (A) Show that the set $\{x \in \mathbb{Q} \mid x^2 < 2 \text{ or } x < 0\}$ is inaccessible by directed suprema in $\mathbb{Q}$. *Hint:* it is a lower set.
2. (A) In the power set of a set $X$, show that the family of the nonempty subsets is inaccessible by directed suprema.
3. (B) Let $P$ be a finite partial order. Show that each nonempty directed subset of $P$ has a largest element, and conclude that each subset of $P$ is inaccessible by directed suprema.
4. (B) Let $f : P \to Q$ be a monotone map between preorders that sends each least upper bound of a nonempty directed set $d$ to a least upper bound of $f(d)$. Show that the preimage of an inaccessible subset of $Q$ is inaccessible in $P$.
5. (B) Let $P$ be $\mathbb{N}$ with a top element $\top$ added. Show that $\{\top\}$ is not inaccessible by directed suprema. Show that each $n \in \mathbb{N}$ is a compact element of $P$, but $\top$ is not.
6. (C) In the lattice of subgroups of a group $G$, show that the set of subgroups that contain a fixed element $g$ is inaccessible by directed suprema. Deduce that each cyclic subgroup is a compact element. *Hint:* the supremum of a directed family of subgroups is its union.

### Notes and history

Sets that are inaccessible by directed suprema appear in domain theory, in the definition of the Scott topology. The standard reference is the book *Continuous Lattices and Domains* of Gierz, Hofmann, Keimel, Lawson, Mislove and Scott, where the Scott open sets are the upper sets with this property. The Scott-Hausdorff topology without the condition "upper set" is also called the $d$-topology. In domain theory the compact elements are also called *finite* elements.

### Reference

<?reference?>
