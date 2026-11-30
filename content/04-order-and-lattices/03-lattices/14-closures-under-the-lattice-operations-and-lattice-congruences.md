---
title: Closures under the lattice operations and lattice congruences
kind: theory
modules:
  - Mathlib.Order.SupClosed
  - Mathlib.Order.Lattice.Congruence
explains:
  E2: [InfClosed, IsSublattice, infClosure, InfClosed.supClosure, SupClosed.infClosure, Set.Finite.supClosure, Set.Finite.infClosure, Set.Finite.latticeClosure, SemilatticeSup.toCompleteSemilatticeSup, SemilatticeInf.toCompleteSemilatticeInf, LatticeCon.inf, LatticeCon.sup, LatticeCon.ker]
  E1: auto
lower:
  InfClosed: "the order dual of SupClosed, which is at E2 in Section 8 of this chapter"
  IsSublattice: "the conjunction of SupClosed and InfClosed; the bundled form Sublattice is at E2 in Section 8"
  infClosure: "the order dual of supClosure, which is at E2 in Section 8 of this chapter"
  InfClosed.supClosure: "a step of the proof of supClosure_infClosure, the description of latticeClosure in a distributive lattice"
  SupClosed.infClosure: "the order dual of InfClosed.supClosure, a step of the proof of infClosure_supClosure"
  Set.Finite.supClosure: "a consequence of the description of supClosure by finite suprema"
  Set.Finite.infClosure: "the order dual of Set.Finite.supClosure"
  Set.Finite.latticeClosure: "a corollary of supClosure_infClosure with Set.Finite.supClosure and Set.Finite.infClosure"
  SemilatticeSup.toCompleteSemilatticeSup: "a constructor of CompleteSemilatticeSup whose proof is isLUB_supClosure"
  SemilatticeInf.toCompleteSemilatticeInf: "the order dual of SemilatticeSup.toCompleteSemilatticeSup, with isGLB_infClosure"
  LatticeCon.inf: "a field of the structure LatticeCon, the compatibility with the meet"
  LatticeCon.sup: "a field of the structure LatticeCon, the compatibility with the join"
  LatticeCon.ker: "an example of a LatticeCon, the kernel of a lattice homomorphism, which refines Setoid.ker"
families: []
requires: [V04.C01, V04.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Closures under the lattice operations and lattice congruences

### Overview

A subgroup of a group is a subset that is closed under the operations. The same idea works in a lattice, with two operations instead of one. A set can be closed under $\sqcup$, closed under $\sqcap$, or closed under both. For each of the three conditions there is a smallest closed set that contains a given set, its *closure*. Section 8 of this chapter is a guide to the Mathlib library for these sets. This section proves the main facts about them.

The results fit together as follows. The sup-closure of a set $s$ is the set of the finite suprema of elements of $s$, so the sup-closure of a finite set is finite. The lattice closure is harder, because $\sqcup$ and $\sqcap$ can alternate without end. In a distributive lattice the distributive law stops this: the lattice closure is the sup-closure of the inf-closure. So the lattice closure of a finite set is finite in a distributive lattice. The description by finite suprema also gives a way to build a complete join-semilattice from suprema of sup-closed sets only.

The second subject is the congruences of a lattice. A congruence is an equivalence relation that is compatible with $\sqcup$ and $\sqcap$. It plays the role of a normal subgroup: its classes form a lattice. The kernel of a lattice homomorphism is the standard example.

The section uses lattices from Section 1, distributive lattices from Section 2 and lattice homomorphisms from Section 4.

### Definitions

Let $\alpha$ be a lattice and let $s \subseteq \alpha$.

**Definition (Inf-closed set).** The set $s$ is *inf-closed* if $a \sqcap b \in s$ for all $a, b \in s$. Dually, $s$ is *sup-closed* if $a \sqcup b \in s$ for all $a, b \in s$.

Both notions need only one operation, so they make sense in a meet-semilattice and in a join-semilattice. An intersection of inf-closed sets is inf-closed, since each set of the family contains $a \sqcap b$.

**Definition (Sublattice).** The set $s$ is a *sublattice* if it is sup-closed and inf-closed.

A sublattice is a lattice with the operations of $\alpha$. The condition is about these operations, and not about the induced order: Section 8 gives a subset of a power set that is a lattice for the induced order but is not a sublattice.

**Definition (The closures).** The *inf-closure* of $s$ is the intersection of all inf-closed sets that contain $s$. It is the smallest inf-closed set that contains $s$. The *sup-closure* and the *lattice closure* of $s$ are defined in the same way, with sup-closed sets and with sublattices.

Each of the three closures is a closure operator on the subsets of $\alpha$: it is monotone, it is above the identity, and it is idempotent. Chapter 6 studies closure operators in general.

**Definition (Lattice congruence).** A *congruence* of $\alpha$ is an equivalence relation $\sim$ on $\alpha$ such that, for all $x, y, t \in \alpha$, $x \sim y$ implies $x \sqcap t \sim y \sqcap t$ and $x \sqcup t \sim y \sqcup t$.

A congruence is the relation "has the same image" for a map that keeps the operations. Its purpose is the quotient: by the propositions below, the classes $[x]$ form a lattice with $[x] \sqcap [y] = [x \sqcap y]$ and $[x] \sqcup [y] = [x \sqcup y]$.

**Definition (The kernel of a lattice homomorphism).** Let $f : \alpha \to \beta$ be a lattice homomorphism. Its *kernel* is the relation $x \sim_f y$ if and only if $f(x) = f(y)$.

The kernel is the equivalence relation of the fibres of $f$, with the extra property that it is a congruence. So it connects homomorphisms with quotients, in the same way as the kernel of a group homomorphism.

### Theorems and proofs

**Proposition (The elements of the sup-closure).** Let $\alpha$ be a join-semilattice and let $s \subseteq \alpha$. The sup-closure of $s$ is the set of the elements $\sup F$, for the nonempty finite subsets $F \subseteq s$.

*Proof.* Let $T$ be the set of the elements $\sup F$. It contains $s$, with $F = \{a\}$. It is sup-closed, since $\sup F \sqcup \sup G = \sup (F \cup G)$ and $F \cup G$ is a nonempty finite subset of $s$. Let $t$ be a sup-closed set with $s \subseteq t$. An induction on the number of elements of $F$ gives $\sup F \in t$: a singleton is in $s$, and $\sup (F \cup \{a\}) = \sup F \sqcup a$. So $T \subseteq t$, and $T$ is the smallest sup-closed set that contains $s$. $\square$

The dual statement describes the inf-closure by the finite infima. A finite supremum and the elements of $s$ have the same upper bounds, so $s$ and its sup-closure have the same upper bounds and the same least upper bound.

**Corollary (The sup-closure of a finite set).** If $s$ is finite with $n$ elements, its sup-closure is finite, with at most $2^n - 1$ elements.

*Proof.* By the proposition, each element is $\sup F$ for one of the $2^n - 1$ nonempty subsets $F$ of $s$. $\square$

**Corollary (The inf-closure of a finite set).** If $s$ is finite with $n$ elements, its inf-closure is finite, with at most $2^n - 1$ elements.

*Proof.* This is the previous corollary in the order dual, with the description of the inf-closure by finite infima. $\square$

**Proposition (The sup-closure of an inf-closed set).** Let $\alpha$ be a distributive lattice and let $s$ be inf-closed. Then the sup-closure of $s$ is inf-closed.

*Proof.* Let $x = a_1 \sqcup \dots \sqcup a_m$ and $y = b_1 \sqcup \dots \sqcup b_n$ be two elements of the sup-closure, with all $a_i, b_j \in s$. By the distributive law,
$$x \sqcap y = \bigsqcup_{i, j} (a_i \sqcap b_j).$$
Each $a_i \sqcap b_j$ is in $s$, because $s$ is inf-closed. So $x \sqcap y$ is a nonempty finite supremum of elements of $s$, and it is in the sup-closure. $\square$

**Proposition (The inf-closure of a sup-closed set).** Let $\alpha$ be a distributive lattice and let $s$ be sup-closed. Then the inf-closure of $s$ is sup-closed.

*Proof.* For $x = a_1 \sqcap \dots \sqcap a_m$ and $y = b_1 \sqcap \dots \sqcap b_n$ with all $a_i, b_j \in s$, the other distributive law gives $x \sqcup y = \bigsqcap_{i, j} (a_i \sqcup b_j)$, and each $a_i \sqcup b_j$ is in $s$. $\square$

**Theorem (The lattice closure in a distributive lattice).** Let $\alpha$ be a distributive lattice and let $s \subseteq \alpha$. The lattice closure of $s$ is the sup-closure of the inf-closure of $s$. It is also the inf-closure of the sup-closure of $s$.

*Proof.* Let $L$ be the lattice closure of $s$, let $I$ be the inf-closure of $s$, and let $U$ be the sup-closure of $I$. The set $U$ is sup-closed, and it is inf-closed by the previous proposition, because $I$ is inf-closed. So $U$ is a sublattice that contains $s$, and $L \subseteq U$. Conversely, $L$ is inf-closed and contains $s$, so $I \subseteq L$. Then $L$ is sup-closed and contains $I$, so $U \subseteq L$. So $L = U$. The second claim has the dual proof. $\square$

So each element of the lattice closure is a finite supremum of finite infima of elements of $s$. This is the normal form of a lattice term in a distributive lattice, in the same way as the disjunctive normal form in logic.

**Corollary (The lattice closure of a finite set).** Let $\alpha$ be a distributive lattice and let $s \subseteq \alpha$ be finite. Then the lattice closure of $s$ is finite.

*Proof.* By the corollaries above, the inf-closure $I$ of $s$ is finite, and the sup-closure of $I$ is finite. By the theorem, this sup-closure is the lattice closure. If $s$ has $n$ elements, the bound is $2^{2^n - 1} - 1$ elements. $\square$

The hypothesis of distributivity is necessary. The free lattice on three generators is infinite, so in a lattice that is not distributive, the lattice closure of three elements can be infinite. This is a standard result of lattice theory that this handbook does not prove.

**Proposition (Suprema from sup-closed sets).** Let $\alpha$ be a join-semilattice. Let $S$ be a function from the subsets of $\alpha$ to $\alpha$ such that $S(t)$ is a least upper bound of $t$ for each sup-closed set $t$. Then each subset $s$ of $\alpha$ has the least upper bound $S(\overline{s})$, where $\overline{s}$ is the sup-closure of $s$. So $\alpha$ is a complete join-semilattice.

*Proof.* The set $\overline{s}$ is sup-closed, so $S(\overline{s})$ is its least upper bound. By the remark after the description of the sup-closure, $s$ and $\overline{s}$ have the same upper bounds. So they have the same least upper bound. $\square$

**Proposition (Infima from inf-closed sets).** Let $\alpha$ be a meet-semilattice. Let $S$ be a function from the subsets of $\alpha$ to $\alpha$ such that $S(t)$ is a greatest lower bound of $t$ for each inf-closed set $t$. Then each subset $s$ has the greatest lower bound $S(t)$, where $t$ is the inf-closure of $s$.

*Proof.* This is the previous proposition in the order dual. $\square$

**Proposition (A congruence is compatible with the meet).** Let $\sim$ be a congruence of a lattice $\alpha$. If $w \sim x$ and $y \sim z$, then $w \sqcap y \sim x \sqcap z$.

*Proof.* The definition with $t = y$ gives $w \sqcap y \sim x \sqcap y$. The definition with $t = x$, applied to $y \sim z$, gives $y \sqcap x \sim z \sqcap x$, that is $x \sqcap y \sim x \sqcap z$. By transitivity, $w \sqcap y \sim x \sqcap z$. $\square$

**Proposition (A congruence is compatible with the join).** Let $\sim$ be a congruence of a lattice $\alpha$. If $w \sim x$ and $y \sim z$, then $w \sqcup y \sim x \sqcup z$.

*Proof.* The proof of the previous proposition works with $\sqcup$ in place of $\sqcap$. $\square$

By the two propositions, the operations $[x] \sqcap [y] = [x \sqcap y]$ and $[x] \sqcup [y] = [x \sqcup y]$ on the classes do not depend on the choice of $x$ and $y$ in their classes. The laws of a lattice of Section 1 (commutativity, associativity and absorption) hold for the classes because they hold for the elements. So the classes form a lattice, the *quotient lattice*, and the map $x \mapsto [x]$ is a lattice homomorphism.

**Proposition (The kernel is a congruence).** Let $f : \alpha \to \beta$ be a lattice homomorphism. Then its kernel $\sim_f$ is a congruence of $\alpha$.

*Proof.* The relation $f(x) = f(y)$ is an equivalence relation, because equality is one. Let $f(x) = f(y)$ and $t \in \alpha$. Then $f(x \sqcap t) = f(x) \sqcap f(t) = f(y) \sqcap f(t) = f(y \sqcap t)$, and the same computation works for $\sqcup$. $\square$

The quotient by the kernel of $f$ is isomorphic to the image of $f$, by the map $[x] \mapsto f(x)$. The proof is the same as for groups: the map is well defined and injective by the definition of the kernel, and it keeps the operations because $f$ does.

### Examples

**Example (Closures in a power set).** Let $\alpha$ be the lattice of the subsets of $\{1, 2, 3\}$ and let $s = \{\{1\}, \{2\}, \{3\}\}$. The sup-closure of $s$ is the set of the nonempty subsets, since each of them is a union of singletons. The inf-closure of $s$ is $s \cup \{\emptyset\}$, since the intersection of two distinct singletons is empty. The lattice closure is the sup-closure of $s \cup \{\emptyset\}$, by the theorem: all eight subsets. Here the sup-closure has $2^3 - 1 = 7$ elements, so the bound of the first corollary is sharp.

**Example (Closures for divisibility).** Let $\alpha$ be $\mathbb{N}$ with divisibility, with $\sqcap = \gcd$ and $\sqcup = \operatorname{lcm}$. It is a distributive lattice. Let $s = \{4, 6\}$. The sup-closure is $\{4, 6, 12\}$ and the inf-closure is $\{2, 4, 6\}$. The sup-closure of $\{2, 4, 6\}$ is $\{2, 4, 6, 12\}$, because $\operatorname{lcm}(2, 4) = 4$, $\operatorname{lcm}(2, 6) = 6$ and $\operatorname{lcm}(4, 6) = 12$. By the theorem, the lattice closure of $s$ is $\{2, 4, 6, 12\}$. A direct check agrees: $\gcd(12, x) = x$ and $\gcd(2, x) = 2$ for each $x$ in the set.

**Example (Congruences of a chain).** Let $\alpha = \{0, 1, 2, 3\}$ with the usual order. The partition into the classes $\{0, 1\}$ and $\{2, 3\}$ is a congruence: it is the kernel of the lattice homomorphism $f$ to $\{0, 1\}$ with $f(0) = f(1) = 0$ and $f(2) = f(3) = 1$, which is monotone and so keeps $\min$ and $\max$. The partition into $\{0, 3\}$, $\{1\}$ and $\{2\}$ is not a congruence. Indeed, $0 \sim 3$ gives $0 \sqcup 1 \sim 3 \sqcup 1$, that is $1 \sim 3$, and this is false. In a chain, the congruences are the partitions into intervals.

**Example (A simple lattice).** Let $\alpha = M_3$, with the bottom $0$, the top $1$ and three atoms $a$, $b$, $c$. Let $\sim$ be a congruence with $0 \sim a$. The join with $c$ gives $c \sim a \sqcup c = 1$. The meet of $c \sim 1$ with $b$ gives $0 = c \sqcap b \sim 1 \sqcap b = b$. The join of $0 \sim b$ with $a$ gives $a \sim 1$. So $0 \sim a \sim 1 \sim c$ and $0 \sim b$, and all five elements are in one class. If instead $a \sim 1$, the meet with $b$ gives $0 \sim b$, and the same argument with $b$ in place of $a$ applies. By Exercise 6, a congruence that relates two distinct elements relates two elements $x < y$ that cover each other, that is $0$ and an atom or an atom and $1$. So $M_3$ has only two congruences, the equality and the relation with one class, and each lattice homomorphism from $M_3$ is injective or constant.

### The library around it

The module `Mathlib.Order.SupClosed` has the predicates, the closures and the results of this section. The description of the sup-closure is in the lemmas `subset_supClosure`, `supClosed_supClosure`, `supClosure_min` and `finsetSup'_mem_supClosure`, and the equality of the upper bounds is `upperBounds_supClosure` with `isLUB_supClosure`. The theorem on the lattice closure is `supClosure_infClosure` and `infClosure_supClosure`, and `latticeClosure_min` is the minimality of the lattice closure.

- `InfClosed`: the predicate that $a \sqcap b \in s$ for all $a, b \in s$, for a meet-semilattice.
- `IsSublattice`: a structure with the two fields `IsSublattice.supClosed` and `IsSublattice.infClosed`, and `Sublattice.ofIsSublattice` bundles it.
- `infClosure`: the inf-closure as a `ClosureOperator (Set α)`, with `subset_infClosure`, `infClosed_infClosure`, `infClosure_min` and `finsetInf'_mem_infClosure`.
- `Set.Finite.supClosure`: the sup-closure of a finite set is finite.
- `Set.Finite.infClosure`: the inf-closure of a finite set is finite.
- `InfClosed.supClosure`: in a `DistribLattice`, the sup-closure of an inf-closed set is inf-closed.
- `SupClosed.infClosure`: in a `DistribLattice`, the inf-closure of a sup-closed set is sup-closed. The proof uses `Finset.inf'_sup_inf'`, the distributive law for two finite infima.
- `Set.Finite.latticeClosure`: in a `DistribLattice`, the lattice closure of a finite set is finite.
- `SemilatticeSup.toCompleteSemilatticeSup`: a `CompleteSemilatticeSup` from a function `sSup` and a proof that `sSup s` is a least upper bound of each sup-closed set `s`.
- `SemilatticeInf.toCompleteSemilatticeInf`: a `CompleteSemilatticeInf` from a function `sInf` with the dual property for inf-closed sets.

The module `Mathlib.Order.Lattice.Congruence` defines `LatticeCon α`. Its constructor `LatticeCon.mk` takes a `Setoid α` and the two compatibility laws in the two-sided form of the propositions, and `LatticeCon.toSetoid` gives the equivalence relation. Section 8 describes the criterion `LatticeCon.r_inf_sup_iff` and the constructor `LatticeCon.mk'`.

- `LatticeCon.inf`: the field that says $w \sim x$ and $y \sim z$ give $w \sqcap y \sim x \sqcap z$.
- `LatticeCon.sup`: the field that says $w \sim x$ and $y \sim z$ give $w \sqcup y \sim x \sqcup z$.
- `LatticeCon.ker`: the congruence of a map in a `LatticeHomClass`, with the unfolding lemma `LatticeCon.ker_r`. The underlying equivalence relation is the relation `Setoid.ker` of the map.

### Exercises

1. (A) In the lattice of the subsets of $\{1, 2, 3, 4\}$, compute the sup-closure, the inf-closure and the lattice closure of $\{\{1, 2\}, \{2, 3\}, \{3, 4\}\}$.
2. (A) Show that each subset of a linear order is a sublattice.
3. (B) Show that an upper set of a lattice is sup-closed, and that a lower set is sup-closed if and only if each two of its elements have an upper bound in it.
4. (A) Show that in each lattice, the sup-closure of the inf-closure of $s$ is a subset of the lattice closure of $s$. Compute both sets for the set of the three atoms of $M_3$.
5. (B) Let $\alpha$ be the lattice of the divisors of $60$. Show that the classes of $x \sim y$ if and only if $\gcd(x, 4) = \gcd(y, 4)$ form a congruence, and describe the quotient lattice.
6. (B) Show that each class of a lattice congruence is a sublattice and is order-convex: if $a \le b \le c$ and $a \sim c$, then $a \sim b$.
7. (C) Show that the congruences of a lattice form a complete lattice under inclusion, and that the intersection of a family of congruences is a congruence.

### Notes and history

Congruences of lattices are a part of universal algebra, in which a congruence is defined for each kind of algebra in the same way. The theorem of Funayama and Nakayama says that the congruences of a lattice form a distributive lattice. The normal form of the lattice closure in a distributive lattice is the order form of the disjunctive normal form of Boolean logic.

### Reference

<?reference?>
