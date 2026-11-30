---
title: Complete sublattices, Boolean generators and complete partial orders
kind: theory
modules:
  - Mathlib.Order.CompleteSublattice
  - Mathlib.Order.CompleteBooleanAlgebra
  - Mathlib.Order.BooleanGenerators
  - Mathlib.Order.CompletePartialOrder
  - Mathlib.Order.OmegaCompletePartialOrder
explains:
  E3: [CompleteSublattice]
  E2: [CompleteSublattice.instCompleteLattice, CompleteSublattice.map, CompleteSublattice.comap, CompleteAtomicBooleanAlgebra, IsCompactlyGenerated.BooleanGenerators, IsCompactlyGenerated.BooleanGenerators.distribLatticeOfSSupEqTop, IsCompactlyGenerated.BooleanGenerators.complementedLattice_of_sSup_eq_top, CompleteLattice.toCompletePartialOrder, CompletePartialOrder.toOmegaCompletePartialOrder, OmegaCompletePartialOrder.ContinuousHom.ωScottContinuous.bind, OmegaCompletePartialOrder.ContinuousHom.bind]
  E1: auto
lower:
  CompleteSublattice.instCompleteLattice: "the complete lattice structure on a CompleteSublattice, with the operations of the ambient lattice by CompleteSublattice.coe_sSup and CompleteSublattice.coe_sInf"
  CompleteSublattice.map: "the image of a CompleteSublattice along a CompleteLatticeHom, with the membership lemma CompleteSublattice.mem_map"
  CompleteSublattice.comap: "the preimage of a CompleteSublattice along a CompleteLatticeHom, the companion of CompleteSublattice.map"
  CompleteAtomicBooleanAlgebra: "a class between CompleteBooleanAlgebra and the power sets, which CompleteAtomicBooleanAlgebra.toSetOfIsAtom identifies with the power set of the atoms"
  IsCompactlyGenerated.BooleanGenerators: "the hypothesis structure of IsCompactlyGenerated.BooleanGenerators.booleanAlgebraOfSSupEqTop, which is at E2 in Section 7 of this chapter"
  IsCompactlyGenerated.BooleanGenerators.distribLatticeOfSSupEqTop: "the distributive step of IsCompactlyGenerated.BooleanGenerators.booleanAlgebraOfSSupEqTop, proved with IsCompactlyGenerated.BooleanGenerators.sSup_inter"
  IsCompactlyGenerated.BooleanGenerators.complementedLattice_of_sSup_eq_top: "the complement step of IsCompactlyGenerated.BooleanGenerators.booleanAlgebraOfSSupEqTop"
  CompleteLattice.toCompletePartialOrder: "an instance that makes each CompleteLattice a CompletePartialOrder, by isLUB_sSup"
  CompletePartialOrder.toOmegaCompletePartialOrder: "an instance that makes each CompletePartialOrder an OmegaCompletePartialOrder, because a chain is directed by OmegaCompletePartialOrder.Chain.directed"
  OmegaCompletePartialOrder.ContinuousHom.ωScottContinuous.bind: "the continuity of Part.bind for the predicate OmegaCompletePartialOrder.ωScottContinuous, a consequence of OmegaCompletePartialOrder.ContinuousHom.ωSup_bind"
  OmegaCompletePartialOrder.ContinuousHom.bind: "the bundled form of OmegaCompletePartialOrder.ContinuousHom.ωScottContinuous.bind, built from OrderHom.partBind"
families: []
requires: [V04.C01, V04.C02, V04.C03]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Complete sublattices, Boolean generators and complete partial orders

### Overview

A sublattice of a lattice is a subset that is closed under the two binary operations. For a complete lattice the natural notion asks for more: the subset must be closed under the supremum and the infimum of each subset. This section gives the theory of these complete sublattices. It proves that a complete sublattice is a complete lattice with the operations of the big lattice, and that complete sublattices go forward and back along the maps that keep all suprema and all infima.

The section then treats two related constructions of the library. The first is a criterion for a Boolean algebra: a compactly generated lattice that is the supremum of a set of atoms with a finiteness condition, a set of *Boolean generators*, is a Boolean algebra, and it is the power set of the generators. Section 7 of this chapter describes it in the library, and this section proves it. The second is the passage from complete lattices to the complete partial orders and to the $\omega$-complete partial orders of Section 4, with the continuity of the bind operation on partial values.

Section 5 of this chapter is the guide to complete sublattices and complete lattice homomorphisms in the library. The section uses the complete lattices of Section 1, the compact elements of Section 7, and the atoms and Boolean algebras of Chapter 3.

### Definitions

**Definition (Complete sublattice).** Let $\alpha$ be a complete lattice. A *complete sublattice* of $\alpha$ is a subset $L \subseteq \alpha$ such that $\bigsqcup A \in L$ and $\bigsqcap A \in L$ for each subset $A \subseteq L$.

A subset of a complete lattice can be a complete lattice in its own order and still have other suprema than $\alpha$, as the closed subsets of $\mathbb{R}$ below show. A complete sublattice is the subset for which the suprema and the infima of $L$ are those of $\alpha$, so that a computation in $L$ is a computation in $\alpha$. The first properties are these. Each complete sublattice contains $\bot = \bigsqcup \emptyset$ and $\top = \bigsqcap \emptyset$. It is closed under $\sqcup$ and $\sqcap$, since $a \sqcup b = \bigsqcup \{a, b\}$. So it is a sublattice in the sense of Section 8 of Chapter 3. The intersection of a family of complete sublattices is a complete sublattice, so each subset of $\alpha$ is contained in a smallest complete sublattice.

::: mathlib
`CompleteSublattice` · `Mathlib.Order.CompleteSublattice`

Mathlib defines `CompleteSublattice α` as a structure that extends `Sublattice α` with the closure under `sSup` and `sInf`, so the binary closure is a field. The constructor `CompleteSublattice.mk'` asks only for the closure under `sSup` and `sInf` and proves the binary closure. The lemmas `CompleteSublattice.sSupClosed` and `CompleteSublattice.sInfClosed` give the two conditions.

<?decl CompleteSublattice?>
:::

**Definition (Complete atomic Boolean algebra).** A *complete atomic Boolean algebra* is a complete Boolean algebra $\alpha$ that is completely distributive:
$$\bigsqcap_{i \in I} \bigsqcup_{j \in J_i} a_{i, j} = \bigsqcup_{g} \bigsqcap_{i \in I} a_{i, g(i)},$$
where $g$ runs over the functions that choose an element $g(i) \in J_i$ for each $i$.

The power set of a set is the main example. Section 5 of Chapter 3 describes the isomorphism of such an algebra with the power set of its atoms. So this class is the class of the power set algebras, given by a law that does not mention atoms.

**Definition (Boolean generators).** Let $\alpha$ be a complete lattice that is compactly generated, so that each element is the supremum of a set of compact elements, as in Section 7 of this chapter. A set $S \subseteq \alpha$ is a set of *Boolean generators* if

1. each element of $S$ is an atom, and
2. for each finite $s \subseteq S$ and each compact element $c \le \bigsqcup s$, there is $t \subseteq s$ with $c = \bigsqcup t$.

The second condition says that below a finite supremum of generators there is nothing new: each compact element there is a supremum of some of the generators.

### Theorems and proofs

**Theorem (A complete sublattice is a complete lattice).** Let $L$ be a complete sublattice of a complete lattice $\alpha$. Then $L$, with the order of $\alpha$, is a complete lattice. For each $A \subseteq L$, its supremum in $L$ is $\bigsqcup A$ and its infimum in $L$ is $\bigsqcap A$, computed in $\alpha$. The inclusion $L \to \alpha$ keeps all suprema and all infima.

*Proof.* Let $A \subseteq L$ and put $u = \bigsqcup A$, the supremum in $\alpha$. Then $u \in L$ by the definition. Each $a \in A$ satisfies $a \le u$, so $u$ is an upper bound of $A$ in $L$. If $v \in L$ is an upper bound of $A$, then $v$ is an upper bound of $A$ in $\alpha$, so $u \le v$. So $u$ is the least upper bound of $A$ in $L$. The same argument in the order dual of $\alpha$ shows that $\bigsqcap A$ is the greatest lower bound of $A$ in $L$. So each subset of $L$ has a supremum and an infimum in $L$, and $L$ is a complete lattice. The statement on the inclusion is the description of the operations. $\square$

**Proposition (Images and preimages).** Let $f : \alpha \to \beta$ be a complete lattice homomorphism, that is a map with $f(\bigsqcup A) = \bigsqcup f(A)$ and $f(\bigsqcap A) = \bigsqcap f(A)$ for each $A \subseteq \alpha$. If $L$ is a complete sublattice of $\alpha$, then $f(L)$ is a complete sublattice of $\beta$. If $M$ is a complete sublattice of $\beta$, then $f^{-1}(M)$ is a complete sublattice of $\alpha$.

*Proof.* Let $B \subseteq f(L)$. Choose for each $b \in B$ an element $a_b \in L$ with $f(a_b) = b$, and put $A = \{a_b \mid b \in B\} \subseteq L$. Then $f(A) = B$, so $\bigsqcup B = f(\bigsqcup A) \in f(L)$, and in the same way $\bigsqcap B = f(\bigsqcap A) \in f(L)$. For the preimage, let $A \subseteq f^{-1}(M)$. Then $f(A) \subseteq M$, so $f(\bigsqcup A) = \bigsqcup f(A) \in M$ and $f(\bigsqcap A) = \bigsqcap f(A) \in M$, that is $\bigsqcup A$ and $\bigsqcap A$ are in $f^{-1}(M)$. $\square$

With $L = \alpha$, the proposition says that the range of a complete lattice homomorphism is a complete sublattice. With the theorem above, an injective homomorphism is then an isomorphism of complete lattices onto its range.

**Lemma (Elements below the generators).** Let $S$ be a set of Boolean generators of a compactly generated complete lattice $\alpha$. Each $a \le \bigsqcup S$ is equal to $\bigsqcup T$ for some $T \subseteq S$.

*Proof.* Write $a = \bigsqcup C$ with $C$ a set of compact elements. Each $c \in C$ satisfies $c \le \bigsqcup S$, so $c \le \bigsqcup s$ for a finite $s \subseteq S$, by the characterization of compact elements in Section 7 of this chapter. By the second condition, $c = \bigsqcup t_c$ for some $t_c \subseteq s$. Put $T = \bigcup_{c \in C} t_c \subseteq S$. Then $\bigsqcup T = \bigsqcup_{c \in C} \bigsqcup t_c = \bigsqcup C = a$. $\square$

**Lemma (Atoms below the generators).** Let $S$ be as in the lemma, let $T \subseteq S$, and let $p$ be an atom with $p \le \bigsqcup T$. Then $p \in T$.

*Proof.* The two conditions of the definition hold for each subset of $S$, so $T$ is a set of Boolean generators. By the previous lemma, $p = \bigsqcup T'$ for some $T' \subseteq T$. The set $T'$ is not empty, since $p \ne \bot$. Let $q \in T'$. Then $\bot < q \le p$, because $q$ is an atom, and $p$ is an atom, so $q = p$. So $p \in T' \subseteq T$. $\square$

**Lemma (Meets of suprema of generators).** Let $S$ be as in the lemma, and let $T_1, T_2 \subseteq S$. Then $\bigsqcup (T_1 \cap T_2) = \bigsqcup T_1 \sqcap \bigsqcup T_2$.

*Proof.* The inequality $\le$ holds because $T_1 \cap T_2$ is contained in $T_1$ and in $T_2$. For $\ge$, the element $\bigsqcup T_1 \sqcap \bigsqcup T_2$ is below $\bigsqcup S$, so it is $\bigsqcup X$ for some $X \subseteq S$, by the first lemma. Each $p \in X$ is an atom below $\bigsqcup T_1$ and below $\bigsqcup T_2$. So $p \in T_1 \cap T_2$ by the second lemma, and $\bigsqcup X \le \bigsqcup (T_1 \cap T_2)$. $\square$

**Proposition (Boolean generators give a distributive lattice).** Let $S$ be a set of Boolean generators of a compactly generated complete lattice $\alpha$ with $\bigsqcup S = \top$. Then $\alpha$ is distributive.

*Proof.* By the first lemma, each element of $\alpha$ is the supremum of a subset of $S$. Let $a = \bigsqcup A$, $b = \bigsqcup B$ and $c = \bigsqcup C$ with $A, B, C \subseteq S$. The third lemma and the rule $\bigsqcup X \sqcup \bigsqcup Y = \bigsqcup (X \cup Y)$ give
$$a \sqcup (b \sqcap c) = \bigsqcup (A \cup (B \cap C)) = \bigsqcup ((A \cup B) \cap (A \cup C)) = (a \sqcup b) \sqcap (a \sqcup c).$$
This is the dual distributive law, which is equivalent to the distributive law by Section 2 of Chapter 3. $\square$

**Proposition (Boolean generators give a complemented lattice).** Under the same hypotheses, each $a \in \alpha$ has a complement. So $\alpha$ is a Boolean algebra, and the map $T \mapsto \bigsqcup T$ is an order isomorphism from the power set of $S$ to $\alpha$.

*Proof.* Write $a = \bigsqcup A$ with $A \subseteq S$, and put $b = \bigsqcup (S \setminus A)$. Then $a \sqcap b = \bigsqcup \emptyset = \bot$ by the third lemma, and $a \sqcup b = \bigsqcup S = \top$. A complemented distributive lattice is a Boolean algebra. The map $T \mapsto \bigsqcup T$ is onto by the first lemma, and $\bigsqcup X \le \bigsqcup Y$ gives $X \subseteq Y$ by the second lemma, so it is an order isomorphism. $\square$

So a lattice with Boolean generators $S$ and $\bigsqcup S = \top$ is a complete atomic Boolean algebra, and $S$ is its set of atoms.

**Proposition (From complete lattices to $\omega$-complete partial orders).** A complete lattice is a complete partial order in the sense of Section 7 of this chapter: each directed set $d$ has the least upper bound $\bigsqcup d$. A complete partial order is an $\omega$-complete partial order, with $\omega\mathrm{Sup}(c) = \bigsqcup_n c(n)$ for each chain $c$.

*Proof.* In a complete lattice, $\bigsqcup d$ is the least upper bound of each set $d$, so in particular of each directed set. Let $c$ be a chain in a complete partial order, that is a monotone sequence. Its range is nonempty, and it is directed, since $c(m)$ and $c(n)$ are below $c(\max(m, n))$. So the range has the least upper bound $\bigsqcup_n c(n)$. The two axioms of an $\omega$-complete partial order in Section 4 say exactly that $\omega\mathrm{Sup}(c)$ is this least upper bound. $\square$

So Kleene's theorem of Section 4 applies in each complete lattice and in each complete partial order.

Recall from Section 4 that `Part β` is the type of the values in $\beta$ that can be undefined, ordered by "undefined is below each value". For $p$ in `Part β` and a map $h$ from $\beta$ to `Part γ`, the value $\operatorname{bind}(p, h)$ is defined with value $z$ if and only if $p$ is defined with a value $b$ and $h(b)$ is defined with value $z$. This is the composition of partial computations.

**Proposition (Continuity of bind).** Let $\alpha$ be an $\omega$-complete partial order. Let $f$ be a map from $\alpha$ to `Part β` and $g$ a map from $\alpha$ to the maps from $\beta$ to `Part γ`, both $\omega$-Scott continuous. Then the map $x \mapsto \operatorname{bind}(f(x), g(x))$ is $\omega$-Scott continuous.

*Proof.* The map is monotone by the rule for `Part.bind` in Section 4, so it is enough to show that it keeps $\omega\mathrm{Sup}$. Let $c$ be a chain, and put $p_n = f(c(n))$ and $h_n = g(c(n))$. By continuity, the value at $\omega\mathrm{Sup}(c)$ is $\operatorname{bind}(\omega\mathrm{Sup}\, p, \omega\mathrm{Sup}\, h)$, where $\omega\mathrm{Sup}\, h$ is computed pointwise. By the description of $\omega\mathrm{Sup}$ in `Part β` in Section 4, a value $z$ is in it if and only if $p_i$ has a value $b$ and $h_j(b)$ has the value $z$ for some $i$ and $j$. With $k = \max(i, j)$, monotonicity gives that $p_k$ has the value $b$ and $h_k(b)$ has the value $z$, so this is the condition that $z$ is in $\operatorname{bind}(p_k, h_k)$ for some $k$, that is $z \in \omega\mathrm{Sup}_k \operatorname{bind}(p_k, h_k)$. Two elements of `Part γ` with the same values are equal. $\square$

### Examples

**Example (Closed sets of the unit interval).** Let $L \subseteq [0, 1]$ be a closed set with $0, 1 \in L$, for example the Cantor set. Then $L$ is a complete sublattice of $[0, 1]$. Indeed, $\bigsqcup \emptyset = 0 \in L$. For a nonempty $A \subseteq L$, the supremum of $A$ is a limit of a sequence of elements of $A$, so it is in $L$ because $L$ is closed. The argument for infima is the same, with $\bigsqcap \emptyset = 1$. Conversely, let $L$ be a complete sublattice and let $x_n \to x$ with $x_n \in L$. Then $x = \bigsqcap_n \bigsqcup_{k \ge n} x_k$, the upper limit of the sequence, and so $x \in L$. So the complete sublattices of $[0, 1]$ are exactly the closed sets that contain $0$ and $1$.

**Example (Unions of blocks).** Let $\Pi$ be a partition of a set $X$, and let $L$ be the set of the subsets of $X$ that are unions of blocks of $\Pi$. A union of such sets is a union of blocks. Let $A_i \in L$ for $i \in I$, and let $x \in \bigcap_i A_i$. The block of $x$ meets each $A_i$, so it is contained in each $A_i$, because $A_i$ is a union of blocks and the blocks are disjoint. So $\bigcap_i A_i$ is a union of blocks. So $L$ is a complete sublattice of the power set of $X$. The map that sends a set of blocks to its union is an isomorphism from the power set of $\Pi$ to $L$. So $L$ is a complete atomic Boolean algebra, and its atoms are the blocks.

**Example (Invariant sets).** Let $f : X \to X$ be a map. The sets $A \subseteq X$ with $f(A) \subseteq A$ form a complete sublattice of the power set of $X$, since unions and intersections of invariant sets are invariant. For $X = \mathbb{N}$ and $f(n) = n + 1$, the invariant sets are $\emptyset$ and the sets $\{n, n + 1, \dots\}$. This complete sublattice is a chain, so it is not complemented, although the power set is a Boolean algebra.

**Counterexample (Closed subsets of the real line).** The closed subsets of $\mathbb{R}$ form a complete lattice for inclusion: the infimum of a family is its intersection, and the supremum is the closure of its union. They do not form a complete sublattice of the power set of $\mathbb{R}$. The sets $[1/n, 1]$ are closed, but their union $(0, 1]$ is not closed. So the supremum in the complete lattice of the closed sets, $[0, 1]$, is not the supremum in the power set. The finite subsets of $\mathbb{N}$ give a second example: they form a sublattice of the power set of $\mathbb{N}$ that is not a complete sublattice.

**Example (Singletons as Boolean generators).** Let $\alpha$ be the power set of a set $X$, and let $S$ be the set of the singletons. The compact elements of $\alpha$ are the finite sets, and each set is the union of its finite subsets, so $\alpha$ is compactly generated. Each singleton is an atom. Let $s$ be a finite set of singletons and $c$ a finite set with $c \subseteq \bigcup s$. Then $c$ is the union of the singletons $\{x\}$ with $x \in c$, and these are in $s$. So $S$ is a set of Boolean generators, with $\bigcup S = X$, and the propositions give back the Boolean algebra of the subsets of $X$.

**Counterexample (The lattice $M_3$).** Let $\alpha = M_3$, with the atoms $a$, $b$ and $c$, and let $S = \{a, b, c\}$. Each element of a finite lattice is compact, and $\bigsqcup S = \top$. But the compact element $c$ is below $a \sqcup b = \top$, and $c$ is not one of $\bot$, $a$, $b$ and $a \sqcup b$. So the second condition fails, and $S$ is not a set of Boolean generators. This agrees with the propositions, because $M_3$ is not distributive.

### The library around it

- `CompleteSublattice.instCompleteLattice`: the complete lattice structure of the theorem, with `CompleteSublattice.coe_sSup`, `CompleteSublattice.coe_sInf`, `CompleteSublattice.coe_iSup` and `CompleteSublattice.coe_iInf` for the operations, and `CompleteSublattice.subtype` for the inclusion as a `CompleteLatticeHom`.
- `CompleteSublattice.map`: the image along a `CompleteLatticeHom`, with `CompleteSublattice.mem_map`; `CompleteLatticeHom.range` is the range, and `CompleteLatticeHom.toOrderIsoRangeOfInjective` is the isomorphism onto the range.
- `CompleteSublattice.comap`: the preimage along a `CompleteLatticeHom`, with `CompleteSublattice.mem_comap`.
- `CompleteAtomicBooleanAlgebra`: the class, with the field `CompleteAtomicBooleanAlgebra.iInf_iSup_eq` and the instance `CompleteAtomicBooleanAlgebra.toCompletelyDistribLattice`; `Set.instCompleteAtomicBooleanAlgebra` is the instance for `Set α`.
- `IsCompactlyGenerated.BooleanGenerators`: the structure with the fields `IsCompactlyGenerated.BooleanGenerators.isAtom` and `IsCompactlyGenerated.BooleanGenerators.finitelyAtomistic`; the three lemmas are `IsCompactlyGenerated.BooleanGenerators.atomistic`, `IsCompactlyGenerated.BooleanGenerators.mem_of_isAtom_of_le_sSup_atoms` and `IsCompactlyGenerated.BooleanGenerators.sSup_inter`.
- `IsCompactlyGenerated.BooleanGenerators.distribLatticeOfSSupEqTop`: the distributive lattice structure, a definition and not an instance, as the first proposition on Boolean generators.
- `IsCompactlyGenerated.BooleanGenerators.complementedLattice_of_sSup_eq_top`: the second proposition; the library proves it with `complementedLattice_of_isAtomistic` of Section 7, and `IsCompactlyGenerated.BooleanGenerators.sSup_le_sSup_iff_of_atoms` gives the order isomorphism with the power set of $S$.
- `CompleteLattice.toCompletePartialOrder`: the first instance of the proposition, by `isLUB_sSup`.
- `CompletePartialOrder.toOmegaCompletePartialOrder`: the second instance, by `OmegaCompletePartialOrder.Chain.directed` and `DirectedOn.isLUB_sSup`.
- `OmegaCompletePartialOrder.ContinuousHom.ωScottContinuous.bind`: the proposition on bind; its key step is `OmegaCompletePartialOrder.ContinuousHom.ωSup_bind`.
- `OmegaCompletePartialOrder.ContinuousHom.bind`: the same map as a bundled continuous map, from `OrderHom.partBind`.

### Exercises

1. (A) Show that $\{0\} \cup \{1/n \mid n \ge 1\}$ is a complete sublattice of $[0, 1]$.
2. (A) Show that the intersection of a family of complete sublattices of a complete lattice is a complete sublattice.
3. (B) Show that the compact elements of the power set of a set $X$ are the finite subsets of $X$.
4. (B) Let $f : \alpha \to \beta$ be an injective complete lattice homomorphism. Show that $f$ is an order isomorphism from $\alpha$ onto the complete sublattice $f(\alpha)$.
5. (B) Find a complete lattice $\alpha$ and a sublattice of $\alpha$ that is a complete lattice in the induced order but is not a complete sublattice of $\alpha$, other than the examples of this section.
6. (B) Let $S$ be a set of Boolean generators of a compactly generated complete lattice with $\bigsqcup S = \top$. Show that $S$ is the set of all the atoms of the lattice.
7. (A) Let $p_n$ be the element of `Part ℕ` that is undefined for $n < 3$ and has the value $5$ for $n \ge 3$, and let $h(b)$ be undefined for $b = 0$ and have the value $b - 1$ for $b \ge 1$. Compute $\omega\mathrm{Sup}_n \operatorname{bind}(p_n, h)$ in two ways, with the proposition on bind and from the definition.

### Notes and history

Complete sublattices appear in the theory of invariant subspaces: the subspaces of a vector space that a linear map keeps form a complete sublattice of the lattice of all subspaces. The characterization of the complete atomic Boolean algebras as the power set algebras is a classical theorem of the theory of Boolean algebras. Complete partial orders and $\omega$-complete partial orders are the domains of the semantics of programming languages, where `Part` models a computation that can fail to stop.

### Reference

<?reference?>
