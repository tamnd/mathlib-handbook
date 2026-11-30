---
title: The diamond isomorphism, independence and irreducible decompositions
kind: theory
modules:
  - Mathlib.Order.ModularLattice
  - Mathlib.Order.SupIndep
  - Mathlib.Order.Irreducible
  - Mathlib.Order.Atoms
explains:
  E3: [infIccOrderIsoIccSup]
  E2: [IsModularLattice.inf_sup_inf_assoc, isModularLattice_iff_inf_sup_inf_assoc, Finset.SupIndep.pairwiseDisjoint, iSupIndep.pairwiseDisjoint, sSupIndep.pairwiseDisjoint, exists_infIrred_decomposition, isAtomic_iff_isCoatomic]
  E1: auto
lower:
  IsModularLattice.inf_sup_inf_assoc: "the modular law sup_inf_assoc_of_le applied to the pair x inf z below z, a form without hypothesis"
  isModularLattice_iff_inf_sup_inf_assoc: "a criterion for the class IsModularLattice by the identity of IsModularLattice.inf_sup_inf_assoc"
  Finset.SupIndep.pairwiseDisjoint: "the easy direction of Finset.supIndep_iff_pairwiseDisjoint, which is at E2 in Section 9 of this chapter"
  iSupIndep.pairwiseDisjoint: "the form of Finset.SupIndep.pairwiseDisjoint for iSupIndep in a complete lattice"
  sSupIndep.pairwiseDisjoint: "the form of iSupIndep.pairwiseDisjoint for a set in place of a family"
  exists_infIrred_decomposition: "the order dual of exists_supIrred_decomposition, which is at E2 in Section 9 of this chapter"
  isAtomic_iff_isCoatomic: "a consequence of the diamond isomorphism for complemented modular lattices, with the atoms of Section 15"
families: []
requires: [V04.C01, V04.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The diamond isomorphism, independence and irreducible decompositions

### Overview

The second isomorphism theorem of group theory says that $H / (H \cap N) \cong HN / N$ for a subgroup $H$ and a normal subgroup $N$. In the language of lattices, the subgroups between $H \cap N$ and $H$ correspond to the subgroups between $N$ and $HN$. This form of the theorem uses only the modular law. It holds in each modular lattice, and it is the *diamond isomorphism*: the four elements $a \sqcap b$, $a$, $b$ and $a \sqcup b$ form a diamond, and the interval from $a \sqcap b$ to $a$ is isomorphic to the interval from $b$ to $a \sqcup b$. This is the main theorem of the section.

Section 9 of this chapter is a guide to the library for modular lattices, independent families and irreducible elements. This section proves the results of that library that the theory needs. First it gives a form of the modular law without a hypothesis and a criterion for modularity. Then it proves the diamond isomorphism. Then it proves that an independent family is pairwise disjoint, in the three forms of the library. Last it proves that each element of a lattice with the ascending chain condition is a finite infimum of inf-irreducible elements. For ideals of a Noetherian ring this is the first step of the primary decomposition.

A lattice $\alpha$ is *modular* if $x \le z$ gives $(x \sqcup y) \sqcap z = x \sqcup (y \sqcap z)$ for all $y$. Section 2 proves that each distributive lattice is modular. The lattices of subspaces of a vector space and of normal subgroups of a group are modular, and they are not distributive in general.

### Definitions

**Definition (Interval).** For $u \le v$ in a lattice $\alpha$, the *interval* $[u, v]$ is the set $\{x \in \alpha \mid u \le x \le v\}$ with the order of $\alpha$. Two orders are *isomorphic*, $P \simeq_o Q$, if there is a bijection $\varphi : P \to Q$ such that $\varphi$ and $\varphi^{-1}$ are monotone.

**Definition (Independent family).** Let $\alpha$ be a lattice with a bottom element, $s$ a finite set of indices and $f : \iota \to \alpha$. The family $f$ is *independent on* $s$ if $f(i)$ is disjoint from $\sup_{j \in t} f(j)$ for each $t \subseteq s$ and each $i \in s \setminus t$. In a complete lattice, a family $(f(i))_{i \in \iota}$ is *independent* if $f(i)$ is disjoint from $\bigsqcup_{j \ne i} f(j)$ for each $i$, and a set $S \subseteq \alpha$ is *independent* if each $x \in S$ is disjoint from $\bigsqcup (S \setminus \{x\})$.

**Definition (Inf-irreducible element).** An element $a$ of a meet-semilattice is *inf-irreducible* if $a$ is not maximal, and $b \sqcap c = a$ gives $b = a$ or $c = a$. Dually, $a$ is *sup-irreducible* if $a$ is not minimal, and $b \sqcup c = a$ gives $b = a$ or $c = a$.

An order has the *ascending chain condition* if each strictly increasing sequence $x_0 < x_1 < \dots$ is finite. Equivalently, the relation $>$ is well founded, by Chapter 1, Section 3.

### Theorems and proofs

**Proposition (The modular law without a hypothesis).** In a modular lattice, for all $x, y, z$,
$$(x \sqcap z) \sqcup (y \sqcap z) = ((x \sqcap z) \sqcup y) \sqcap z.$$

*Proof.* The element $x \sqcap z$ is below $z$. The modular law for the triple $x \sqcap z \le z$ and $y$ gives $((x \sqcap z) \sqcup y) \sqcap z = (x \sqcap z) \sqcup (y \sqcap z)$. $\square$

**Proposition (A criterion for modularity).** A lattice $\alpha$ is modular if and only if the identity of the previous proposition holds for all $x, y, z \in \alpha$.

*Proof.* The previous proposition gives one direction. Conversely, let the identity hold, and let $x \le z$. Then $x = x \sqcap z$, so
$$(x \sqcup y) \sqcap z = ((x \sqcap z) \sqcup y) \sqcap z = (x \sqcap z) \sqcup (y \sqcap z) = x \sqcup (y \sqcap z).$$
This is the modular law. $\square$

The criterion is useful because the identity has no hypothesis. So the modular lattices form a variety in the sense of universal algebra: a class of algebras that is defined by identities. Distributive lattices also form a variety, but the lattices in which each element has a complement do not.

**Theorem (The diamond isomorphism).** Let $\alpha$ be a modular lattice and let $a, b \in \alpha$. The maps
$$\varphi : [a \sqcap b, a] \to [b, a \sqcup b], \quad \varphi(x) = x \sqcup b,$$
$$\psi : [b, a \sqcup b] \to [a \sqcap b, a], \quad \psi(y) = a \sqcap y,$$
are inverse order isomorphisms. So $[a \sqcap b, a] \simeq_o [b, a \sqcup b]$.

*Proof.* *The maps are well defined.* Let $a \sqcap b \le x \le a$. Then $b \le x \sqcup b$, and $x \sqcup b \le a \sqcup b$ because $x \le a$. So $\varphi(x) \in [b, a \sqcup b]$. Let $b \le y \le a \sqcup b$. Then $a \sqcap y \le a$, and $a \sqcap b \le a \sqcap y$ because $b \le y$. So $\psi(y) \in [a \sqcap b, a]$.

*The maps are monotone.* The maps $x \mapsto x \sqcup b$ and $y \mapsto a \sqcap y$ are monotone in each lattice.

*The composition $\psi \circ \varphi$ is the identity.* Let $a \sqcap b \le x \le a$. The modular law with $x \le a$ gives
$$\psi(\varphi(x)) = (x \sqcup b) \sqcap a = x \sqcup (b \sqcap a) = x,$$
where the last step uses $a \sqcap b \le x$.

*The composition $\varphi \circ \psi$ is the identity.* Let $b \le y \le a \sqcup b$. The modular law with $b \le y$ gives
$$\varphi(\psi(y)) = b \sqcup (a \sqcap y) = (b \sqcup a) \sqcap y = y,$$
where the last step uses $y \le a \sqcup b$.

So $\varphi$ is a bijection with inverse $\psi$, and both maps are monotone. So $\varphi$ is an order isomorphism. $\square$

The proof uses the modular law two times, once for each composition. Without modularity the theorem fails, as the lattice $N_5$ in the examples shows. The theorem has a direct consequence for the covering relation $\lessdot$ of Chapter 1: if $a \sqcap b \lessdot a$, then $b \lessdot a \sqcup b$, since an interval with two elements is isomorphic only to an interval with two elements. So a modular lattice is upper modular in the sense of Section 9.

::: mathlib
`infIccOrderIsoIccSup` · `Mathlib.Order.ModularLattice`

For `[Lattice α] [IsModularLattice α]` and `a b : α`, `infIccOrderIsoIccSup a b` is an order isomorphism from `Set.Icc (a ⊓ b) a` to `Set.Icc b (a ⊔ b)`. The lemmas `infIccOrderIsoIccSup_apply_coe` and `infIccOrderIsoIccSup_symm_apply_coe` give the two maps $x \mapsto x \sqcup b$ and $y \mapsto a \sqcap y$, and the proof uses `inf_sup_assoc_of_le` and `sup_inf_assoc_of_le`, the two forms of the modular law.

<?decl infIccOrderIsoIccSup?>
:::

**Corollary (Atomic and coatomic lattices).** Let $\alpha$ be a bounded modular lattice in which each element has a complement. Then $\alpha$ is atomic if and only if $\alpha$ is coatomic, in the sense of Section 15.

*Proof.* First let $u$ and $v$ be complements. The theorem with $a = u$ and $b = v$ gives $[\bot, u] \simeq_o [v, \top]$. The element $u$ is an atom exactly when $[\bot, u]$ has two elements, and $v$ is a coatom exactly when $[v, \top]$ has two elements. So $u$ is an atom if and only if $v$ is a coatom.

Now suppose that $\alpha$ is atomic, and let $x \ne \top$. Let $y$ be a complement of $x$. Then $y \ne \bot$, because $x \sqcup \bot = x \ne \top$, so there is an atom $a \le y$. The isomorphism $[\bot, y] \simeq_o [x, \top]$, $z \mapsto z \sqcup x$, maps $a$ to an atom $a \sqcup x$ of $[x, \top]$. The interval $[x, \top]$ is a bounded modular lattice with complements: for $z \ge x$ with a complement $w$, the modular law gives $z \sqcap (x \sqcup w) = x \sqcup (z \sqcap w) = x$, and $z \sqcup (x \sqcup w) = \top$. So $a \sqcup x$ has a complement $b$ in $[x, \top]$, and by the first step $b$ is a coatom of $[x, \top]$. Each element above $b$ is in the interval, so $b$ is a coatom of $\alpha$ with $x \le b$. The converse is the same proof in the dual order, which is again modular with complements. $\square$

**Proposition (An independent finite family is pairwise disjoint).** Let $\alpha$ be a lattice with a bottom element and let $f$ be independent on a finite set $s$. Then $f(i) \sqcap f(j) = \bot$ for all $i \ne j$ in $s$.

*Proof.* Take $t = \{j\}$. Then $i \in s \setminus t$, and $\sup_{k \in t} f(k) = f(j)$. Independence says that $f(i)$ is disjoint from $f(j)$. $\square$

**Proposition (An independent family is pairwise disjoint).** Let $\alpha$ be a complete lattice and let $(f(i))_{i \in \iota}$ be independent. Then $f(i) \sqcap f(j) = \bot$ for all $i \ne j$.

*Proof.* Since $j \ne i$, $f(j) \le \bigsqcup_{k \ne i} f(k)$. So $f(i) \sqcap f(j) \le f(i) \sqcap \bigsqcup_{k \ne i} f(k) = \bot$. $\square$

**Proposition (An independent set is pairwise disjoint).** Let $\alpha$ be a complete lattice and let $S \subseteq \alpha$ be independent. Then $x \sqcap y = \bot$ for all distinct $x, y \in S$.

*Proof.* Since $y \in S \setminus \{x\}$, $y \le \bigsqcup (S \setminus \{x\})$. So $x \sqcap y \le x \sqcap \bigsqcup (S \setminus \{x\}) = \bot$. $\square$

The converse of the three propositions is false in the lattice of subspaces of $\mathbb{R}^2$: three distinct lines are pairwise disjoint, but each line is below the sum of the other two. It is true in a distributive lattice for finite families, by Section 9, and in a frame for all families, by Section 12.

**Theorem (Decomposition into inf-irreducible elements).** Let $\alpha$ be a meet-semilattice with a top element and with the ascending chain condition. Then each $a \in \alpha$ is the infimum of a finite set of inf-irreducible elements.

*Proof.* The relation $>$ is well founded, so it is enough to prove the claim for $a$ when it holds for each $b > a$. This is well-founded induction, Chapter 1, Section 3. There are three cases.

1. If $a = \top$, then $a$ is the infimum of the empty set.
2. If $a$ is inf-irreducible, then $a$ is the infimum of $\{a\}$.
3. Otherwise $a \ne \top$, so $a$ is not maximal, and there are $b, c$ with $b \sqcap c = a$, $b \ne a$ and $c \ne a$. Then $b \ge a$ and $c \ge a$, so $b > a$ and $c > a$. By the hypothesis of the induction, $b = \inf F$ and $c = \inf G$ for finite sets $F, G$ of inf-irreducible elements. So $a = b \sqcap c = \inf (F \cup G)$.

In each case the claim holds for $a$. $\square$

The decomposition is not unique in general. In a distributive lattice it is unique if it is irredundant, that is if no element of $F$ can be removed. Exercise 7 asks for the proof.

### Examples

**Example (Divisibility).** Let $\alpha$ be $\mathbb{N}$ with divisibility, with $\sqcap = \gcd$ and $\sqcup = \operatorname{lcm}$. It is distributive, so it is modular. Let $a = 24$ and $b = 30$. Then $a \sqcap b = 6$ and $a \sqcup b = 120$. The interval $[6, 24]$ is $\{6, 12, 24\}$, and the interval $[30, 120]$ is $\{30, 60, 120\}$. The map $\varphi(x) = \operatorname{lcm}(x, 30)$ sends $6 \mapsto 30$, $12 \mapsto 60$ and $24 \mapsto 120$, and the map $\psi(y) = \gcd(24, y)$ sends them back. Both intervals are chains with three elements.

**Example (Subspaces and the second isomorphism theorem).** Let $\alpha$ be the lattice of the subspaces of $\mathbb{R}^3$, with $\sqcap = \cap$ and $\sqcup = +$. It is modular. Let $a$ be a plane and $b$ a line with $b \not\subseteq a$. Then $a \sqcap b = 0$ and $a \sqcup b = \mathbb{R}^3$. The theorem says that the subspaces of the plane $a$ correspond to the subspaces that contain $b$, by $W \mapsto W + b$ with inverse $U \mapsto a \cap U$. For example, a line $W \subseteq a$ goes to the plane $W + b$, and $a \cap (W + b) = W$. This is the lattice form of the isomorphism $a \cong \mathbb{R}^3 / b$ of vector spaces.

**Counterexample (The pentagon).** Let $\alpha = N_5$, with $0 < u < v < 1$ and an element $c$ that is comparable only with $0$ and $1$. Then $v \sqcap c = 0$ and $v \sqcup c = 1$. The interval $[0, v] = \{0, u, v\}$ has three elements, and the interval $[c, 1] = \{c, 1\}$ has two. So the two intervals are not isomorphic, and the theorem fails. In the proof, the step $\psi(\varphi(x)) = x$ fails at $x = u$: $\varphi(u) = u \sqcup c = 1$ and $\psi(1) = v \sqcap 1 = v \ne u$. This is the failure of the modular law $(u \sqcup c) \sqcap v = u \sqcup (c \sqcap v)$ for $u \le v$.

**Example (Ideals of the integers).** Let $\alpha$ be the lattice of the ideals of $\mathbb{Z}$ under inclusion, with $\sqcap = \cap$. Each ideal is $n\mathbb{Z}$, and $m\mathbb{Z} \subseteq n\mathbb{Z}$ if and only if $n \mid m$. A strictly increasing chain of ideals $n_0 \mathbb{Z} \subsetneq n_1 \mathbb{Z} \subsetneq \dots$ with $n_0 \ne 0$ is finite, because each $n_{k+1}$ is a proper divisor of $n_k$. A chain that starts at $0$ continues with a nonzero ideal. So $\alpha$ has the ascending chain condition. An ideal $n\mathbb{Z}$ with $n > 1$ is inf-irreducible exactly when $n$ is a power of a prime, and so is the ideal $0$. The theorem gives the decomposition $60\mathbb{Z} = 4\mathbb{Z} \cap 3\mathbb{Z} \cap 5\mathbb{Z}$, from $60 = 2^2 \cdot 3 \cdot 5$.

### The library around it

The module `Mathlib.Order.ModularLattice` has the class `IsModularLattice` with the field `IsModularLattice.sup_inf_le_assoc_of_le`. The two forms of the modular law are `sup_inf_assoc_of_le` and `inf_sup_assoc_of_le`, and `DistribLattice.instIsModularLattice` makes each distributive lattice modular.

- `IsModularLattice.inf_sup_inf_assoc`: in a modular lattice, $(x \sqcap z) \sqcup (y \sqcap z) = ((x \sqcap z) \sqcup y) \sqcap z$.
- `isModularLattice_iff_inf_sup_inf_assoc`: a lattice is modular if and only if this identity holds for all $x, y, z$.

The diamond isomorphism has a second form `infIccOrderIsoIccSup'`, from $[a \sqcap b, b]$ to $[a, a \sqcup b]$, and the form `infIooOrderIsoIooSup` for open intervals. The lemmas `sup_strictMonoOn_Icc_inf` and `inf_strictMonoOn_Icc_sup` say that the two maps are strictly monotone on their intervals.

The corollary on atoms is in `Mathlib.Order.Atoms`. Its first step is `IsCompl.isAtom_iff_isCoatom` of Section 5, with the isomorphism `IsCompl.IicOrderIsoIci`, and the instance `IsModularLattice.complementedLattice_Ici` gives the complements in $[x, \top]$.

- `isAtomic_iff_isCoatomic`: for `[IsModularLattice α] [ComplementedLattice α]` on a bounded lattice, `IsAtomic α ↔ IsCoatomic α`.

The module `Mathlib.Order.SupIndep` defines `Finset.SupIndep`, `iSupIndep` and `sSupIndep`. The converses of the three propositions are `Finset.supIndep_iff_pairwiseDisjoint`, for a distributive lattice, and `iSupIndep_iff_pairwiseDisjoint` and `sSupIndep_iff_pairwiseDisjoint`, for a frame.

- `Finset.SupIndep.pairwiseDisjoint`: an independent finite family is pairwise disjoint on its index set, as a `Set.PairwiseDisjoint` statement.
- `iSupIndep.pairwiseDisjoint`: an independent family in a complete lattice is pairwise disjoint, as a `Pairwise` statement on `Disjoint`.
- `sSupIndep.pairwiseDisjoint`: an independent set in a complete lattice is pairwise disjoint.

The module `Mathlib.Order.Irreducible` defines `SupIrred` and `InfIrred`. The lemma `not_infIrred_top` says that $\top$ is not inf-irreducible, and `InfIrred.finset_inf_eq` says that an inf-irreducible element that is a finite infimum is one of the factors.

- `exists_infIrred_decomposition`: for `[SemilatticeInf α] [OrderTop α] [WellFoundedGT α]`, each element is `s.inf id` for a finite set `s` of inf-irreducible elements.

### Exercises

1. (A) Compute the diamond isomorphism for $a = 40$ and $b = 50$ in $\mathbb{N}$ with divisibility, and list the two intervals.
2. (A) In the lattice of the subgroups of $\mathbb{Z}$, let $a = 4\mathbb{Z}$ and $b = 6\mathbb{Z}$. Find $a \sqcap b$ and $a \sqcup b$, and check the theorem.
3. (B) Prove the converse of the theorem: if, for all $a$ and $b$, the map $\psi \circ \varphi$ is the identity on $[a \sqcap b, a]$, then the lattice is modular. *Hint:* for $x \le z$, apply the hypothesis to $a = z$, $b = y$ and the element $x \sqcup (y \sqcap z)$.
4. (B) Show that in the lattice $M_3$ the theorem holds, and that $M_3$ is modular, by the criterion for modularity.
5. (A) Show that an independent finite family $f$ on $s$ with $f(i) \ne \bot$ for all $i \in s$ is injective on $s$.
6. (B) Find the decomposition of the ideal $360\mathbb{Z}$ of $\mathbb{Z}$ into inf-irreducible ideals.
7. (C) Let $\alpha$ be a distributive lattice. Show that an inf-irreducible element $f$ is inf-prime: $b \sqcap c \le f$ gives $b \le f$ or $c \le f$. Deduce that two irredundant decompositions of an element into inf-irreducible elements are equal.

### Notes and history

The diamond isomorphism is the lattice form of the second isomorphism theorem, and the modular law is the property of the lattice of normal subgroups that the theorem needs. Modular lattices are also called Dedekind lattices, and the lattices of ideals and of submodules are their first examples. The decomposition into inf-irreducible elements is the order form of the first step of the theorem of Lasker and Noether: in a Noetherian ring each ideal is a finite intersection of irreducible ideals, and each irreducible ideal is primary.

### Reference

<?reference?>
