---
title: The Jordan-Hölder theorem
kind: theory
modules:
  - Mathlib.Order.JordanHolder
explains:
  E3: [CompositionSeries.jordan_holder]
  E2: [JordanHolderLattice, CompositionSeries, CompositionSeries.Equivalent, JordanHolderLattice.IsMaximal, JordanHolderLattice.Iso, JordanHolderLattice.second_iso, CompositionSeries.exists_last_eq_snoc_equivalent, CompositionSeries.Equivalent.snoc_snoc_swap]
  E1: auto
lower:
  JordanHolderLattice: "the structure on which CompositionSeries.jordan_holder is proved; its axioms are stated in the Definitions part and the theorem is the E3 result"
  CompositionSeries: "a RelSeries for JordanHolderLattice.IsMaximal, the object of CompositionSeries.jordan_holder, which carries the E3 treatment"
  CompositionSeries.Equivalent: "the relation in the conclusion of CompositionSeries.jordan_holder; Lemma 1 proves that it is an equivalence relation"
  JordanHolderLattice.IsMaximal: "the field of JordanHolderLattice that gives the relation maximal below; for a modular lattice it is CovBy"
  JordanHolderLattice.Iso: "the equivalence relation on steps that JordanHolderLattice.second_iso generates; it appears only in the statement of CompositionSeries.Equivalent"
families: []
requires: [V01]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The Jordan-Hölder theorem

### Overview

A finite group has many composition series, but all of them have the same length and the same simple factors, up to order. A module of finite length has the same property. The theorem of Jordan and Hölder states this fact, and its proof uses only the lattice of subobjects and the second isomorphism theorem. Mathlib states the theorem once, for an abstract lattice with a relation "maximal below", and the group and module forms follow from it.

Section 8 of this chapter introduced composition series as finite chains and gave a sketch of the proof. This section gives the full proof on paper. It uses the operations $x \sqcup y$ (least upper bound) and $x \sqcap y$ (greatest lower bound) of a lattice. Chapter 3 studies lattices in detail, but this section needs only the two operations and the fact that $x \sqcup y$ is the least common upper bound and $x \sqcap y$ the greatest common lower bound of $x$ and $y$.

### Definitions

**Definition (Jordan-Hölder lattice).** A *Jordan-Hölder lattice* is a lattice $X$ with a relation $x \prec y$, read "$x$ is maximal below $y$", that satisfies three axioms:

1. if $x \prec y$, then $x < y$;
2. if $x \prec z$, $y \prec z$ and $x \ne y$, then $x \sqcup y = z$;
3. if $x \prec x \sqcup y$ and $y \prec x \sqcup y$, then $x \sqcap y \prec x$.

In axiom 3, the roles of $x$ and $y$ can be exchanged, since $x \sqcup y = y \sqcup x$ and $x \sqcap y = y \sqcap x$. So the hypothesis of axiom 3 also gives $x \sqcap y \prec y$.

The model is the lattice of normal subgroups of a group, with $H \prec K$ if $H$ is a maximal normal subgroup of $K$, or the lattice of submodules of a module, with $N \prec M$ if $N$ is a maximal proper submodule of $M$. In each modular lattice the covering relation $x \lessdot y$ of Section 5 of this chapter satisfies the axioms.

**Definition (Isomorphic steps).** A *step* is a pair $(x, y)$ of elements. The relation $\sim$ on steps is the smallest equivalence relation with $(x, x \sqcup y) \sim (x \sqcap y, y)$ whenever $x \prec x \sqcup y$.

For modules, $(x \sqcup y)/x$ and $y/(x \sqcap y)$ are isomorphic by the second isomorphism theorem, so two related steps have isomorphic quotients. The relation $\sim$ is the smallest relation for which the proof works.

**Definition (Composition series).** A *composition series* of length $n$ is a sequence $x_0 \prec x_1 \prec \cdots \prec x_n$. Its *head* is $x_0$, its *last entry* is $x_n$, and its steps are $(x_{i}, x_{i+1})$ for $0 \le i < n$. Two composition series $s$ and $t$, of lengths $n$ and $m$, are *equivalent* if there is a bijection $\sigma : \{0, \dots, n-1\} \to \{0, \dots, m-1\}$ such that step $i$ of $s$ is $\sim$ step $\sigma(i)$ of $t$.

By axiom 1 the entries of a composition series increase strictly. So a series has length $0$ exactly when its head is its last entry. Equivalent series have the same length, since a bijection exists between their sets of steps.

### Theorems and proofs

For a composition series $s$ with last entry $c$ and an element $z$ with $c \prec z$, write $s \cdot z$ for the series $s$ followed by $z$. For a series $s$ of length $n \ge 1$, write $s^-$ for $s$ without its last entry. Then $s = s^- \cdot x_n$.

**Lemma 1 (Equivalence).** Equivalence of composition series is an equivalence relation.

*Proof.* The identity bijection shows that $s$ is equivalent to $s$, since $\sim$ is reflexive. If $\sigma$ shows that $s$ is equivalent to $t$, then $\sigma^{-1}$ shows that $t$ is equivalent to $s$, since $\sim$ is symmetric. If $\sigma$ and $\tau$ show that $s$ is equivalent to $t$ and $t$ to $u$, then $\tau \circ \sigma$ shows that $s$ is equivalent to $u$, since $\sim$ is transitive. $\square$

**Lemma 2 (Adding a step).** Let $s$ and $t$ be equivalent series of length $n$, with last entries $c$ and $d$. Let $c \prec z$ and $d \prec w$ with $(c, z) \sim (d, w)$. Then $s \cdot z$ and $t \cdot w$ are equivalent.

*Proof.* Let $\sigma$ show that $s$ is equivalent to $t$. Extend $\sigma$ to $\{0, \dots, n\}$ with $\sigma(n) = n$. It is a bijection. Step $n$ of $s \cdot z$ is $(c, z)$, and step $n$ of $t \cdot w$ is $(d, w)$, and they are related by hypothesis. The other steps are related by the choice of $\sigma$. $\square$

**Lemma 3 (Exchanging two steps).** Let $s$ be a series with last entry $c$. Let $c \prec x_1 \prec y$ and $c \prec x_2 \prec y$, with $(c, x_1) \sim (x_2, y)$ and $(x_1, y) \sim (c, x_2)$. Then $s \cdot x_1 \cdot y$ and $s \cdot x_2 \cdot y$ are equivalent.

*Proof.* Let $n$ be the length of $s$. Both series have length $n + 2$, and they have the same first $n$ steps. Let $\sigma$ exchange $n$ and $n + 1$ and fix the other indices. Step $n$ of the first series is $(c, x_1)$, and step $n + 1$ of the second is $(x_2, y)$. Step $n + 1$ of the first is $(x_1, y)$, and step $n$ of the second is $(c, x_2)$. The hypotheses relate these pairs. $\square$

The next lemma is the heart of the proof. It moves an arbitrary element maximal below the top into the last place of a series, and it keeps the series up to equivalence.

**Lemma 4 (The key step).** Let $s$ be a composition series of length $n$ with head $a$ and last entry $z$. Let $x \prec z$ with $a \le x$. Then there is a composition series $t$ of length $n - 1$ with head $a$ and last entry $x$ such that $s$ is equivalent to $t \cdot z$.

*Proof.* By induction on $n$. If $n = 0$, then $a = z$, and $a \le x < z$ by axiom 1. This is impossible, so the claim holds.

Let $n \ge 1$, and let $y = x_{n-1}$ be the entry of $s$ before $z$. Then $y \prec z$, and $s = s^- \cdot z$, where $s^-$ has length $n - 1$, head $a$ and last entry $y$.

*Case $y = x$.* Take $t = s^-$. Then $t \cdot z = s$, and Lemma 1 gives the claim.

*Case $y \ne x$.* By axiom 2, $x \sqcup y = z$. So $x \prec x \sqcup y$ and $y \prec x \sqcup y$, and axiom 3 gives $c \prec x$ and $c \prec y$ for $c = x \sqcap y$. The head $a$ is below $x$ by hypothesis and below $y$ because $y$ is an entry of $s$, so $a \le c$. The induction hypothesis, for $s^-$ and the element $c \prec y$, gives a series $t'$ of length $n - 2$ with head $a$ and last entry $c$ such that $s^-$ is equivalent to $t' \cdot y$. Put $t = t' \cdot x$. It is a composition series because $c \prec x$, and it has length $n - 1$, head $a$ and last entry $x$.

It remains to show that $s$ is equivalent to $t \cdot z = t' \cdot x \cdot z$. First, Lemma 2 with the step $(y, z) \sim (y, z)$ shows that $s = s^- \cdot z$ is equivalent to $t' \cdot y \cdot z$. Second, apply Lemma 3 to $t'$ with $x_1 = y$, $x_2 = x$ and the top $z$. The generating relation with $x \prec x \sqcup y = z$ gives $(x, z) \sim (c, y)$, so $(c, y) \sim (x, z)$ by symmetry. The generating relation with $y \prec y \sqcup x = z$ gives $(y, z) \sim (c, x)$. So Lemma 3 shows that $t' \cdot y \cdot z$ is equivalent to $t' \cdot x \cdot z$. Lemma 1 combines the two equivalences. $\square$

**Theorem (Jordan and Hölder).** Let $X$ be a Jordan-Hölder lattice. Two composition series with the same head and the same last entry are equivalent. In particular they have the same length.

*Proof.* By induction on the length $n$ of the first series $s_1$, for all series $s_2$ with the same head $a$ and the same last entry $z$.

If $n = 0$, then $a = z$. So $s_2$ has head equal to last entry, and its length is $0$ too. Both series have no steps, and the empty bijection shows the equivalence.

Let $n \ge 1$. Then $a \ne z$, so $s_2$ has length at least $1$. Let $x$ be the entry of $s_2$ before $z$. Then $x \prec z$, and $a \le x$, since the entries of $s_2$ increase from $a$. Lemma 4, applied to $s_1$ and $x$, gives a series $t$ of length $n - 1$ from $a$ to $x$ such that $s_1$ is equivalent to $t \cdot z$. The series $s_2^-$ also goes from $a$ to $x$. The induction hypothesis, for the series $t$ of length $n - 1$, shows that $t$ is equivalent to $s_2^-$. Lemma 2 with the step $(x, z) \sim (x, z)$ shows that $t \cdot z$ is equivalent to $s_2^- \cdot z = s_2$. By Lemma 1, $s_1$ is equivalent to $s_2$. $\square$

The proof needs each axiom. Axiom 1 makes series of length $0$ trivial and gives the base case of Lemma 4. Axioms 2 and 3 build the element $x \sqcap y$ of Lemma 4. The counterexample below shows that the theorem fails without axiom 3.

::: mathlib
`CompositionSeries.jordan_holder` · `Mathlib.Order.JordanHolder`

The class `JordanHolderLattice X` has the field `JordanHolderLattice.IsMaximal` and the three axioms of the text. A `CompositionSeries X` is a `RelSeries` for this relation, with `RelSeries.head`, `RelSeries.last`, `RelSeries.snoc` and `RelSeries.eraseLast`. The theorem takes `s₁.head = s₂.head` and `s₁.last = s₂.last`, and it gives `s₁.Equivalent s₂`. Lemma 4 is `CompositionSeries.exists_last_eq_snoc_equivalent`, Lemma 3 is `CompositionSeries.Equivalent.snoc_snoc_swap`, and the generating relation is `JordanHolderLattice.second_iso`.

<?decl CompositionSeries.jordan_holder?>
:::

### Examples

**Example (The cyclic group of order 12).** Let $X$ be the lattice of subgroups of $\mathbb{Z}/12$. The group is abelian, so each subgroup is normal, and the lattice is modular. Take $\prec$ to be the covering relation: $H \prec K$ if $H$ has prime index in $K$. Three composition series from $0$ to $\mathbb{Z}/12$ are
$$0 \prec \langle 6 \rangle \prec \langle 2 \rangle \prec \mathbb{Z}/12, \qquad 0 \prec \langle 4 \rangle \prec \langle 2 \rangle \prec \mathbb{Z}/12, \qquad 0 \prec \langle 6 \rangle \prec \langle 3 \rangle \prec \mathbb{Z}/12.$$
The orders of the subgroups are $1, 2, 6, 12$, then $1, 3, 6, 12$, then $1, 2, 4, 12$. So the indices of the steps are $(2, 3, 2)$, $(3, 2, 2)$ and $(2, 2, 3)$. Each series has length $3$, and the factors are $\mathbb{Z}/2$ twice and $\mathbb{Z}/3$ once in each series, in different orders. The first two series differ in the step below $\langle 2 \rangle$, as in Lemma 3. With $x = \langle 4 \rangle$ and $y = \langle 6 \rangle$, the sum is $\langle 4 \rangle + \langle 6 \rangle = \langle 2 \rangle$ and the intersection is $0$. The generating relation gives $(\langle 4 \rangle, \langle 2 \rangle) \sim (0, \langle 6 \rangle)$ and $(\langle 6 \rangle, \langle 2 \rangle) \sim (0, \langle 4 \rangle)$, and both related pairs have quotients of the same order.

**Example (Divisors and prime factors).** Let $X$ be the positive divisors of $n = 360 = 2^3 \cdot 3^2 \cdot 5$, ordered by divisibility, with $x \sqcup y = \operatorname{lcm}(x, y)$ and $x \sqcap y = \gcd(x, y)$. This lattice is distributive, so it is modular. Here $x \lessdot y$ exactly when $y / x$ is a prime. A composition series from $1$ to $n$ multiplies by one prime at each step, so it is a way to write $n$ as an ordered product of primes. For the generating relation, $\operatorname{lcm}(x, y) / x = y / \gcd(x, y)$, so related steps multiply by the same prime. The theorem says that two composition series use each prime the same number of times: each series of $360$ has length $6$ and uses $2$ three times, $3$ twice and $5$ once. This is the uniqueness part of the factorization of $360$ into primes.

**Counterexample (Axiom 3 is needed).** Let $N_5$ be the lattice with elements $0 < a < c < 1$ and $0 < b < 1$, where $b$ is incomparable with $a$ and $c$. With the covering relation, $0 \lessdot a \lessdot c \lessdot 1$ and $0 \lessdot b \lessdot 1$ are two composition series from $0$ to $1$, of lengths $3$ and $2$. So the conclusion fails. Axioms 1 and 2 hold for the covering relation, but axiom 3 fails: $c \lessdot c \sqcup b = 1$ and $b \lessdot 1$, but $c \sqcap b = 0$ is not covered by $c$, since $0 < a < c$.

### The library around it

Each lattice with `IsWeakLowerModularLattice`, and so each modular lattice, is a `JordanHolderLattice` with the covering relation `CovBy` as the maximal step. The relation $x \prec y$ of the text is `JordanHolderLattice.IsMaximal x y`, a field of the class, so each instance chooses it; the three axioms are the fields `JordanHolderLattice.lt_of_isMaximal`, `JordanHolderLattice.sup_eq_of_isMaximal` and `JordanHolderLattice.isMaximal_inf_left_of_isMaximal_sup`. The relation $\sim$ on steps is `JordanHolderLattice.Iso`, a relation on pairs `X × X` that Mathlib defines as the equivalence relation that the second isomorphism relation generates, with `JordanHolderLattice.iso_symm` and `JordanHolderLattice.iso_trans`. The lattice of submodules of a module is modular, and `JordanHolderLattice.Iso.linearEquiv` turns the relation of isomorphic steps into a linear isomorphism of the quotient modules. The lemma `CompositionSeries.Equivalent.length_eq` gives the equality of lengths, and `CompositionSeries.Equivalent.snoc` is Lemma 2. The entries of a series form a chain (`CompositionSeries.total`) and increase strictly (`CompositionSeries.strictMono`). Section 8 of this chapter describes the type `RelSeries` of finite series and the Krull dimension.

### Exercises

1. (A) List all composition series from $0$ to $\mathbb{Z}/12$ in the lattice of subgroups, and check that each has the factors $\mathbb{Z}/2$, $\mathbb{Z}/2$ and $\mathbb{Z}/3$.
2. (A) Count the composition series from $1$ to $p^2 q$ in the lattice of divisors, for distinct primes $p$ and $q$.
3. (B) Show that the covering relation of a distributive lattice satisfies axiom 3. *Hint:* if $x \lessdot x \sqcup y$ and $x \sqcap y \le w \le x$, compare $w \sqcup y$ with $y$ and $x \sqcup y$.
4. (B) In the lattice $M_3$ with elements $0 < a, b, c < 1$ and $a, b, c$ pairwise incomparable, check the three axioms for the covering relation, and find all composition series from $0$ to $1$.
5. (B) Let $X$ be a modular lattice of finite length, with the covering relation. Deduce from the theorem that two maximal chains from $\bot$ to $\top$ have the same number of elements.
6. (C) Show that the subspaces of $\mathbb{R}^3$, with the covering relation, form a Jordan-Hölder lattice, and deduce from the theorem that each maximal chain of subspaces from $0$ to $\mathbb{R}^3$ has length $3$.

### Notes and history

The theorem has the names of Camille Jordan and Otto Hölder in the textbooks of group theory. The abstract form for lattices with a relation "maximal below" follows the approach of the lattice theory books, for example Birkhoff, *Lattice Theory*.

### Reference

<?reference?>
