---
title: "The axioms of a matroid"
kind: theory
modules:
  - Mathlib.Combinatorics.Matroid.Basic
  - Mathlib.Combinatorics.Matroid.IndepAxioms
  - Mathlib.Combinatorics.Matroid.Circuit
  - Mathlib.Combinatorics.Matroid.Loop
  - Mathlib.Combinatorics.Matroid.Map
explains:
  E3: [Matroid]
  E2: [Matroid.aesop_mat, IndepMatroid, IndepMatroid.matroid, IndepMatroid.ofFinite, IndepMatroid.ofFinset, IndepMatroid.ofFinitary, IndepMatroid.ofFinitaryCardAugment, IndepMatroid.ofBdd, IndepMatroid.ofBddAugment, Matroid.ofIsBaseOfFinite, Matroid.ofExistsFiniteIsBase, Matroid.ofExistsMatroid, Matroid.ext_isCircuit, Matroid.IsCircuit.strong_multi_elimination, Matroid.IsLoop, Matroid.IsColoop, Matroid.map]
  E1: auto
lower:
  Matroid.aesop_mat: "the syntax of the tactic aesop_mat for the ground set goals X ⊆ M.E; it has no mathematical content"
  IndepMatroid: "an encoding of Matroid by independent sets, with no API of its own"
  IndepMatroid.matroid: "the bridge from IndepMatroid to Matroid; its only property is IndepMatroid.matroid_indep_iff"
  IndepMatroid.ofFinite: "a constructor of IndepMatroid for a finite ground set"
  IndepMatroid.ofFinset: "the form of IndepMatroid.ofFinite with the axioms stated for Finset; the matroid it gives is finitary"
  IndepMatroid.ofFinitary: "a constructor of IndepMatroid for finitary independence"
  IndepMatroid.ofFinitaryCardAugment: "a variant of IndepMatroid.ofFinitary with the augmentation axiom by size for finite sets"
  IndepMatroid.ofBdd: "a constructor of IndepMatroid for independent sets of bounded size"
  IndepMatroid.ofBddAugment: "a variant of IndepMatroid.ofBdd with the augmentation axiom by size"
  Matroid.ofIsBaseOfFinite: "a constructor of Matroid from the base axioms on a finite ground set"
  Matroid.ofExistsFiniteIsBase: "a variant of Matroid.ofIsBaseOfFinite for a matroid with one finite base"
  Matroid.ofExistsMatroid: "a technical constructor that copies a matroid with a given independence predicate"
  Matroid.ext_isCircuit: "the circuit form of the extensionality lemma Matroid.ext_indep, a consequence of Matroid.dep_iff_superset_isCircuit"
  Matroid.IsCircuit.strong_multi_elimination: "the form of Matroid.IsCircuit.strong_elimination for a family of circuits, proved by repeated elimination"
  Matroid.IsLoop: "the definition of a loop; its content is Matroid.isLoop_tfae of Section 2"
  Matroid.IsColoop: "the definition of a coloop; its content is Matroid.isColoop_tfae of Section 2"
  Matroid.map: "the transport of a matroid along an injective function; its API is Matroid.map_indep_iff of Section 3"
families: []
requires: [V03.C01, V03.C05, V04.C01, V04.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The axioms of a matroid

### Overview

Section 1 of this chapter lists the fields of the structure `Matroid` and the constructions of the library. This section studies the axioms themselves. It states the definition of a matroid by bases, proves its first properties, and explains why Mathlib needs a third axiom that the finite theory does not need. Then it gives the other sets of axioms that build a matroid and shows how each set implies the base axioms.

There are three reasons for several sets of axioms. First, the natural data of an example, such as the forests of a graph, is often the family of independent sets. Second, the maximality axiom is hard to check for an infinite ground set. Under a finiteness condition it is automatic, and a constructor with that condition does not ask for it. Third, a matroid is also determined by its circuits, and the elimination of circuits is the tool of many proofs.

The section ends with loops and coloops, the circuit form of the axioms, and the image of a matroid along an injective function.

Throughout, $\alpha$ is a type, $E \subseteq \alpha$ is a set, and $|X|$ is the size of a set $X$ in $\mathbb{N}_\infty$, as `Set.encard` measures it.

### Definitions

**Definition (Matroid).** A *matroid* $M$ on $\alpha$ is a set $E \subseteq \alpha$, the *ground set*, together with a family of subsets of $E$, the *bases*, with these three properties. A set is *independent* if it is a subset of a base.

1. (B1) There is a base.
2. (B2) If $B_1$ and $B_2$ are bases and $e \in B_1 \setminus B_2$, then there is $y \in B_2 \setminus B_1$ such that $(B_1 \setminus \{e\}) \cup \{y\}$ is a base.
3. (B3) If $X \subseteq E$ and $I \subseteq X$ is independent, then there is a maximal independent subset $J$ of $X$ with $I \subseteq J$.

::: mathlib
`Matroid` · `Mathlib.Combinatorics.Matroid.Basic`

`Matroid α` is a structure with the fields `E`, `IsBase` and `Indep`, the axiom `indep_iff'` that defines the independent sets from the bases, `exists_isBase` for (B1), `isBase_exchange : Matroid.ExchangeProperty IsBase` for (B2), `maximality` for (B3) through `Matroid.ExistsMaximalSubsetProperty`, and `subset_ground`. The independent sets are a field and not a definition, so that a construction can choose them freely up to the axiom `indep_iff'`.

<?decl Matroid?>
:::

The motivation is linear algebra. In a vector space the bases of the span of a finite set $E$ of vectors satisfy (B2): this is the exchange lemma of Steinitz. A matroid keeps the exchange lemma and forgets the vector space. The axiom (B3) is new. For a finite ground set it follows from the other axioms, as the lemma below shows. For an infinite ground set it is needed, because without it the restriction of a matroid to a subset can fail to have bases, and the dual can fail to be a matroid. With (B3), both operations of Section 3 work for all matroids.

**Definition (Ground set goals).** A *ground set goal* is a goal $X \subseteq E$ for a set $X$ and the ground set $E$ of a matroid. The tactic `aesop_mat` proves such goals from the hypotheses, and many lemmas of the library take a ground set goal as an argument with the default value `by aesop_mat`.

**Definition (Independence axioms).** An *independence matroid* on $\alpha$ is a set $E$ and a family of subsets of $E$, the independent sets, with these properties. (I1) The empty set is independent. (I2) A subset of an independent set is independent. (I3) If $I$ is independent and not maximal, and $B$ is a maximal independent set, then there is $x \in B \setminus I$ with $I \cup \{x\}$ independent. (I4) For $X \subseteq E$, each independent subset of $X$ is contained in a maximal independent subset of $X$. The *matroid of an independence matroid* has the ground set $E$ and the maximal independent sets as its bases. Its independent sets are the given ones.

The structure `IndepMatroid α` has these axioms as its fields, and the term `IndepMatroid.matroid` is the matroid with the same independent sets. A user who knows the independent sets of an example builds an `IndepMatroid` and then applies `IndepMatroid.matroid` to it. The lemma `IndepMatroid.matroid_indep_iff` then rewrites the independence of the matroid to the given predicate.

**Definition (Independence on a finite ground set).** Let $E$ be finite. A family of subsets of $E$ that satisfies (I1), (I2) and the augmentation axiom (I3') defines an independence matroid on $E$. The axiom (I3') says: if $I$ and $J$ are independent and $|I| < |J|$, then there is $e \in J \setminus I$ with $I \cup \{e\}$ independent. The same data with the independent sets given as finite sets of $\alpha$ defines an independence matroid on an arbitrary $E$. In that case a set is independent when all its finite subsets are.

The first construction is `IndepMatroid.ofFinite`, and the second is `IndepMatroid.ofFinset`, where the predicate is on `Finset α` and the size is `Finset.card`.

**Definition (Finitary independence).** Let a family of subsets of $E$ satisfy (I1), (I2) and (I3), and let it be *finitary*: a set is independent when all its finite subsets are independent. Then the family is an independence matroid. The same holds with (I3') for finite sets $I$ and $J$ in place of (I3).

These are `IndepMatroid.ofFinitary` and `IndepMatroid.ofFinitaryCardAugment`. The matroids that they give are of the class `Matroid.Finitary`.

**Definition (Bounded independence).** Let a family of subsets of $E$ satisfy (I1), (I2) and (I3), and let there be $n \in \mathbb{N}$ with $|I| \le n$ for each independent set $I$. Then the family is an independence matroid. The same holds with (I3') in place of (I3), with sizes in $\mathbb{N}_\infty$.

These are `IndepMatroid.ofBdd` and `IndepMatroid.ofBddAugment`, and the matroids that they give are of the class `Matroid.RankFinite`.

**Definition (Base axioms with a finiteness condition).** Let a family of subsets of $E$ satisfy (B1) and (B2). If $E$ is finite, the family is the family of bases of a matroid. The same holds if $E$ is arbitrary and one member of the family is finite.

These are `Matroid.ofIsBaseOfFinite` and `Matroid.ofExistsFiniteIsBase`. They ask for no proof of (B3).

**Definition (A copy of a matroid).** Let $P$ be a predicate on the subsets of $\alpha$, and assume that some matroid $M$ with ground set $E$ has exactly the sets with $P$ as its independent sets. The *copy* of $M$ is the matroid with the ground set $E$ whose independence predicate is $P$ by definition.

This is `Matroid.ofExistsMatroid`. The copy is equal to $M$, but the predicate $P$ is now its independence predicate by definition, so a proof can unfold it.

**Definition (Loop and coloop).** Let $M$ be a matroid. An element $e$ is a *loop* of $M$ if $e$ is in the closure of the empty set, that is, if $e \in E$ and $\{e\}$ is dependent. An element $e$ is a *coloop* of $M$ if it is a loop of the dual $M^*$, that is, if $e$ is in every base of $M$.

In Mathlib, `Matroid.IsLoop` is `e ∈ M.loops` with `M.loops = M.closure ∅`, and `Matroid.IsColoop` is `M✶.IsLoop e`. In a graph a loop is an edge with one end, and a coloop is a bridge, an edge that every spanning forest uses.

**Definition (Image of a matroid).** Let $M$ be a matroid on $\alpha$ with ground set $E$, and let $f : \alpha \to \beta$ be injective on $E$. The *image* $f(M)$ is the matroid on $\beta$ with the ground set $f(E)$ whose bases are the sets $f(B)$ for the bases $B$ of $M$.

This is `Matroid.map`, which takes the proof of `Set.InjOn f M.E` as an argument.

### Theorems and proofs

The first three results are the first properties of the definition. They show that the bases are determined by the independent sets, that the bases of a finite matroid have one size, and that (B3) is free for a finite ground set.

**Lemma (Bases are the maximal independent sets).** In a matroid, a set is a base if and only if it is a maximal independent set.

*Proof.* Let $B$ be a base. Then $B$ is independent. Let $I \supseteq B$ be independent, and let $B'$ be a base with $I \subseteq B'$. Suppose that some $e \in B'$ is not in $B$. The axiom (B2) for $B'$, $B$ and $e$ gives an element of $B \setminus B'$. But $B \subseteq I \subseteq B'$, so $B \setminus B'$ is empty. This is a contradiction, so $B' \subseteq B$ and $I = B$. So $B$ is maximal. Conversely, let $I$ be a maximal independent set and $B$ a base with $I \subseteq B$. The base $B$ is independent, so maximality gives $I = B$. $\square$

**Theorem (The bases have one size).** Let $B_1$ and $B_2$ be bases of a matroid, and let $B_1$ be finite. Then $B_2$ is finite and $|B_1| = |B_2|$.

*Proof.* Induction on $k = |B_1 \setminus B_2|$. If $k = 0$, then $B_1 \subseteq B_2$. The base $B_1$ is a maximal independent set by the lemma and $B_2$ is independent, so $B_1 = B_2$. If $k > 0$, choose $e \in B_1 \setminus B_2$. The axiom (B2) gives $y \in B_2 \setminus B_1$ such that $B_1' = (B_1 \setminus \{e\}) \cup \{y\}$ is a base. Then $B_1'$ is finite with $|B_1'| = |B_1|$, and $B_1' \setminus B_2 = (B_1 \setminus B_2) \setminus \{e\}$ has $k - 1$ elements. By induction, $B_2$ is finite and $|B_2| = |B_1'| = |B_1|$. $\square$

Mathlib proves the statement for all bases, finite or not, as `Matroid.IsBase.encard_eq_encard_of_isBase`, with sizes in $\mathbb{N}_\infty$. The case of two infinite bases needs (B3).

**Lemma (Maximality is free on a finite ground set).** If $E$ is finite and a family of subsets of $E$ satisfies (B1) and (B2), then it satisfies (B3).

*Proof.* Let $X \subseteq E$ and let $I \subseteq X$ be independent. The independent subsets of $X$ that contain $I$ form a finite family, and $I$ is a member. Choose a member $J$ of largest size. A member that contains $J$ has size at least $|J|$, so it is equal to $J$. So $J$ is a maximal independent subset of $X$, and $I \subseteq J$. $\square$

This lemma is the reason why `Matroid.ofIsBaseOfFinite` asks only for (B1) and (B2).

**Proposition (Finite augmentation gives a matroid).** Let $E$ be finite, and let a family of subsets of $E$ satisfy (I1), (I2) and (I3'). Then the maximal independent sets are the bases of a matroid whose independent sets are the given ones.

*Proof.* First, two maximal independent sets $B_1$, $B_2$ have the same size: if $|B_1| < |B_2|$, then (I3') gives $e \in B_2 \setminus B_1$ with $B_1 \cup \{e\}$ independent, and $B_1$ is not maximal. Let $r$ be this common size. Since $E$ is finite, each independent set lies in a maximal one, of size $r$. So an independent set of size $r$ has no independent strict superset, and it is maximal. By (I1) there is a maximal independent set, so (B1) holds. For (B2), let $e \in B_1 \setminus B_2$. The set $B_1 \setminus \{e\}$ has size $r - 1 < |B_2|$, so (I3') gives $y \in B_2$, $y \notin B_1 \setminus \{e\}$, with $B = (B_1 \setminus \{e\}) \cup \{y\}$ independent. Since $e \notin B_2$, $y \ne e$, so $y \notin B_1$. The set $B$ has size $r$, so it is maximal, a base. The axiom (B3) holds by the previous lemma. The independent sets of the matroid are the subsets of bases, which are the given ones by (I2). $\square$

**Proposition (Infinite ground sets).** Let a family of subsets of $E$ satisfy (I1), (I2) and (I3). If the family is finitary, or if the sizes of its members have an upper bound $n \in \mathbb{N}$, then it satisfies (I4).

*Proof idea.* Let $X \subseteq E$ and $I \subseteq X$ independent. In the finitary case, the independent subsets of $X$ that contain $I$, ordered by inclusion, satisfy the hypothesis of Zorn's lemma: a finite subset of the union of a chain lies in one member of the chain, so the union is independent. A maximal element is the set that (I4) asks for. In the bounded case, choose an independent $J$ with $I \subseteq J \subseteq X$ of largest size; it exists since the sizes are at most $n$, and it is maximal. A family with one finite base has all its bases of that size by the theorem above, so it is bounded, and this is the case of `Matroid.ofExistsFiniteIsBase`. $\square$

**Proposition (Circuits determine the matroid).** Let $M_1$ and $M_2$ be matroids with the same ground set $E$, and let a set $C \subseteq E$ be a circuit of $M_1$ if and only if it is a circuit of $M_2$. Then $M_1 = M_2$.

*Proof.* By `Matroid.dep_iff_superset_isCircuit`, a set $X \subseteq E$ is dependent in $M_i$ if and only if it contains a circuit of $M_i$. The two matroids have the same circuits, so they have the same dependent subsets of $E$, and so the same independent subsets of $E$. By `Matroid.ext_indep` they are equal. $\square$

**Proposition (Strong elimination for a family of circuits).** Let $C_0$ be a circuit, and let $(C_i)_{i \in \iota}$ be circuits with elements $x_i \in C_0 \cap C_i$ such that $x_i \in C_j$ only for $j = i$. Let $z \in C_0$ be in no $C_i$. Then there is a circuit $C$ with $z \in C$ and $C \subseteq (C_0 \cup \bigcup_i C_i) \setminus \{x_i : i \in \iota\}$.

*Proof idea.* For a finite family $C_1, \ldots, C_m$, use induction on $m$. Let $C'$ be a circuit with $z \in C'$, $C' \subseteq C_0 \cup C_1 \cup \cdots \cup C_{m-1}$, that avoids $x_1, \ldots, x_{m-1}$. If $x_m \notin C'$, then $C'$ is the answer. Otherwise apply the strong elimination `Matroid.IsCircuit.strong_elimination` to $C'$ and $C_m$ at $x_m$, with $z \in C' \setminus C_m$. It gives a circuit that contains $z$, avoids $x_m$, and lies in $C' \cup C_m$. It also avoids $x_1, \ldots, x_{m-1}$, since these are in neither $C'$ nor $C_m$. The library proves the statement for an arbitrary family by an argument with the closure. $\square$

**Proposition (Coloops are in every base).** An element $e \in E$ is a coloop of $M$ if and only if $e$ is in every base of $M$.

*Proof.* By `Matroid.isLoop_tfae`, $e$ is a loop of $M^*$ if and only if $e \in E \setminus B^*$ for each base $B^*$ of $M^*$. The bases of $M^*$ are the sets $E \setminus B$ for the bases $B$ of $M$. So $e$ is a coloop if and only if $e \notin E \setminus B$, that is $e \in B$, for each base $B$. $\square$

### Examples

**Example (The uniform matroid $U_{2,4}$).** Let $E = \{1, 2, 3, 4\}$ and let the independent sets be the subsets with at most $2$ elements. The axioms (I1) and (I2) are clear. For (I3'), let $|I| < |J| \le 2$. If $I = \emptyset$, add any element of $J$. If $|I| = 1$, then $J$ has two elements, one of them is not in $I$, and adding it gives a set of size $2$. So `IndepMatroid.ofFinite` gives a matroid. Its bases are the $6$ pairs, its circuits are the $4$ triples, and it has no loops and no coloops. The complements of the pairs are pairs, so $U_{2,4}$ is its own dual.

**Example (The forests of a graph).** Let a graph have the vertices $a, b, c, d$ and the edges $1 = ab$, $2 = bc$, $3 = ca$, $4 = cd$, and an edge $5$ from $d$ to $d$. Let the independent sets be the sets of edges with no cycle. The bases are the spanning forests $\{1, 2, 4\}$, $\{1, 3, 4\}$ and $\{2, 3, 4\}$, and (B2) can be checked on these three sets. The circuits are $\{1, 2, 3\}$ and $\{5\}$. So $5$ is a loop, and $4$ is a coloop, since it is in every base. The bridge $4$ is the only edge that joins $d$ to the other vertices.

**Counterexample (No augmentation).** On $E = \{1, 2, 3\}$ let the independent sets be $\emptyset$, $\{1\}$, $\{2\}$, $\{3\}$ and $\{1, 2\}$. The family satisfies (I1) and (I2). For $I = \{3\}$ and $J = \{1, 2\}$, neither $\{1, 3\}$ nor $\{2, 3\}$ is independent, so (I3') fails. The maximal independent sets $\{3\}$ and $\{1, 2\}$ have different sizes, so the theorem on the size of bases shows that no matroid has these independent sets.

### The library around it

- `Matroid`: the structure of the definition, with the base axioms and the maximality axiom as fields.
- `Matroid.aesop_mat`: the tactic `aesop_mat`, which proves ground set goals.
- `IndepMatroid`: the structure with the axioms (I1) to (I4) and `subset_ground` as fields.
- `IndepMatroid.matroid`: the matroid of an `IndepMatroid`, with the same independent sets.
- `IndepMatroid.ofFinite`: an `IndepMatroid` from (I1), (I2) and (I3') with `Set.ncard`, for `E.Finite`.
- `IndepMatroid.ofFinset`: the same axioms for a predicate on `Finset α`.
- `IndepMatroid.ofFinitary`: an `IndepMatroid` from (I1), (I2), (I3) and the finitary condition.
- `IndepMatroid.ofFinitaryCardAugment`: the finitary form with (I3') for finite sets.
- `IndepMatroid.ofBdd`: an `IndepMatroid` from (I1), (I2), (I3) and a bound `n` on `Set.encard`.
- `IndepMatroid.ofBddAugment`: the bounded form with (I3') by `Set.encard`.
- `Matroid.ofIsBaseOfFinite`: a matroid from (B1) and (B2) for `E.Finite`.
- `Matroid.ofExistsFiniteIsBase`: a matroid from (B2) and a finite base.
- `Matroid.ofExistsMatroid`: the copy of a matroid that exists, with a given independence predicate.
- `Matroid.ext_isCircuit`: two matroids with the same ground set and the same circuits in it are equal.
- `Matroid.IsCircuit.strong_multi_elimination`: the strong elimination for a family `C : ι → Set α` with elements `x : ι → α`.
- `Matroid.IsLoop`: `M.IsLoop e` is `e ∈ M.loops`, the closure of `∅`.
- `Matroid.IsColoop`: `M.IsColoop e` is `M✶.IsLoop e`.
- `Matroid.map`: the image `M.map f hf` along `f` with `hf : Set.InjOn f M.E`.

### Exercises

1. (A) Show that the free matroid on a finite set $E$, with every subset independent, satisfies (I1), (I2) and (I3'), and find its circuits, loops and coloops.
2. (A) In the matroid of the forests of the example, find the dual matroid and its loops.
3. (B) Show that the subsets of size at most $r$ of a finite set $E$ form a matroid $U_{r, n}$ with $n = |E|$, and that its dual is $U_{n - r, n}$.
4. (B) Prove (I3) from (I3') for a finite ground set.
5. (B) Let $f : \alpha \to \beta$ be injective on $E$. Show that $e$ is a loop of $M$ if and only if $f(e)$ is a loop of the image $f(M)$.
6. (C) Prove the strong elimination `Matroid.IsCircuit.strong_elimination` for a finite matroid from the weak elimination `Matroid.IsCircuit.elimination`, by induction on $|C_1 \cup C_2|$.

### Notes and history

The base axioms and the independence axioms of finite matroids are in Oxley, *Matroid Theory*, Chapter 1. The axiom (B3) comes from the theory of infinite matroids with duality, and Mathlib follows that definition.

### Reference

<?reference?>
