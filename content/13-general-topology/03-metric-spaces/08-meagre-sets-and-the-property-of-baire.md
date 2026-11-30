---
title: Meagre sets and the property of Baire
kind: theory
modules:
  - Mathlib.Topology.Baire.BaireMeasurable
  - Mathlib.Topology.GDelta.Basic
explains:
  E3: [BaireMeasurableSet]
  E2: [isClosed_isNowhereDense_iff_compl, isMeagre_iff_countable_union_isNowhereDense]
  E1: auto
lower:
  isClosed_isNowhereDense_iff_compl: "a two line lemma on closed sets that the section proves as a step to the description of meagre sets"
  isMeagre_iff_countable_union_isNowhereDense: "the link between the filter definition of meagre sets in Mathlib and the definition of Section 2, with a short proof here"
families: []
requires: [V02, V03, V13.C01, V13.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Meagre sets and the property of Baire

### Overview

Section 2 defines the nowhere dense sets and the meagre sets, and proves the Baire category theorem: in a complete metric space a meagre set has empty interior. So a meagre set is small in a topological sense, in the same way that a set of measure zero is small in the sense of measure. A property that holds outside a meagre set holds for most points.

This section uses that idea to make a topological form of measurability. A set has the property of Baire if it is equal to an open set, up to a meagre set. The main theorem says that these sets form a $\sigma$-algebra: the family is closed under complements and countable unions, and it contains the open sets and the meagre sets. So each Borel set has the property of Baire. Mathlib calls these sets `BaireMeasurableSet`.

The section first proves two descriptions of nowhere dense and meagre sets that Mathlib uses to link its filter definitions to the classical definitions. Then it proves the main theorem, and it shows that the property is kept by preimages under continuous open maps.

### Definitions

The definitions of Section 2 are as follows. A set $A$ in a topological space $X$ is nowhere dense if $\operatorname{int}(\overline{A}) = \emptyset$. It is meagre if it is contained in a countable union of nowhere dense sets. A set is residual if its complement is meagre. The symmetric difference of two sets is $s \mathbin{\triangle} t = (s \setminus t) \cup (t \setminus s)$.

Mathlib defines the residual sets first. The filter `residual X` is the smallest filter that contains each dense open set and is closed under countable intersections. So a set is residual if and only if it contains a countable intersection of dense open sets. Then `IsMeagre s` means that $s^{c}$ is residual. The first proposition of the next part shows that this agrees with the definition by nowhere dense sets.

**Definition (Property of Baire).** Let $X$ be a topological space. A set $s \subseteq X$ has the *property of Baire* if there is an open set $U \subseteq X$ such that $s \mathbin{\triangle} U$ is meagre. Equivalently, $s$ and $U$ agree on a residual set: there is a residual set $R$ with $s \cap R = U \cap R$.

The two forms of the definition are equal because $x \in s \mathbin{\triangle} U$ if and only if $s$ and $U$ do not agree at $x$. If $s \mathbin{\triangle} U$ is meagre, take $R = (s \mathbin{\triangle} U)^{c}$. If $s \cap R = U \cap R$ for a residual $R$, then $s \mathbin{\triangle} U \subseteq R^{c}$, and a subset of a meagre set is meagre.

::: mathlib
`BaireMeasurableSet` · `Mathlib.Topology.Baire.BaireMeasurable`

`BaireMeasurableSet s` is the definition of this section, in a form that is equivalent to it. Mathlib takes a Borel set in place of an open set: $s$ is Baire measurable if it agrees with a Borel set on a residual set. In Lean it is the `MeasurableSet` of the $\sigma$-algebra `eventuallyMeasurableSpace (borel α) (residual α)`, so the $\sigma$-algebra laws come at no cost. The theorem `BaireMeasurableSet.iff_residualEq_isOpen` gives the form with an open set, and the main theorem below proves it.

<?decl BaireMeasurableSet?>
:::

**Example (Meagre sets and their complements).** The set $\mathbb{Q}$ of rational numbers is meagre in $\mathbb{R}$. It is the countable union of the sets $\{q\}$, and each $\{q\}$ is closed with empty interior, so it is nowhere dense. Thus $\mathbb{Q}$ has the property of Baire with $U = \emptyset$, since $\mathbb{Q} \mathbin{\triangle} \emptyset = \mathbb{Q}$. Its complement, the set of irrational numbers, has the property with $U = \mathbb{R}$, since $(\mathbb{R} \setminus \mathbb{Q}) \mathbin{\triangle} \mathbb{R} = \mathbb{Q}$.

**Example (Closed sets).** Let $F$ be a closed set and let $U = \operatorname{int} F$. Then $F \mathbin{\triangle} U = F \setminus \operatorname{int} F$, because $U \subseteq F$. This set is closed. Let $V$ be an open set inside it. Then $V \subseteq F$, so $V \subseteq \operatorname{int} F$. But $V$ is also disjoint from $\operatorname{int} F$, so $V = \emptyset$. Thus $F \setminus \operatorname{int} F$ is a closed set with empty interior, so it is nowhere dense, and $F$ has the property of Baire. For $F = [0, 1]$ in $\mathbb{R}$ the open set is $(0, 1)$ and the meagre difference is $\{0, 1\}$.

### Theorems and proofs

#### Nowhere dense and meagre sets

The facts on meagre sets that the proofs use are these. A subset of a meagre set is meagre (`IsMeagre.mono`). A countable union of meagre sets is meagre (`isMeagre_iUnion`), because a countable intersection of residual sets is residual. A nowhere dense set is meagre (`IsNowhereDense.isMeagre`).

**Proposition (Closed nowhere dense sets).** Let $F$ be a subset of a topological space $X$. Then $F$ is closed and nowhere dense if and only if $F^{c}$ is open and dense.

*Proof.* The set $F$ is closed if and only if $F^{c}$ is open. For a closed $F$ the closure is $\overline{F} = F$, so $F$ is nowhere dense if and only if $\operatorname{int} F = \emptyset$. The closure of the complement is $\overline{F^{c}} = (\operatorname{int} F)^{c}$. So $\operatorname{int} F = \emptyset$ if and only if $\overline{F^{c}} = X$, that is, if and only if $F^{c}$ is dense. $\square$

::: mathlib
`isClosed_isNowhereDense_iff_compl` · `Mathlib.Topology.GDelta.Basic`

The proposition, as `IsClosed s ∧ IsNowhereDense s ↔ IsOpen sᶜ ∧ Dense sᶜ`. The proof in Mathlib uses `IsClosed.isNowhereDense_iff`, which says that a closed set is nowhere dense if and only if its interior is empty.

<?decl isClosed_isNowhereDense_iff_compl?>
:::

**Proposition (Meagre sets).** A set $s$ satisfies `IsMeagre s` if and only if there is a countable family $S$ of nowhere dense sets with $s \subseteq \bigcup S$.

*Proof.* Suppose that $s^{c}$ is residual. Then $s^{c}$ contains $\bigcap_n U_n$ for a countable family of dense open sets $U_n$. Take complements: $s \subseteq \bigcup_n U_n^{c}$. By the previous proposition each $U_n^{c}$ is closed and nowhere dense. So $S = \{U_n^{c}\}$ is a family of the required kind.

Conversely, let $S$ be a countable family of nowhere dense sets with $s \subseteq \bigcup S$. For each $t \in S$ the closure $\overline{t}$ is closed, and it is nowhere dense, since $\overline{\overline{t}} = \overline{t}$. By the previous proposition $\overline{t}^{c}$ is open and dense. Thus $\bigcap_{t \in S} \overline{t}^{c}$ is a countable intersection of dense open sets, so it is residual. It is a subset of $s^{c}$, because $s \subseteq \bigcup S \subseteq \bigcup_{t \in S} \overline{t}$. A filter contains each superset of its sets, so $s^{c}$ is residual. $\square$

::: mathlib
`isMeagre_iff_countable_union_isNowhereDense` · `Mathlib.Topology.GDelta.Basic`

The proposition. The form with an equality, $s = \bigcup S$, is `isMeagre_iff_eq_countable_union_isNowhereDense`.

<?decl isMeagre_iff_countable_union_isNowhereDense?>
:::

**Lemma (The boundary of an open set).** Let $U$ be an open set. Then $\overline{U} \setminus U$ is closed and nowhere dense.

*Proof.* The set $\overline{U} \setminus U = \overline{U} \cap U^{c}$ is an intersection of two closed sets, so it is closed. Let $V$ be an open set with $V \subseteq \overline{U} \setminus U$. Suppose that $V$ has a point $x$. Then $x \in \overline{U}$, and $V$ is a neighbourhood of $x$, so $V$ meets $U$. But $V \subseteq U^{c}$. This is a contradiction, so $V = \emptyset$. Thus the closed set $\overline{U} \setminus U$ has empty interior, and it is nowhere dense. $\square$

#### The $\sigma$-algebra of sets with the property of Baire

**Theorem (Property of Baire).** Let $X$ be a topological space and let $\mathcal{B}$ be the family of sets $s \subseteq X$ such that $s \mathbin{\triangle} U$ is meagre for some open $U$. Then:

1. each open set and each meagre set is in $\mathcal{B}$;
2. if $s \in \mathcal{B}$, then $s^{c} \in \mathcal{B}$;
3. if $s_n \in \mathcal{B}$ for each $n \in \mathbb{N}$, then $\bigcup_n s_n \in \mathcal{B}$.

So $\mathcal{B}$ is a $\sigma$-algebra that contains the open sets, and it contains each Borel set. A set $s$ is in $\mathcal{B}$ if and only if $s$ agrees with a Borel set on a residual set, that is, if and only if `BaireMeasurableSet s`.

*Proof.* (1) For an open $U$ the difference $U \mathbin{\triangle} U$ is empty, and the empty set is meagre. For a meagre $s$ take $U = \emptyset$: then $s \mathbin{\triangle} \emptyset = s$ is meagre.

(2) Let $s \mathbin{\triangle} U$ be meagre, with $U$ open. Let $V = (\overline{U})^{c}$, an open set. For each two sets $a^{c} \mathbin{\triangle} b^{c} = a \mathbin{\triangle} b$, so $s^{c} \mathbin{\triangle} V = s \mathbin{\triangle} \overline{U}$. A point where $s$ and $\overline{U}$ do not agree is a point where $s$ and $U$ do not agree, or a point where $U$ and $\overline{U}$ do not agree. So
$$s \mathbin{\triangle} \overline{U} \subseteq (s \mathbin{\triangle} U) \cup (\overline{U} \setminus U).$$
The first set on the right is meagre. The second set is nowhere dense by the lemma, so it is meagre. A union of two meagre sets is meagre, and a subset of a meagre set is meagre. So $s^{c} \mathbin{\triangle} V$ is meagre, and $s^{c} \in \mathcal{B}$.

(3) For each $n$ let $U_n$ be open with $s_n \mathbin{\triangle} U_n$ meagre, and let $U = \bigcup_n U_n$, an open set. Let $x \in \bigcup_n s_n$ with $x \notin U$. Then $x \in s_n$ for some $n$ and $x \notin U_n$, so $x \in s_n \mathbin{\triangle} U_n$. In the same way a point of $U$ that is not in $\bigcup_n s_n$ is in some $U_n$ and not in $s_n$. So
$$\Big(\bigcup_n s_n\Big) \mathbin{\triangle} U \subseteq \bigcup_n \left(s_n \mathbin{\triangle} U_n\right).$$
The right side is a countable union of meagre sets, so it is meagre, and the left side is meagre.

The Borel sets are the sets of the smallest $\sigma$-algebra that contains the open sets. By (1), (2) and (3), $\mathcal{B}$ is such a $\sigma$-algebra, so it contains each Borel set. For the last claim, suppose first that $s \in \mathcal{B}$, with $U$ open. An open set is a Borel set, so $s$ agrees with the Borel set $U$ on the residual set $(s \mathbin{\triangle} U)^{c}$. Conversely, suppose that $s \mathbin{\triangle} t$ is meagre for a Borel set $t$. Then $t \in \mathcal{B}$, so $t \mathbin{\triangle} U$ is meagre for an open $U$. Since $s \mathbin{\triangle} U \subseteq (s \mathbin{\triangle} t) \cup (t \mathbin{\triangle} U)$, the set $s \mathbin{\triangle} U$ is meagre, and $s \in \mathcal{B}$. $\square$

In Mathlib the three parts are `IsOpen.baireMeasurableSet` with `IsMeagre.baireMeasurableSet`, then `BaireMeasurableSet.compl` and `BaireMeasurableSet.iUnion`. The step from Borel sets to open sets is `MeasurableSet.residualEq_isOpen`, which uses induction on the Borel $\sigma$-algebra in the same way as the proof above. Its step for complements uses `closure_residualEq`: for a locally closed set $s$, the sets $\overline{s}$ and $s$ agree on a residual set.

#### Preimages under continuous open maps

**Proposition (Preimages).** Let $f : X \to Y$ be continuous and open. If $s \subseteq Y$ has the property of Baire, then $f^{-1}(s)$ has the property of Baire.

*Proof.* First let $D \subseteq Y$ be a dense open set. Then $f^{-1}(D)$ is open, since $f$ is continuous. It is dense: let $V \subseteq X$ be a nonempty open set. Then $f(V)$ is a nonempty open set, since $f$ is open, so it meets the dense set $D$, and $V$ meets $f^{-1}(D)$. Now let $M \subseteq Y$ be meagre. Then $M^{c}$ contains $\bigcap_n D_n$ for dense open sets $D_n$, so $f^{-1}(M)^{c} = f^{-1}(M^{c})$ contains $\bigcap_n f^{-1}(D_n)$, a countable intersection of dense open sets. So $f^{-1}(M)$ is meagre.

Let $s \mathbin{\triangle} U$ be meagre, with $U$ open. The preimage keeps set operations, so $f^{-1}(s) \mathbin{\triangle} f^{-1}(U) = f^{-1}(s \mathbin{\triangle} U)$, and this set is meagre by the first part. The set $f^{-1}(U)$ is open. $\square$

In Mathlib the first part is `tendsto_residual_of_isOpenMap` and `IsMeagre.preimage_of_isOpenMap`, and the proposition is `BaireMeasurableSet.preimage`. A projection $X \times Y \to X$ is continuous and open, so the proposition applies to it.

### Examples

**Example (The Cantor set).** The Cantor set $C \subseteq [0, 1]$ is closed and contains no interval, so its interior is empty and it is nowhere dense. So $C$ is meagre, and it has the property of Baire with $U = \emptyset$. The Cantor set is uncountable, so a meagre set can be uncountable.

**Example (Meagre and null are different).** Let $q_1, q_2, \ldots$ be the rational numbers, and for $n \ge 1$ let $D_n = \bigcup_k (q_k - 2^{-k-n}, q_k + 2^{-k-n})$. Each $D_n$ is open and contains $\mathbb{Q}$, so it is dense, and its length is at most $\sum_k 2^{1-k-n} = 2^{1-n}$. The set $G = \bigcap_n D_n$ is residual, so its complement is meagre. But $G$ has measure zero, since its measure is at most $2^{1-n}$ for each $n$. So $\mathbb{R}$ is the union of a meagre set $G^{c}$ and a set $G$ of measure zero. The two notions of a small set are different, although each one gives a $\sigma$-algebra of sets that are almost equal to simple sets.

**Example (A set without the property of Baire).** The construction needs the axiom of choice. A Bernstein set is a set $B \subseteq \mathbb{R}$ such that both $B$ and $B^{c}$ meet each uncountable closed subset of $\mathbb{R}$. A transfinite construction gives such a set, because there are $2^{\aleph_0}$ uncountable closed sets and each one has $2^{\aleph_0}$ points. The proof that $B$ does not have the property of Baire uses one more fact from descriptive set theory: each set that contains a dense $G_\delta$ subset of a nonempty open interval contains an uncountable closed set. Suppose that $B \mathbin{\triangle} U$ is meagre for an open $U$. If $U$ is empty, then $B$ is meagre, so $B^{c}$ contains a dense $G_\delta$ set, which contains an uncountable closed set that $B$ does not meet. If $U$ is not empty, it contains an open interval $I$. The set $I \setminus B$ is a subset of $B \mathbin{\triangle} U$, so it is meagre, and $I \cap B$ contains a dense $G_\delta$ subset of $I$. So $I \cap B$ contains an uncountable closed set, and $B^{c}$ does not meet it. Each case is a contradiction.

**Example (Mathlib on $\mathbb{R}$).** The real line has a Borel `MeasurableSpace` structure, so `MeasurableSet.baireMeasurableSet` applies: each Borel subset of `ℝ` is Baire measurable. For a set that is not Borel, such as a meagre set that is not Borel, the theorem `IsMeagre.baireMeasurableSet` gives the property.

### The library around it

- `BaireMeasurableSet`: the definition of this section, by a Borel set.
- `BaireMeasurableSet.iff_residualEq_isOpen` and `BaireMeasurableSet.residualEq_isOpen`: the form with an open set. The relation between $s$ and $u$ is `Filter.EventuallyEq (residual α) s u`, with a scoped notation in the namespace `Topology`.
- `IsOpen.baireMeasurableSet`, `IsMeagre.baireMeasurableSet`, `MeasurableSet.baireMeasurableSet` and `BaireMeasurableSet.of_mem_residual`: the sets that have the property.
- `BaireMeasurableSet.compl`, `BaireMeasurableSet.iUnion`, `BaireMeasurableSet.iInter`, `BaireMeasurableSet.union`, `BaireMeasurableSet.inter` and `BaireMeasurableSet.diff`: the $\sigma$-algebra laws.
- `BaireMeasurableSet.congr`: a set that agrees on a residual set with a Baire measurable set is Baire measurable.
- `BaireMeasurableSet.preimage`: preimages under continuous open maps.
- `coborder_mem_residual` and `closure_residualEq`: a locally closed set agrees with its closure on a residual set.
- `isClosed_isNowhereDense_iff_compl`, `IsClosed.isNowhereDense_iff`, `IsNowhereDense.closure` and `IsNowhereDense.isMeagre`: nowhere dense sets.
- `isMeagre_iff_countable_union_isNowhereDense`, `IsMeagre.mono`, `IsMeagre.union`, `IsMeagre.inter` and `isMeagre_iUnion`: meagre sets.
- `residual_of_dense_open` and `residual_of_dense_Gδ`: dense open sets and dense $G_\delta$ sets are residual.

Section 2 gives the Baire category theorem, which says that in a Baire space a residual set is dense.

### Exercises

1. (A) Show that each finite subset of $\mathbb{R}$ is nowhere dense, and that each countable subset of $\mathbb{R}$ is meagre.
2. (A) Show that the boundary $\overline{s} \setminus \operatorname{int} s$ of each set $s$ is closed. Show that the boundary of an open set or of a closed set is nowhere dense. Find a set $s \subseteq \mathbb{R}$ whose boundary is $\mathbb{R}$.
3. (A) Show that $(a^{c}) \mathbin{\triangle} (b^{c}) = a \mathbin{\triangle} b$ and $a \mathbin{\triangle} c \subseteq (a \mathbin{\triangle} b) \cup (b \mathbin{\triangle} c)$ for each three sets.
4. (B) Show that an $F_\sigma$ set has the property of Baire with the example on closed sets and part (3) of the theorem, without the Borel sets. Then do the same for a $G_\delta$ set with part (2).
5. (B) Show that each set with the property of Baire is of the form $G \cup M$, with $G$ a $G_\delta$ set and $M$ meagre.
6. (B) Let $X$ be a Baire space. Show that the open set $U$ in the definition is unique up to a meagre set, and that $U$ can be taken regular open: $U = \operatorname{int} \overline{U}$. Show that then $U$ is unique.
7. (B) Show that a set $s$ with the property of Baire is meagre or there is a nonempty open set $V$ such that $V \setminus s$ is meagre.
8. (C) Let $s \subseteq \mathbb{R}$ have the property of Baire, and suppose that $s + q = s$ for each $q \in \mathbb{Q}$. Show that $s$ is meagre or $s^{c}$ is meagre. Use Exercise 7 and the translates $V + q$ of an open interval $V$.

### Notes and history

The property of Baire is the topological counterpart of Lebesgue measurability: the meagre sets take the place of the sets of measure zero, and the open sets take the place of the measurable sets of a simple kind. Oxtoby's book *Measure and Category* compares the two theories in detail.

A set with the property of Baire is a Borel set up to a meagre set. In a Polish space each analytic set has the property of Baire, so the property reaches far past the Borel sets. Chapter 9 treats Polish spaces.

Mathlib takes the Borel form as the definition, because then the $\sigma$-algebra laws come from the general construction `eventuallyMeasurableSpace`, which also gives the sets that are measurable up to a null set of a measure.

### Reference

<?reference?>
