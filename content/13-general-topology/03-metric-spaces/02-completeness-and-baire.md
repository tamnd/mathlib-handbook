---
title: Complete metric spaces and the Baire category theorem
kind: theory
modules:
  - Mathlib.Topology.MetricSpace.Cauchy
  - Mathlib.Topology.Baire.Lemmas
  - Mathlib.Topology.Baire.CompleteMetrizable
  - Mathlib.Topology.Baire.LocallyCompactRegular
  - Mathlib.Topology.Baire.BaireMeasurable
  - Mathlib.Topology.GDelta.Basic
  - Mathlib.Topology.GDelta.MetrizableSpace
explains:
  E3: [BaireSpace, IsGδ, IsNowhereDense, IsMeagre, Metric.complete_of_cauchySeq_tendsto, BaireSpace.of_completelyPseudoMetrizable, BaireSpace.of_t2Space_locallyCompactSpace]
  E2: [Metric.cauchySeq_iff, Metric.cauchySeq_iff', Metric.complete_of_convergent_controlled_sequences, BaireSpace.baire_property, PseudoMetricSpace.toIsCompletelyPseudoMetrizableSpace, dense_iInter_of_isOpen_nat, dense_iInter_of_isOpen, dense_sInter_of_isOpen, nonempty_interior_of_iUnion_of_closed, dense_iUnion_interior_of_closed, Dense.inter_of_Gδ, isGδ_iff_eq_iInter_nat, residual]
  E1: auto
lower:
  residual: "the filter that Mathlib uses to define meagre sets; the section states the definition and its use, and Section 8 proves the link with nowhere dense sets"
families: []
requires: [V02, V03, V13.C01, V13.C02]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Complete metric spaces and the Baire category theorem

### Overview

A Cauchy sequence is a sequence whose terms come close to each other. In $\mathbb{R}$ each Cauchy sequence converges; in $\mathbb{Q}$ some do not. A metric space is complete if each Cauchy sequence converges. Completeness is a property of the metric, not of the topology alone, and Chapter 7 puts it in its natural frame, the uniform spaces.

The Baire category theorem is the first deep consequence of completeness. It says that in a complete metric space a countable intersection of dense open sets is dense. Equivalently, the space is not a countable union of closed sets with empty interior. A second form of the theorem holds for locally compact Hausdorff spaces, with compact sets in place of balls. The theorem gives existence proofs without a construction: a property that holds on a countable intersection of dense open sets holds at some point, and in fact on a dense set of points.

### Definitions

**Definition (Cauchy sequence, complete metric space).** A sequence $(x_n)$ in a pseudometric space is Cauchy if for each $\varepsilon > 0$ there is an $N$ with $d(x_m, x_n) < \varepsilon$ for all $m, n \ge N$. The space is complete if each Cauchy sequence converges.

::: mathlib
`Metric.cauchySeq_iff` · `Mathlib.Topology.MetricSpace.Cauchy`

In Mathlib, `CauchySeq u` is defined for a uniform space as `Cauchy (map u atTop)`, a filter statement of Chapter 7. This lemma is the $\varepsilon$-$N$ form in a pseudometric space. The variant `Metric.cauchySeq_iff'` compares each term with the term of index `N`: `dist (u n) (u N) < ε` for `n ≥ N`.

<?decl Metric.cauchySeq_iff?>
:::

::: mathlib
`Metric.cauchySeq_iff'` · `Mathlib.Topology.MetricSpace.Cauchy`

The form of the Cauchy condition with a base term.

<?decl Metric.cauchySeq_iff'?>
:::

::: mathlib
`Metric.complete_of_convergent_controlled_sequences` · `Mathlib.Topology.MetricSpace.Cauchy`

A sharper criterion: it suffices that each sequence with `dist (u n) (u m) < B N` for `m, n ≥ N` converges, for one fixed positive sequence `B`. A proof of completeness often takes `B N = 2⁻¹ ^ N`.

<?decl Metric.complete_of_convergent_controlled_sequences?>
:::

**Definition (Nowhere dense, meagre, $G_\delta$).** Let $X$ be a topological space. A set $A$ is nowhere dense if its closure has empty interior. It is meagre, or of first category, if it is a countable union of nowhere dense sets. A set is a $G_\delta$ set if it is a countable intersection of open sets. A set is residual, or comeagre, if it contains a countable intersection of dense open sets.

::: mathlib
`IsNowhereDense` · `Mathlib.Topology.GDelta.Basic`

`IsNowhereDense s` is `interior (closure s) = ∅`.

<?decl IsNowhereDense?>
:::

::: mathlib
`IsMeagre` · `Mathlib.Topology.GDelta.Basic`

`IsMeagre s` is defined as `sᶜ ∈ residual X`: the complement of a meagre set is residual. The definition uses the filter `residual X`, so the countable union property follows from the filter axioms and countable intersections.

<?decl IsMeagre?>
:::

::: mathlib
`residual` · `Mathlib.Topology.GDelta.Basic`

The filter of residual sets. It is generated, with countable intersections, by the dense open sets, so it is closed under countable intersections by construction. In a Baire space each residual set is dense.

<?decl residual?>
:::

::: mathlib
`IsGδ` · `Mathlib.Topology.GDelta.Basic`

`IsGδ s` says that `s` is the intersection of a countable family of open sets. The lemma `isGδ_iff_eq_iInter_nat` gives the form with a sequence of open sets.

<?decl IsGδ?>
:::

::: mathlib
`isGδ_iff_eq_iInter_nat` · `Mathlib.Topology.GDelta.Basic`

A $G_\delta$ set is an intersection of a sequence of open sets.

<?decl isGδ_iff_eq_iInter_nat?>
:::

**Definition (Baire space).** A topological space $X$ is a Baire space if for each sequence $(U_n)$ of dense open subsets of $X$, the intersection $\bigcap_n U_n$ is dense.

::: mathlib
`BaireSpace` · `Mathlib.Topology.Defs.Basic`

A class with one field, `baire_property`, the definition of the text. The lemmas in `Mathlib.Topology.Baire.Lemmas` derive the other forms.

<?decl BaireSpace?>
:::

::: mathlib
`BaireSpace.baire_property` · `Mathlib.Topology.Defs.Basic`

The defining property, for a sequence of dense open sets.

<?decl BaireSpace.baire_property?>
:::

### Theorems and proofs

**Theorem (Completeness by sequences).** Let $X$ be a pseudometric space in which each Cauchy sequence converges. Then each Cauchy filter on $X$ converges. Here a filter $F$ on $X$ is Cauchy if it is proper and for each $\varepsilon > 0$ there is an $A \in F$ with $d(x, y) < \varepsilon$ for all $x, y \in A$ (Chapter 7, Section 1).

The idea: a Cauchy filter has members of smaller and smaller diameter, and a point chosen in each of them gives a Cauchy sequence. Its limit is a limit of the filter.

*Proof.* Let $F$ be a Cauchy filter. For each $n$, choose $A_n \in F$ with $d(x, y) < 2^{-n}$ for all $x, y \in A_n$. Let $B_n = A_0 \cap \dots \cap A_n$. Then $B_n \in F$, the sets $B_n$ decrease, and $B_n \ne \emptyset$ since $F$ is proper. Choose $x_n \in B_n$.

The sequence $(x_n)$ is Cauchy. For $m \ge n$, both $x_m$ and $x_n$ are in $B_n \subseteq A_n$, so $d(x_m, x_n) < 2^{-n}$. Given $\varepsilon > 0$, choose $N$ with $2^{-N} < \varepsilon$. For $m, n \ge N$, $d(x_m, x_n) < 2^{-\min(m, n)} \le 2^{-N} < \varepsilon$. By hypothesis, $x_n \to x$ for some $x \in X$.

The filter $F$ tends to $x$. Let $\varepsilon > 0$, and choose $n$ with $2^{-n} < \varepsilon / 2$. Let $y \in B_n$. For each $m \ge n$, $y$ and $x_m$ are in $A_n$, so $d(y, x) \le d(y, x_m) + d(x_m, x) < 2^{-n} + d(x_m, x)$. As $m \to \infty$, $d(x_m, x) \to 0$, so $d(y, x) \le 2^{-n} < \varepsilon$. So $B_n \subseteq B(x, \varepsilon)$, and $B(x, \varepsilon) \in F$. The balls form a basis of $\mathcal{N}(x)$, so $F \le \mathcal{N}(x)$. $\square$

The converse holds as well: for a Cauchy sequence $(x_n)$, the image filter of $\mathrm{atTop}$ is a Cauchy filter, and a limit of this filter is a limit of the sequence. So the definition of completeness of the text, by sequences, agrees with the definition of Chapter 7, by filters. The proof uses the countable basis $(U_{2^{-n}})$ of the uniform structure. In a general uniform space, sequences are not enough.

::: mathlib
`Metric.complete_of_cauchySeq_tendsto` · `Mathlib.Topology.MetricSpace.Cauchy`

The theorem: `(∀ u : ℕ → α, CauchySeq u → ∃ a, Tendsto u atTop (𝓝 a)) → CompleteSpace α`. The class `CompleteSpace` is defined with Cauchy filters (Chapter 7). So this lemma proves an instance from the sequential definition of the text.

<?decl Metric.complete_of_cauchySeq_tendsto?>
:::

**Theorem (Baire category theorem).** A complete pseudometric space is a Baire space. More generally, a topological space is a Baire space if its topology is the topology of some complete pseudometric.

*Proof.* Let $(U_n)$ be dense open sets in the complete space $X$. A set is dense if it meets each nonempty open set (Chapter 1). So let $W$ be a nonempty open set. The task is to find a point of $W \cap \bigcap_n U_n$.

Step 1. Since $U_0$ is dense and open, $W \cap U_0$ is nonempty and open. Choose $x_0$ in it and $0 < r_0 < 1$ with $\bar B(x_0, r_0) \subseteq W \cap U_0$. This is possible: some ball $B(x_0, s)$ lies in $W \cap U_0$, and $r_0 = \min(s/2, 1/2)$ works.

Step 2. Assume $x_n$ and $r_n > 0$ are chosen. The set $B(x_n, r_n) \cap U_{n+1}$ is nonempty and open, since $U_{n+1}$ is dense and open. As in step 1, choose $x_{n+1}$ in it and $0 < r_{n+1} < r_n / 2$ with $\bar B(x_{n+1}, r_{n+1}) \subseteq B(x_n, r_n) \cap U_{n+1}$.

The balls are nested: $\bar B(x_m, r_m) \subseteq \bar B(x_n, r_n)$ for $m \ge n$. Also $r_n < 2^{-n}$.

Step 3. The sequence $(x_n)$ is Cauchy. For $m \ge n$, $x_m \in \bar B(x_n, r_n)$, so $d(x_m, x_n) \le r_n < 2^{-n}$. Given $\varepsilon > 0$, choose $N$ with $2^{-N} < \varepsilon / 2$. For $m, n \ge N$, $d(x_m, x_n) \le d(x_m, x_N) + d(x_N, x_n) < \varepsilon$.

Step 4. By completeness, $x_n \to x$ for some $x$. Fix $n$. For $m \ge n$, $x_m$ lies in the closed set $\bar B(x_n, r_n)$, so the limit $x$ lies in it too. So $x \in \bar B(x_n, r_n) \subseteq U_n$ for each $n$, and $x \in \bar B(x_0, r_0) \subseteq W$. The general form follows, since the definition of a Baire space uses only the open sets. $\square$

::: mathlib
`BaireSpace.of_completelyPseudoMetrizable` · `Mathlib.Topology.Baire.CompleteMetrizable`

The theorem, as an instance for each completely pseudometrizable space. A complete pseudometric space is one by the instance `PseudoMetricSpace.toIsCompletelyPseudoMetrizableSpace`, so `ℝ` is a Baire space by instance search.

<?decl BaireSpace.of_completelyPseudoMetrizable?>
:::

::: mathlib
`PseudoMetricSpace.toIsCompletelyPseudoMetrizableSpace` · `Mathlib.Topology.Metrizable.CompletelyMetrizable`

A complete pseudometric space is completely pseudometrizable.

<?decl PseudoMetricSpace.toIsCompletelyPseudoMetrizableSpace?>
:::

**Theorem (Baire category theorem for locally compact spaces).** Let $X$ be a locally compact Hausdorff space: each neighbourhood of each point contains a compact neighbourhood of the point (Chapter 5, Section 4). Then $X$ is a Baire space.

The proof follows the proof for complete spaces. The nested closed balls become nested compact sets, and the Cantor intersection theorem replaces completeness.

*Proof.* Let $(U_n)$ be dense open sets and let $W$ be a nonempty open set. The task is to find a point of $W \cap \bigcap_n U_n$.

Step 1. The set $W \cap U_0$ is nonempty and open, since $U_0$ is dense and open. Choose a point $x_0$ in it. The set $W \cap U_0$ is a neighbourhood of $x_0$, so it contains a compact neighbourhood $K_0$ of $x_0$. Let $V_0$ be the interior of $K_0$. It contains $x_0$, so it is nonempty.

Step 2. Assume that $K_n$ is compact with nonempty interior $V_n$. The set $V_n \cap U_{n+1}$ is nonempty and open, since $U_{n+1}$ is dense and open. As in step 1, choose $x_{n+1}$ in it and a compact neighbourhood $K_{n+1} \subseteq V_n \cap U_{n+1}$ of $x_{n+1}$, with nonempty interior $V_{n+1} \ni x_{n+1}$.

Step 3. The sets $K_n$ are nonempty and compact, and $K_{n+1} \subseteq V_n \subseteq K_n$. In a Hausdorff space each compact set is closed (Chapter 5, Section 1). So the Cantor intersection theorem (Chapter 5, Section 1) gives a point $x \in \bigcap_n K_n$. Then $x \in K_0 \subseteq W$, $x \in K_0 \subseteq U_0$, and $x \in K_{n+1} \subseteq U_{n+1}$ for each $n$. So $x \in W \cap \bigcap_n U_n$. $\square$

The Hausdorff hypothesis is used only to make the compact sets $K_n$ closed. Mathlib proves the theorem under the weaker separation axiom $R_1$ of Chapter 4.

::: mathlib
`BaireSpace.of_t2Space_locallyCompactSpace` · `Mathlib.Topology.Baire.LocallyCompactRegular`

The theorem, as an instance with `[R1Space X] [LocallyCompactSpace X]`. Each Hausdorff space is an `R1Space`, so the theorem of the text is a special case. The name keeps the older Hausdorff form.

<?decl BaireSpace.of_t2Space_locallyCompactSpace?>
:::

**Corollary (Forms of the Baire property).** Let $X$ be a nonempty Baire space.

1. If $X = \bigcup_n F_n$ with each $F_n$ closed, then some $F_n$ has nonempty interior.
2. $X$ is not meagre in itself.
3. The intersection of two dense $G_\delta$ sets is a dense $G_\delta$ set.

*Proof.* (1) Suppose that each $F_n$ has empty interior. Then $U_n = X \setminus F_n$ is open and dense: an open set that misses $U_n$ lies in $F_n$, so it is empty. By the Baire property $\bigcap_n U_n$ is dense, so nonempty since $X$ is nonempty. But $\bigcap_n U_n = X \setminus \bigcup_n F_n = \emptyset$, a contradiction.

(2) If $X = \bigcup_n A_n$ with $A_n$ nowhere dense, then $X = \bigcup_n \overline{A_n}$ with closed sets of empty interior, against 1.

(3) Let $S = \bigcap_n U_n$ and $T = \bigcap_n V_n$ be dense with $U_n$ and $V_n$ open. Then each $U_n \supseteq S$ and $V_n \supseteq T$ is dense. So $S \cap T$ is the countable intersection of the dense open sets $U_n$ and $V_n$, which is dense by the Baire property. $\square$

::: mathlib
`nonempty_interior_of_iUnion_of_closed` · `Mathlib.Topology.Baire.Lemmas`

Part 1 of the corollary, for any countable index type.

<?decl nonempty_interior_of_iUnion_of_closed?>
:::

::: mathlib
`dense_iUnion_interior_of_closed` · `Mathlib.Topology.Baire.Lemmas`

A stronger form of part 1: if a countable family of closed sets covers `X`, then the union of their interiors is dense.

<?decl dense_iUnion_interior_of_closed?>
:::

::: mathlib
`Dense.inter_of_Gδ` · `Mathlib.Topology.Baire.Lemmas`

Part 3 of the corollary.

<?decl Dense.inter_of_Gδ?>
:::

::: mathlib
`dense_iInter_of_isOpen_nat` · `Mathlib.Topology.Baire.Lemmas`

The Baire property for a sequence. The variants `dense_iInter_of_isOpen` for a countable index type and `dense_sInter_of_isOpen` for a countable set of sets have the same content.

<?decl dense_iInter_of_isOpen_nat?>
:::

::: mathlib
`dense_iInter_of_isOpen` · `Mathlib.Topology.Baire.Lemmas`

The Baire property for a countable index type.

<?decl dense_iInter_of_isOpen?>
:::

::: mathlib
`dense_sInter_of_isOpen` · `Mathlib.Topology.Baire.Lemmas`

The Baire property for a countable set of open sets.

<?decl dense_sInter_of_isOpen?>
:::

### Examples

**Example ($\mathbb{R}$ is uncountable).** The space $\mathbb{R}$ is complete and nonempty, so it is a Baire space. If $\mathbb{R} = \{q_0, q_1, \dots\}$ were countable, then $\mathbb{R} = \bigcup_n \{q_n\}$ with closed sets of empty interior, against part 1 of the corollary. The same argument shows that a nonempty complete metric space without isolated points is uncountable.

**Counterexample ($\mathbb{Q}$ is not a Baire space).** The space $\mathbb{Q}$ is countable, and $\mathbb{Q} = \bigcup_{q \in \mathbb{Q}} \{q\}$. Each $\{q\}$ is closed in $\mathbb{Q}$ and has empty interior, since each interval around $q$ contains other rationals. By part 1 of the corollary, $\mathbb{Q}$ is not a Baire space. By the theorem, $\mathbb{Q}$ with the usual metric is not complete. Chapter 7 gives a direct proof.

**Example ($\mathbb{Q}$ is not a $G_\delta$ set in $\mathbb{R}$).** Suppose $\mathbb{Q} = \bigcap_n U_n$ with $U_n$ open in $\mathbb{R}$. Each $U_n$ contains $\mathbb{Q}$ and is dense. For each $q \in \mathbb{Q}$, the set $\mathbb{R} \setminus \{q\}$ is dense and open. The countable family of the $U_n$ and the $\mathbb{R} \setminus \{q\}$ has an intersection that is dense by Baire, but this intersection is $\mathbb{Q} \setminus \mathbb{Q} = \emptyset$. So $\mathbb{Q}$ is not a $G_\delta$ set, and the irrationals are not a countable union of closed sets.

**Example (Continuity points).** For each $f : \mathbb{R} \to \mathbb{R}$, the set of points of continuity of $f$ is a $G_\delta$ set: it is $\bigcap_n \{x : \text{the oscillation of } f \text{ at } x \text{ is} < 1/n\}$, and each of these sets is open. By the last example, no $f$ is continuous exactly at the rationals. The function of Thomae, $f(p/q) = 1/q$ in lowest terms and $f = 0$ on the irrationals, is continuous exactly at the irrationals.

**Example (The discrete metric is complete).** Let $X$ carry the discrete metric of Section 1. A Cauchy sequence $(x_n)$ has an $N$ with $d(x_m, x_n) < 1$ for $m, n \ge N$, so $x_n = x_N$ for $n \ge N$. It converges to $x_N$. By the theorem on completeness by sequences, each Cauchy filter on $X$ converges, so $X$ is complete in the sense of Chapter 7. The same argument applies to $\mathbb{Z}$ with $d(m, n) = |m - n|$.

**Counterexample (An incomplete space).** In $(0, 1]$ with $d(x, y) = |x - y|$, the sequence $1/(n+1)$ is Cauchy, since $|1/(m+1) - 1/(n+1)| < 1/(N+1)$ for $m, n \ge N$. It has no limit in $(0, 1]$: its limit in $\mathbb{R}$ is $0$, and limits in $\mathbb{R}$ are unique. The filter generated by the sets $(0, 1/(n+1)]$ is a Cauchy filter with no limit in $(0, 1]$.

**Example (An open interval is a Baire space).** The interval $(0, 1)$ with $d(x, y) = |x - y|$ is not complete, by the same sequence $1/(n+2)$. But the map $h(x) = \tan(\pi x - \pi/2)$ is a homeomorphism of $(0, 1)$ onto $\mathbb{R}$. The metric $d'(x, y) = |h(x) - h(y)|$ gives the topology of $(0, 1)$ and is complete, since $h$ carries its Cauchy sequences to Cauchy sequences of $\mathbb{R}$. So $(0, 1)$ is completely metrizable, and it is a Baire space by the Baire category theorem. The property of being a Baire space depends only on the topology.

**Example (Locally compact Baire spaces).** The space $\mathbb{R}^n$ is locally compact and Hausdorff: the closed balls of the max distance are products of closed intervals, so they are compact by the Tychonoff theorem (Chapter 5, Section 2). So $\mathbb{R}^n$ is a Baire space by the theorem for locally compact spaces, without the use of completeness. Each open subset of $\mathbb{R}^n$, such as $\mathbb{R}^2 \setminus \{0\}$, is locally compact and Hausdorff as well, so it is a Baire space.

### The library around it

The class `BaireSpace` is in `Mathlib.Topology.Defs.Basic`. Its consequences are in `Mathlib.Topology.Baire.Lemmas`, and the two instances are in `Mathlib.Topology.Baire.CompleteMetrizable` and `Mathlib.Topology.Baire.LocallyCompactRegular`. The notions $G_\delta$, nowhere dense and meagre are in `Mathlib.Topology.GDelta.Basic`, with the metrizable facts, such as the $G_\delta$ property of the set of continuity points `IsGδ.setOfPred_continuousAt`, in `Mathlib.Topology.GDelta.MetrizableSpace`.

Mathlib states the Baire theorem for `IsCompletelyPseudoMetrizableSpace`, a property of a topology: it has some complete compatible pseudometric. This makes the theorem apply to open subsets of complete spaces, which are completely metrizable for another metric. The open interval $(0, 1)$ is not complete for the metric of $\mathbb{R}$, but it is homeomorphic to $\mathbb{R}$, so it is a Baire space.

The module `Mathlib.Topology.Baire.BaireMeasurable` defines `BaireMeasurableSet s`: the set $s$ differs from an open set by a meagre set. Section 8 proves that these sets form a $\sigma$-algebra. The criterion is `BaireMeasurableSet.iff_residualEq_isOpen`: $s$ and some open set $u$ agree on a residual set. The relation has the scoped notation $s =^{b} u$. Open sets, meagre sets and Borel sets are Baire measurable (`IsOpen.baireMeasurableSet`, `IsMeagre.baireMeasurableSet`, `MeasurableSet.baireMeasurableSet`), and the Baire measurable sets are closed under complements and countable unions and intersections (`BaireMeasurableSet.compl`, `BaireMeasurableSet.iUnion`, `BaireMeasurableSet.iInter`). The preimage under a continuous open map keeps the property, by `BaireMeasurableSet.preimage`. The module `Mathlib.Topology.Baire.LocallyCompactRegular` also gives `IsGδ.baireSpace_of_t2Space_locallyCompactSpace`: a $G_\delta$ subset of a locally compact $R_1$ space is a Baire space.

The reference table at the end of the section lists the declarations of the modules.

### Exercises

1. (A) Show that a convergent sequence is Cauchy, and that a Cauchy sequence is bounded.
2. (A) Show that a Cauchy sequence with a convergent subsequence converges.
3. (A) Show that a closed subset of a complete metric space is complete, and that a complete subset of a metric space is closed.
4. (B) Show that the discrete metric space is complete, and that $\mathbb{N}$ with $d(m, n) = |1/m - 1/n|$, $m, n \ge 1$, is not complete, although it has the discrete topology.
5. (B) Show that a nonempty open subset of a Baire space is a Baire space.
6. (B) Show that a set is nowhere dense if and only if its complement contains a dense open set.
7. (C) Let $X$ be a complete metric space and $(f_n)$ continuous maps $X \to \mathbb{R}$ with $\sup_n |f_n(x)| < \infty$ for each $x$. Show that there is a nonempty open set on which the $f_n$ are uniformly bounded. Hint: apply part 1 of the corollary to $F_k = \{x : |f_n(x)| \le k \text{ for all } n\}$.
8. (A) Use the theorem on completeness by sequences to show that $[0, 1]$ with $d(x, y) = |x - y|$ is complete, given that $\mathbb{R}$ is complete.
9. (B) Show that $\mathbb{Q}$ is not locally compact. (Hint: use the Baire category theorem for locally compact spaces and the counterexample on $\mathbb{Q}$.)
10. (B) Show that the irrational numbers $\mathbb{R} \setminus \mathbb{Q}$, with the subspace topology, form a Baire space. (Hint: show that a dense $G_\delta$ subset of a Baire space is a Baire space.)

### Notes and history

The theorem is due to Baire, in his thesis of 1899, for $\mathbb{R}^n$. Osgood had proved the case of $\mathbb{R}$ in 1897. The general form for complete metric spaces is due to Hausdorff (1914), and the name "category" is Baire's: a meagre set is of the first category, and a set that is not meagre is of the second category. Exercise 7 is the principle of uniform boundedness in its most general form; the Banach-Steinhaus theorem of functional analysis is its linear case.

### Reference

<?reference?>
