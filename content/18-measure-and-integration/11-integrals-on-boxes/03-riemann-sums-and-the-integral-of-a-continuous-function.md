---
title: Riemann sums and the integral of a continuous function
kind: theory
modules:
  - Mathlib.Analysis.BoxIntegral.Basic
  - Mathlib.Analysis.BoxIntegral.Box.Basic
explains:
  E3: [BoxIntegral.integralSum]
  E2: [BoxIntegral.Box.Icc, BoxIntegral.Box.distortion]
  E1: auto
lower:
  BoxIntegral.Box.Icc: "the API of the structure BoxIntegral.Box: the closure of a box as an order embedding into sets"
  BoxIntegral.Box.distortion: "an auxiliary quantity of the structure BoxIntegral.Box that the filters of BoxIntegral.IntegrationParams use to bound the shape of the boxes"
families: []
requires: [V13, V18.C02, V18.C03, V18.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Riemann sums and the integral of a continuous function

### Overview

To estimate the area under the graph of $f(x) = x$ on $[0, 1]$, cut the interval into $n$ pieces of length $\frac{1}{n}$, pick a point in each piece, and add up the areas of the rectangles. With the right end points the sum is $\frac{n + 1}{2n}$, and with the left end points it is $\frac{n - 1}{2n}$. Both tend to $\frac{1}{2}$. A sum of this kind is a *Riemann sum*. The integrals of Riemann, of Henstock and Kurzweil and of McShane of this chapter are all limits of Riemann sums, along different filters on the partitions.

This section defines the Riemann sum over a tagged partition of a box in $\mathbb{R}^n$, proves its first properties, and proves the main estimate of the theory of Riemann: for a continuous function, two Riemann sums over fine partitions are close. The estimate gives the integrability of each continuous function on a closed box. Section 1 of this chapter defines boxes and partitions, and Section 2 defines the integrals.

### Definitions

A *box* in $\mathbb{R}^n$ is a set $I = \prod_{i = 1}^n (a_i, b_i]$ with $a_i < b_i$. Its closure is the closed box $[I] = \prod_i [a_i, b_i]$, and its volume is
$$|I| = \prod_{i = 1}^n (b_i - a_i).$$
The volume is the Lebesgue measure of $I$ (Chapter 3, Section 2). A *prepartition* of $I$ is a finite set of pairwise disjoint boxes contained in $I$. It is a *partition* if the union of its boxes is $I$. A *tagged prepartition* $\pi$ adds to each box $J$ of the prepartition a tag $t_J \in [I]$. It is *Henstock* if $t_J \in [J]$ for each $J$, and it is *subordinate* to a number $\delta > 0$ if $[J]$ lies in the closed ball of radius $\delta$ about $t_J$ for each $J$. These are the objects of Section 1 of this chapter.

**Definition (Closed box).** The *closed box* of a box $I = \prod_i (a_i, b_i]$ is $[I] = \prod_i [a_i, b_i]$, the closure of $I$.

The closed box is compact, and continuity hypotheses of the theory are on $[I]$. The map $I \mapsto [I]$ is injective and preserves the order in both directions: $I \le J$ if and only if $[I] \subseteq [J]$.

::: mathlib
`BoxIntegral.Box.Icc` · `Mathlib.Analysis.BoxIntegral.Box.Basic`

The closed box is an order embedding `BoxIntegral.Box ι ↪o Set (ι → ℝ)`, so it carries the proof that it preserves and reflects the order. The lemma `BoxIntegral.Box.Icc_def` says `Box.Icc I = Set.Icc I.lower I.upper`, the lemma `BoxIntegral.Box.isCompact_Icc` gives the compactness and `BoxIntegral.Box.le_iff_Icc` the order.

<?decl BoxIntegral.Box.Icc?>
:::

**Definition (Distortion).** The *distortion* of a box $I = \prod_i (a_i, b_i]$ is
$$\sigma(I) = \max_i \frac{\max_j (b_j - a_j)}{b_i - a_i},$$
the ratio of the longest edge to the shortest edge.

A cube has distortion $1$, and a thin box has a large distortion. Since the metric on $\mathbb{R}^n$ is the sup metric, the distance from $a$ to $b$ is the longest edge, so $d(a, b) \le \sigma(I) \, (b_i - a_i)$ for each $i$. The integral of Henstock and Kurzweil with a bound on the distortion of the boxes of a partition is the one that Section 2 of this chapter uses for the divergence theorem.

::: mathlib
`BoxIntegral.Box.distortion` · `Mathlib.Analysis.BoxIntegral.Box.Basic`

The definition is the supremum over `i` of `nnDist I.lower I.upper / nnDist (I.lower i) (I.upper i)`, a value in `NNReal`. The bound is `BoxIntegral.Box.dist_le_distortion_mul`, and `BoxIntegral.Prepartition.distortion` is the largest distortion of the boxes of a prepartition.

<?decl BoxIntegral.Box.distortion?>
:::

**Definition (Riemann sum).** Let $f : \mathbb{R}^n \to \mathbb{R}$ and let $\pi$ be a tagged prepartition of a box $I$. The *Riemann sum*, or *integral sum*, of $f$ over $\pi$ is
$$S(f, \pi) = \sum_{J \in \pi} |J| \, f(t_J).$$

The Riemann sum replaces $f$ on each box $J$ by its value at the tag. It is the integral of a step function, so it is the natural approximation of the integral of $f$. The first properties are these. Let $\pi$ be a tagged prepartition of $I$.

1. *Linearity.* $S(a f + b g, \pi) = a S(f, \pi) + b S(g, \pi)$. This is the linearity of a finite sum.
2. *Disjoint union.* If $\pi_1$ and $\pi_2$ are tagged prepartitions with disjoint unions, then $S(f, \pi_1 \cup \pi_2) = S(f, \pi_1) + S(f, \pi_2)$.
3. *Constants.* If $\pi$ is a partition of $I$ and $f = c$ is constant, then $S(c, \pi) = c \, |I|$. Indeed $\sum_{J \in \pi} |J| = |I|$, by the finite additivity of Lebesgue measure on the disjoint boxes $J$ with union $I$.
4. *Bound.* If $|f| \le C$ on $[I]$, then $|S(f, \pi)| \le C \sum_{J \in \pi} |J| \le C |I|$.

::: mathlib
`BoxIntegral.integralSum` · `Mathlib.Analysis.BoxIntegral.Basic`

The function `integralSum f vol π` is $\sum_{J \in \pi} \mathrm{vol}(J) (f(t_J))$ for a box additive map `vol : ι →ᵇᵃ (E →L[ℝ] F)` with values in continuous linear maps. For the volume of $\mathbb{R}^n$, `vol` is `BoxIntegral.BoxAdditiveMap.volume`, which sends $J$ to multiplication by $|J|$, and the sum is the Riemann sum above. The space $\mathbb{R}^n$ is the type `ι → ℝ` with `[Fintype ι]`.

<?decl BoxIntegral.integralSum?>
:::

The general form lets one definition cover a function with values in a normed space $E$ and a volume with values in $F$. Properties 1 and 2 are `BoxIntegral.integralSum_add`, `BoxIntegral.integralSum_smul` and `BoxIntegral.integralSum_disjUnion`, and property 3 rests on `BoxIntegral.BoxAdditiveMap.sum_partition_boxes`.

### Theorems and proofs

Two partitions of the same box have a common refinement: the boxes $J_1 \cap J_2$ with $J_1 \in \pi_1$, $J_2 \in \pi_2$ and $J_1 \cap J_2 \ne \emptyset$. The intersection of two boxes is a box or is empty. The first lemma rewrites a difference of Riemann sums as one sum over the common refinement.

**Lemma (Difference of two Riemann sums).** Let $\pi_1$ and $\pi_2$ be tagged partitions of $I$, with tags $t_{J_1}$ and $t_{J_2}$. Then
$$S(f, \pi_1) - S(f, \pi_2) = \sum_{J_1 \in \pi_1} \sum_{J_2 \in \pi_2} |J_1 \cap J_2| \big( f(t_{J_1}) - f(t_{J_2}) \big),$$
where $|J_1 \cap J_2| = 0$ when the intersection is empty.

*Proof.* Fix $J_1 \in \pi_1$. The sets $J_1 \cap J_2$, $J_2 \in \pi_2$, are pairwise disjoint and their union is $J_1$, because $\pi_2$ is a partition of $I \supseteq J_1$. Each nonempty one is a box. By the finite additivity of Lebesgue measure, $|J_1| = \sum_{J_2 \in \pi_2} |J_1 \cap J_2|$. So
$$S(f, \pi_1) = \sum_{J_1} |J_1| f(t_{J_1}) = \sum_{J_1} \sum_{J_2} |J_1 \cap J_2| f(t_{J_1}).$$
In the same way, $S(f, \pi_2) = \sum_{J_2} \sum_{J_1} |J_1 \cap J_2| f(t_{J_2})$. Subtract the two double sums. $\square$

::: mathlib
`BoxIntegral.integralSum_sub_partitions` · `Mathlib.Analysis.BoxIntegral.Basic`

Mathlib writes the common refinement as the infimum `π₁.toPrepartition ⊓ π₂.toPrepartition` of the two prepartitions. Each box of the infimum gets the tag from $\pi_1$ in one sum and the tag from $\pi_2$ in the other, through `BoxIntegral.TaggedPrepartition.infPrepartition`.

<?decl BoxIntegral.integralSum_sub_partitions?>
:::

**Theorem (Riemann sums of a continuous function).** Let $f$ be continuous on the closed box $[I]$, and let $\varepsilon > 0$. There is $\delta > 0$ such that for any two tagged partitions $\pi_1, \pi_2$ of $I$ that are subordinate to $\delta$,
$$|S(f, \pi_1) - S(f, \pi_2)| \le \varepsilon \, |I|.$$

*Proof.* The closed box $[I]$ is compact, so $f$ is uniformly continuous on $[I]$. This is the theorem of Heine on uniform continuity, a well known result of general topology (Volume 13). So there is $\delta > 0$ such that $|f(x) - f(y)| \le \varepsilon$ for all $x, y \in [I]$ with $|x - y| \le 2 \delta$.

Let $\pi_1, \pi_2$ be as in the statement, and let $J_1 \in \pi_1$, $J_2 \in \pi_2$ with $J_1 \cap J_2 \ne \emptyset$. Pick $x \in J_1 \cap J_2$. Since $\pi_1$ is subordinate to $\delta$, $x \in [J_1]$ lies within $\delta$ of $t_{J_1}$. In the same way $x$ lies within $\delta$ of $t_{J_2}$. So $|t_{J_1} - t_{J_2}| \le 2\delta$. The tags lie in $[I]$ by the definition of a tagged prepartition. Hence $|f(t_{J_1}) - f(t_{J_2})| \le \varepsilon$.

The lemma and the triangle inequality give
$$|S(f, \pi_1) - S(f, \pi_2)| \le \sum_{J_1} \sum_{J_2} |J_1 \cap J_2| \, \varepsilon = \varepsilon \sum_{J_1} |J_1| = \varepsilon |I|.$$
The terms with $J_1 \cap J_2 = \emptyset$ vanish, and the last two equalities are finite additivity. $\square$

The theorem is a Cauchy criterion. It gives the existence of the integral of Riemann.

**Corollary (Continuous functions are Riemann integrable).** Let $f$ be continuous on $[I]$. There is a number $y$ such that for each $\varepsilon > 0$ there is $\delta > 0$ with $|S(f, \pi) - y| \le \varepsilon$ for each tagged partition $\pi$ of $I$ subordinate to $\delta$.

*Proof.* For $k \ge 1$, let $\delta_k$ be the number of the theorem for $\varepsilon = \frac{1}{k}$, and choose the $\delta_k$ decreasing. Cut $I$ into a grid of congruent boxes of diameter at most $\delta_k$ and tag each box by its upper corner. This gives a tagged partition $\pi_k$ subordinate to $\delta_k$. For $j \ge k$, the partition $\pi_j$ is also subordinate to $\delta_k$, so $|S(f, \pi_j) - S(f, \pi_k)| \le |I| / k$. The numbers $S(f, \pi_k)$ form a Cauchy sequence, and they have a limit $y$. Letting $j \to \infty$ gives $|y - S(f, \pi_k)| \le |I| / k$. Now let $\pi$ be any tagged partition subordinate to $\delta_k$. Then
$$|S(f, \pi) - y| \le |S(f, \pi) - S(f, \pi_k)| + |S(f, \pi_k) - y| \le \frac{2 |I|}{k}.$$
Choose $k$ with $2 |I| / k \le \varepsilon$. $\square$

::: mathlib
`BoxIntegral.integrable_of_continuousOn` · `Mathlib.Analysis.BoxIntegral.Basic`

It proves `BoxIntegral.Integrable I l f μ.toBoxAdditive.toSMul` for a function continuous on `Box.Icc I`, for any integration parameters `l` and any locally finite measure `μ`. With `l = BoxIntegral.IntegrationParams.Riemann` this is the corollary. The filter of Riemann also asks the Henstock condition, which only removes partitions, so the corollary implies it. The statement holds for every `l`, so a continuous function is also integrable in the sense of Henstock and of McShane.

<?decl BoxIntegral.integrable_of_continuousOn?>
:::

### Examples

**Example (The identity on the unit interval).** Let $I = (0, 1]$ and $f(x) = x$. Let $\pi_n$ be the partition into the intervals $J_k = (\frac{k - 1}{n}, \frac{k}{n}]$, $k = 1, \dots, n$. With the right end points as tags,
$$S(f, \pi_n) = \sum_{k = 1}^n \frac{1}{n} \cdot \frac{k}{n} = \frac{1}{n^2} \cdot \frac{n (n + 1)}{2} = \frac{n + 1}{2n}.$$
With the left end points, the sum is $\frac{1}{n^2} \cdot \frac{(n - 1) n}{2} = \frac{n - 1}{2n}$. The difference is $\frac{1}{n}$, which agrees with the theorem: here $|f(x) - f(y)| = |x - y|$, and both partitions are subordinate to $\delta = \frac{1}{n}$. Both sums tend to $\frac{1}{2} = \int_0^1 x \, dx$.

**Example (A product on the unit square).** Let $I = (0, 1]^2$, $f(x, y) = x y$, and let $\pi_n$ be the grid of the $n^2$ squares of side $\frac{1}{n}$, tagged at their centres $(x_j, y_k) = (\frac{2j - 1}{2n}, \frac{2k - 1}{2n})$. Then
$$S(f, \pi_n) = \sum_{j, k = 1}^n \frac{1}{n^2} x_j y_k = \Big( \frac{1}{n} \sum_{j = 1}^n \frac{2j - 1}{2n} \Big)^2 = \Big( \frac{1}{n} \cdot \frac{n^2}{2n} \Big)^2 = \frac{1}{4}.$$
The sum is exactly $\frac{1}{4} = \int_0^1 \int_0^1 x y \, dx \, dy$ for every $n$, because the midpoint rule is exact for functions that are affine in each variable.

**Counterexample (A function that is not Riemann integrable).** Let $I = (0, 1]$ and $f = \mathbf{1}_{\mathbb{Q}}$, the function of Dirichlet. Each interval contains rational and irrational points. So for each partition $\pi$ there are tags with $S(f, \pi) = 1$, all rational, and tags with $S(f, \pi) = 0$, all irrational. No number $y$ satisfies the corollary with $\varepsilon = \frac{1}{3}$. The theorem fails because $f$ is continuous at no point. The function is Lebesgue integrable with integral $0$, and it is integrable in the sense of McShane: Section 2 of this chapter identifies that integral with the Bochner integral.

### The library around it

The file `Mathlib.Analysis.BoxIntegral.Basic` has the rules for integral sums: `BoxIntegral.integralSum_neg`, `BoxIntegral.integralSum_smul`, `BoxIntegral.integralSum_biUnionTagged` for a partition refined box by box, `BoxIntegral.integralSum_fiberwise` for a sum split by a function of the boxes, and `BoxIntegral.integralSum_inf_partition`, which says that refining by a partition with the same tags does not change the sum. The integral `BoxIntegral.HasIntegral I l f vol y` is the limit of `integralSum f vol π` along the filter that the parameters `l` select, as Section 2 of this chapter explains. The bound `BoxIntegral.norm_integral_le_of_le_const` is the limit form of property 4. The volume of a box is `BoxIntegral.Box.volume_apply`.

Common errors of a learner:

- Expecting the tag to lie in its box. A tagged prepartition only asks $t_J \in [I]$. The Henstock condition $t_J \in [J]$ is a separate predicate, `BoxIntegral.TaggedPrepartition.IsHenstock`.
- Forgetting that boxes in Mathlib are half open, $\prod_i (a_i, b_i]$. The closed box is `BoxIntegral.Box.Icc I`, and continuity hypotheses are on the closed box.
- Treating the volume as a number. The argument `vol` of `integralSum` takes values in continuous linear maps, so a real volume enters through multiplication.

### Exercises

1. (A) Compute the Riemann sums of $f(x) = x^2$ on $(0, 1]$ over the partition into $n$ equal intervals, with the right end points as tags, and find their limit.
2. (A) Prove property 4: if $|f| \le C$ on $[I]$, then $|S(f, \pi)| \le C |I|$ for each tagged prepartition $\pi$ of $I$.
3. (B) Let $f$ be Lipschitz on $[I]$ with constant $K$. Show that the theorem holds with $\delta = \varepsilon / (2K)$, and give an explicit bound for $|S(f, \pi) - \int_I f|$ for a tagged partition subordinate to $\delta$.
4. (B) Let $f$ be continuous on $[I]$ and $f \ge 0$. Show that the number $y$ of the corollary is the Lebesgue integral $\int_I f \, d\lambda$. Hint: compare $S(f, \pi)$ with the integrals of the step functions $\min_{[J]} f$ and $\max_{[J]} f$.
5. (B) Show that the Dirichlet function is integrable in the sense of Henstock and Kurzweil on $(0, 1]$. Hint: enumerate the rationals as $q_1, q_2, \dots$ and use a gauge with $\delta(q_k) = \varepsilon 2^{-k}$.
6. (C) Let $f$ be bounded on $[I]$ and continuous outside a set of Lebesgue measure $0$. Show that the Riemann sums of $f$ satisfy the conclusion of the theorem.

### Notes and history

The sums are named after Riemann. The criterion through common refinements and the uniform continuity of a continuous function on a compact set is the standard proof of the texts on analysis. The gauge integrals of Henstock and Kurzweil and of McShane, which Section 2 of this chapter treats, use the same sums with a different notion of a fine partition.

### Reference

<?reference?>
