---
title: Covering numbers, closures and moduli of continuity
kind: theory
modules:
  - Mathlib.Topology.MetricSpace.CoveringNumbers
  - Mathlib.Topology.MetricSpace.Infsep
  - Mathlib.Topology.MetricSpace.HausdorffDistance
  - Mathlib.Topology.MetricSpace.ThickenedIndicator
  - Mathlib.Topology.MetricSpace.Equicontinuity
  - Mathlib.Topology.MetricSpace.Ultra.Pi
explains:
  E3: [Metric.coveringNumber]
  E2: [Metric.externalCoveringNumber, Metric.packingNumber, Metric.minimalCover, Metric.maximalSeparatedSet, Metric.externalCoveringNumber_le_coveringNumber, Metric.coveringNumber_two_mul_le_externalCoveringNumber, Set.einfsep, Set.infsep, Metric.infEDist_closure, thickenedIndicatorAux_tendsto_indicator_closure, thickenedIndicator_tendsto_indicator_closure, Metric.equicontinuousAt_of_continuity_modulus, Metric.uniformEquicontinuous_of_continuity_modulus, Pi.instIsUltrametricDist]
  E1: auto
lower:
  Metric.externalCoveringNumber: "a variant of Metric.coveringNumber with centres outside the set, equal to it up to a factor 2 in the radius"
  Metric.packingNumber: "the dual count of Metric.coveringNumber, defined and compared with it in a few lines"
  Metric.minimalCover: "a choice of a cover of the size Metric.coveringNumber, with no content beyond the infimum"
  Metric.maximalSeparatedSet: "a choice of a separated set of the size Metric.packingNumber, with no content beyond the supremum"
  Metric.externalCoveringNumber_le_coveringNumber: "a one line comparison, since each internal cover is an external cover"
  Metric.coveringNumber_two_mul_le_externalCoveringNumber: "a short comparison by moving each centre into the set, a step in the theory of Metric.coveringNumber"
  Set.einfsep: "the infimum of the distances between distinct points, a tool to state separation"
  Set.infsep: "the real valued form of Set.einfsep, with the value 0 for the infinite case"
  Metric.infEDist_closure: "a short lemma on the distance to a closure, used to approximate indicators"
  thickenedIndicatorAux_tendsto_indicator_closure: "the pointwise limit of the auxiliary thickened indicators, a short consequence of Metric.mem_closure_iff_infEDist_zero"
  thickenedIndicator_tendsto_indicator_closure: "the same limit for the bounded continuous thickened indicators, a tool for measure theory"
  Metric.equicontinuousAt_of_continuity_modulus: "a sufficient condition for equicontinuity, proved directly from Metric.equicontinuousAt_iff"
  Metric.uniformEquicontinuous_of_continuity_modulus: "the uniform form of the modulus criterion, a direct check of the definition"
  Pi.instIsUltrametricDist: "an instance that a finite product of ultrametric spaces is ultrametric, proved by one inequality"
families: []
requires: [V04, V13.C01, V13.C02, V13.C03, V13.C05, V13.C07]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Covering numbers, closures and moduli of continuity

### Overview

A set $A$ in a metric space is totally bounded if, for each $\varepsilon > 0$, finitely many balls of radius $\varepsilon$ cover it. The covering number of $A$ at scale $\varepsilon$ is the least number of such balls. Its growth as $\varepsilon \to 0$ measures the size of $A$: for a segment it grows like $1/\varepsilon$, for a square like $1/\varepsilon^2$.

Section 6 lists the library on covers. This section gives the theory. It defines the covering number, the external covering number and the packing number, proves that they agree up to a factor $2$ in the radius, and proves that they are equal in an ultrametric space. It computes them for a segment and for binary sequences.

Two smaller groups complete the section. The first is about closures: the indicator of a closure is a pointwise limit of continuous functions. The second is about moduli of continuity: a common bound on the oscillation of a family of functions gives equicontinuity.

All the definitions work in an extended pseudometric space $X$, with the distance $d = $ `edist` and values in $[0, \infty]$. The radius $\varepsilon$ is in `ℝ≥0`, and the numbers are in `ℕ∞`, so the value $\infty$ is allowed.

### Definitions

Recall two notions from Section 6. A set $C$ is an $\varepsilon$-cover of $A$, `Metric.IsCover ε A C`, if each $a \in A$ has a point $c \in C$ with $d(a, c) \le \varepsilon$. The set $C$ need not be a subset of $A$. A set $C$ is $\varepsilon$-separated, `Metric.IsSeparated ε C`, if $\varepsilon < d(x, y)$ for all distinct $x, y \in C$.

**Definition (Covering number).** Let $A \subseteq X$ and $\varepsilon \ge 0$. The covering number of $A$ at scale $\varepsilon$ is

$$N(\varepsilon, A) = \inf \{\, |C| : C \subseteq A, \ C \text{ is an } \varepsilon\text{-cover of } A \,\} \in \mathbb{N} \cup \{\infty\},$$

where $|C|$ is the cardinality of $C$, and $|C| = \infty$ for an infinite set.

The definition asks for the centres in $A$. The reason is that $N(\varepsilon, A)$ then depends only on $A$ with its own distance, and not on the space around it. An isometric copy of $A$ in another space has the same covering numbers. The first properties follow directly from the definition.

- The infimum is over a nonempty family, since $A$ itself is an $\varepsilon$-cover of $A$. So $N(\varepsilon, A) \le |A|$.
- $N(\varepsilon, A) = 0$ if and only if $A = \emptyset$, since the empty set covers only the empty set.
- If $\varepsilon \le \delta$, then an $\varepsilon$-cover is a $\delta$-cover, so $N(\delta, A) \le N(\varepsilon, A)$. The function $\varepsilon \mapsto N(\varepsilon, A)$ decreases.
- If $A$ is nonempty and its diameter is at most $\varepsilon$, then each single point of $A$ is a cover, so $N(\varepsilon, A) = 1$.
- In an extended metric space, a $0$-cover $C \subseteq A$ must contain each point of $A$, so $N(0, A) = |A|$.
- If $N(\varepsilon, A)$ is finite, the infimum is attained, because a nonempty set of natural numbers has a least element.

The last point gives a chosen cover of minimal size. A set $A$ is totally bounded if and only if $N(\varepsilon, A) < \infty$ for all $\varepsilon > 0$. Proposition 3 below proves this.

::: mathlib
`Metric.coveringNumber` · `Mathlib.Topology.MetricSpace.CoveringNumbers`

The definition `Metric.coveringNumber ε A`, for `ε : ℝ≥0` and `A : Set X` in a `PseudoEMetricSpace`, is the infimum of `C.encard` over `C ⊆ A` with `Metric.IsCover ε A C`. Its value is in `ℕ∞`. The properties above are `Metric.coveringNumber_le_encard_self`, `Metric.coveringNumber_eq_zero`, `Metric.coveringNumber_anti`, `Metric.coveringNumber_eq_one_of_ediam_le` and `Metric.coveringNumber_zero`. The lemma `Metric.IsCover.coveringNumber_le_encard` bounds the number by the size of any cover inside $A$, and `Isometry.coveringNumber_image` gives the invariance under isometries.

<?decl Metric.coveringNumber?>
:::

**Definition (External covering number).** The external covering number $N^{\mathrm{ext}}(\varepsilon, A)$ is the infimum of $|C|$ over all $\varepsilon$-covers $C$ of $A$, with $C$ any subset of $X$.

The external number depends on the space $X$, since a point outside $A$ can be a better centre. For example, the two points $\pm 1$ in $\mathbb{R}$ have $N(1, \{-1, 1\}) = 2$, but the single centre $0$ gives $N^{\mathrm{ext}}(1, \{-1, 1\}) = 1$. The external number is monotone in $A$ (`Metric.externalCoveringNumber_mono_set`), which is not true for the internal number.

- `Metric.externalCoveringNumber`: the external covering number, the infimum of `C.encard` over all `C` with `Metric.IsCover ε A C`.

**Definition (Packing number).** The packing number $P(\varepsilon, A)$ is the supremum of $|C|$ over the $\varepsilon$-separated subsets $C \subseteq A$.

The packing number counts how many points of $A$ fit at mutual distance more than $\varepsilon$. The singletons are separated, so $P(\varepsilon, A) \ge 1$ for nonempty $A$. A separated set inside a separated set is again separated (`Metric.IsSeparated.subset`).

- `Metric.packingNumber`: the packing number, the supremum of `C.encard` over `C ⊆ A` with `Metric.IsSeparated ε C`.

**Definition (Minimal cover and maximal separated set).** If $N(\varepsilon, A) < \infty$, a minimal cover is a chosen $\varepsilon$-cover $C \subseteq A$ with $|C| = N(\varepsilon, A)$. If $P(\varepsilon, A) < \infty$, a maximal separated set is a chosen $\varepsilon$-separated set $C \subseteq A$ with $|C| = P(\varepsilon, A)$.

*Proof that the choices exist.* The values of $|C|$ are in $\mathbb{N}$ when the number is finite. A nonempty set of natural numbers has a least element, and a bounded one has a greatest element. So the infimum and the supremum are attained by some $C$. $\square$

The library defines both sets in all cases. When the number is $\infty$, the chosen set is $\emptyset$. The facts about the sets then need the hypothesis that the number is finite.

- `Metric.minimalCover`: the chosen minimal cover, with `Metric.minimalCover_subset`, `Metric.isCover_minimalCover` and `Metric.encard_minimalCover`.
- `Metric.maximalSeparatedSet`: the chosen maximal separated set, with `Metric.maximalSeparatedSet_subset`, `Metric.isSeparated_maximalSeparatedSet` and `Metric.encard_maximalSeparatedSet`.

**Definition (Separation of a set).** The separation of a set $s$ is

$$\operatorname{sep}(s) = \inf \{\, d(x, y) : x, y \in s, \ x \ne y \,\} \in [0, \infty].$$

The real separation is the same number as a real number, with the value $0$ when $\operatorname{sep}(s) = \infty$.

The separation is $\infty$ for a set with at most one point (`Set.Subsingleton.einfsep`). For two distinct points it is their distance (`Set.einfsep_pair`). A larger set has a smaller separation (`Set.einfsep_anti`). A finite set in an extended metric space has positive separation (`Set.Finite.einfsep_pos`), since the infimum of finitely many positive numbers is positive.

- `Set.einfsep`: the separation $\operatorname{sep}(s)$ in `ℝ≥0∞`, for a type with an `EDist`.
- `Set.infsep`: the real separation, the `ENNReal.toReal` of `Set.einfsep`. The lemma `Set.infsep_zero` says that it is $0$ exactly when `Set.einfsep` is $0$ or $\infty$.

### Theorems and proofs

#### Comparison of the three numbers

**Proposition 1.** $N^{\mathrm{ext}}(\varepsilon, A) \le N(\varepsilon, A)$.

*Proof.* Each $\varepsilon$-cover $C \subseteq A$ is an $\varepsilon$-cover with $C \subseteq X$. So the infimum that defines $N^{\mathrm{ext}}$ is over a larger family. $\square$

- `Metric.externalCoveringNumber_le_coveringNumber`: the inequality of Proposition 1.

**Proposition 2.** $N(2\varepsilon, A) \le N^{\mathrm{ext}}(\varepsilon, A)$.

*Proof.* If $N^{\mathrm{ext}}(\varepsilon, A) = \infty$, there is nothing to prove. Otherwise take an $\varepsilon$-cover $C$ of $A$ with $|C| = N^{\mathrm{ext}}(\varepsilon, A)$. For each $c \in C$ whose closed ball of radius $\varepsilon$ meets $A$, choose a point $a_c \in A$ with $d(a_c, c) \le \varepsilon$. Let $C'$ be the set of these points, so $C' \subseteq A$ and $|C'| \le |C|$. Let $a \in A$. There is $c \in C$ with $d(a, c) \le \varepsilon$, so the ball around $c$ meets $A$ and $d(a, a_c) \le d(a, c) + d(c, a_c) \le 2\varepsilon$. So $C'$ is a $2\varepsilon$-cover of $A$ inside $A$, and $N(2\varepsilon, A) \le |C'| \le N^{\mathrm{ext}}(\varepsilon, A)$. $\square$

::: mathlib
`Metric.coveringNumber_two_mul_le_externalCoveringNumber` · `Mathlib.Topology.MetricSpace.CoveringNumbers`

The statement `Metric.coveringNumber (2 * ε) A ≤ Metric.externalCoveringNumber ε A`, for `ε : ℝ≥0` in a `PseudoEMetricSpace`.

<?decl Metric.coveringNumber_two_mul_le_externalCoveringNumber?>
:::

Section 6 gives two more inequalities. A maximal $\varepsilon$-separated subset of $A$ is an $\varepsilon$-cover of $A$, so $N(\varepsilon, A) \le P(\varepsilon, A)$ (`Metric.coveringNumber_le_packingNumber`). Two points of a $2\varepsilon$-separated set cannot lie in the same closed ball of radius $\varepsilon$, so $P(2\varepsilon, A) \le N^{\mathrm{ext}}(\varepsilon, A)$ (`Metric.packingNumber_two_mul_le_externalCoveringNumber`). Together with Propositions 1 and 2 this gives a chain:

$$P(2\varepsilon, A) \le N^{\mathrm{ext}}(\varepsilon, A) \le N(\varepsilon, A) \le P(\varepsilon, A), \qquad N(2\varepsilon, A) \le N^{\mathrm{ext}}(\varepsilon, A).$$

So the three numbers have the same growth as $\varepsilon \to 0$, up to a change of $\varepsilon$ by a factor $2$. In particular, one of them is finite for all $\varepsilon > 0$ if and only if all of them are.

**Proposition 3.** Let $X$ be a pseudometric space. A set $A \subseteq X$ is totally bounded if and only if $N(\varepsilon, A) < \infty$ for all $\varepsilon > 0$.

*Proof.* Suppose $A$ is totally bounded and let $\varepsilon > 0$. By `Metric.totallyBounded_iff`, finitely many open balls of radius $\varepsilon / 2$ cover $A$. Their centres form a finite $\varepsilon/2$-cover, so $N^{\mathrm{ext}}(\varepsilon / 2, A) < \infty$, and Proposition 2 gives $N(\varepsilon, A) < \infty$. Conversely, let $\varepsilon > 0$ and let $C \subseteq A$ be a finite $\varepsilon/2$-cover. Each point of $A$ is at distance at most $\varepsilon / 2 < \varepsilon$ from a point of $C$, so the open balls of radius $\varepsilon$ around $C$ cover $A$. $\square$

#### Ultrametric spaces

A pseudometric space is ultrametric if $d(x, z) \le \max(d(x, y), d(y, z))$ for all $x, y, z$. This is the class `IsUltrametricDist`, with the field `IsUltrametricDist.dist_triangle_max`.

**Proposition 4.** Let $X_1, \dots, X_k$ be ultrametric spaces. The product $X_1 \times \cdots \times X_k$, with the distance $d(x, y) = \max_i d(x_i, y_i)$, is ultrametric.

*Proof.* Let $x, y, z$ be in the product and fix $i$. Then $d(x_i, z_i) \le \max(d(x_i, y_i), d(y_i, z_i)) \le \max(d(x, y), d(y, z))$. The maximum over $i$ of the left side is $d(x, z)$. $\square$

- `Pi.instIsUltrametricDist`: the instance of Proposition 4, for a product `(i : ι) → X i` over a `Fintype` index `ι`. The distance on such a product in the library is the supremum of the distances of the components.

**Theorem 5 (Covering numbers of ultrametric spaces).** Let $X$ be an ultrametric pseudometric space, $A \subseteq X$ and $\varepsilon \ge 0$. Then

$$N^{\mathrm{ext}}(\varepsilon, A) = N(\varepsilon, A) = P(\varepsilon, A).$$

All three numbers equal the number of classes that meet $A$ of the relation $d(x, y) \le \varepsilon$.

*Proof.* Write $x \sim y$ for $d(x, y) \le \varepsilon$. The relation is reflexive and symmetric. It is transitive: if $x \sim y$ and $y \sim z$, then $d(x, z) \le \max(d(x, y), d(y, z)) \le \varepsilon$. So $\sim$ is an equivalence relation. Let $\mathcal{K}$ be the set of its classes that meet $A$, and let $k = |\mathcal{K}| \in \mathbb{N} \cup \{\infty\}$.

Let $C$ be any $\varepsilon$-cover of $A$, and let $K \in \mathcal{K}$. Choose $a \in A \cap K$. There is $c \in C$ with $d(a, c) \le \varepsilon$, so $c \in K$. So each class in $\mathcal{K}$ contains a point of $C$. The classes are disjoint, so $|C| \ge k$, and $N^{\mathrm{ext}}(\varepsilon, A) \ge k$.

Let $S \subseteq A$ be $\varepsilon$-separated. Two distinct points of $S$ have distance more than $\varepsilon$, so they lie in distinct classes, and each of these classes meets $A$. So $|S| \le k$, and $P(\varepsilon, A) \le k$.

The chain above gives $N^{\mathrm{ext}}(\varepsilon, A) \le N(\varepsilon, A) \le P(\varepsilon, A)$. So $k \le N^{\mathrm{ext}}(\varepsilon, A) \le N(\varepsilon, A) \le P(\varepsilon, A) \le k$, and all are equal. $\square$

So in an ultrametric space the covering number is monotone in $A$, unlike the general case.

#### Distance to a closure and thickened indicators

The distance from a point $x$ to a set $s$ is $d(x, s) = \inf_{y \in s} d(x, y)$, written `Metric.infEDist x s` (Section 3). A point is in the closure of $s$ if and only if $d(x, s) = 0$ (`Metric.mem_closure_iff_infEDist_zero`).

**Lemma 6.** $d(x, \overline{s}) = d(x, s)$ for all $x$ and $s$.

*Proof.* Since $s \subseteq \overline{s}$, the infimum over $\overline{s}$ is at most the infimum over $s$. Conversely, let $y \in \overline{s}$ and $\eta > 0$. There is $z \in s$ with $d(y, z) < \eta$, so $d(x, s) \le d(x, z) \le d(x, y) + \eta$. This holds for all $\eta > 0$ and all $y \in \overline{s}$, so $d(x, s) \le d(x, \overline{s})$. $\square$

- `Metric.infEDist_closure`: the equality of Lemma 6, `Metric.infEDist x (closure s) = Metric.infEDist x s`.

For $\delta > 0$ and $E \subseteq X$, the thickened indicator of $E$ is the function

$$f_{\delta, E}(x) = 1 - \min\!\left(1, \frac{d(x, E)}{\delta}\right).$$

It is $1$ on $\overline{E}$, it is $0$ outside the $\delta$-thickening of $E$, and it is $1/\delta$-Lipschitz (`lipschitzWith_thickenedIndicator`). In the library, `thickenedIndicatorAux δ E` is the formula $1 - d(x, E)/\delta$ with truncated subtraction in $[0, \infty]$, and `thickenedIndicator δ_pos E` is the same function as a bounded continuous function with values in `ℝ≥0`.

**Theorem 7 (Approximation of the indicator of a closure).** Let $\delta_n > 0$ with $\delta_n \to 0$, and let $E \subseteq X$. For each $x \in X$, $f_{\delta_n, E}(x) \to \mathbf{1}_{\overline{E}}(x)$ as $n \to \infty$.

*Proof.* If $x \in \overline{E}$, then $d(x, E) = 0$ and $f_{\delta_n, E}(x) = 1$ for all $n$. If $x \notin \overline{E}$, then $r = d(x, E) > 0$ by `Metric.mem_closure_iff_infEDist_zero`. For all large $n$, $\delta_n < r$, so $d(x, E)/\delta_n > 1$ and $f_{\delta_n, E}(x) = 0$. $\square$

::: mathlib
`thickenedIndicator_tendsto_indicator_closure` · `Mathlib.Topology.MetricSpace.ThickenedIndicator`

The convergence of Theorem 7 in the topology of pointwise convergence on `α → ℝ≥0`, for `δseq : ℕ → ℝ` with `∀ n, 0 < δseq n` and `Tendsto δseq atTop (𝓝 0)`. The form `thickenedIndicatorAux_tendsto_indicator_closure` states the same limit for the auxiliary functions with values in `ℝ≥0∞`. There the positivity of `δseq n` is not needed.

<?decl thickenedIndicator_tendsto_indicator_closure?>
:::

- `thickenedIndicatorAux_tendsto_indicator_closure`: the limit of Theorem 7 for `thickenedIndicatorAux`, with values in `ℝ≥0∞`.

Measure theory uses Theorem 7 to compare measures by their integrals against bounded continuous functions.

#### Moduli of continuity

A modulus of continuity bounds the oscillation of a function by a function of the distance. A family of functions with a common modulus is equicontinuous. Let $F_i : \beta \to \alpha$, for $i \in \iota$, be maps into a pseudometric space $\alpha$.

**Proposition 8.** Let $\beta$ be a topological space and $x_0 \in \beta$. Let $b : \beta \to \mathbb{R}$ with $b(x) \to 0$ as $x \to x_0$. Suppose that for all $x$ near $x_0$ and all $i$, $d(F_i(x_0), F_i(x)) \le b(x)$. Then the family $(F_i)$ is equicontinuous at $x_0$.

*Proof.* Let $\varepsilon > 0$. For all $x$ in some neighbourhood of $x_0$, both $b(x) < \varepsilon$ and the bound hold. There $d(F_i(x_0), F_i(x)) < \varepsilon$ for all $i$, which is equicontinuity at $x_0$. $\square$

- `Metric.equicontinuousAt_of_continuity_modulus`: Proposition 8, with the bound stated as `∀ᶠ x in 𝓝 x₀, ∀ i, dist (F i x₀) (F i x) ≤ b x`.

**Proposition 9.** Let $\beta$ be a pseudometric space and $b : \mathbb{R} \to \mathbb{R}$ with $b(t) \to 0$ as $t \to 0$. Suppose $d(F_i(x), F_i(y)) \le b(d(x, y))$ for all $x, y$ and $i$. Then the family $(F_i)$ is uniformly equicontinuous.

*Proof.* Let $\varepsilon > 0$. There is $\delta > 0$ with $b(t) < \varepsilon$ for $|t| < \delta$. If $d(x, y) < \delta$, then $d(F_i(x), F_i(y)) \le b(d(x, y)) < \varepsilon$ for all $i$. This is the criterion `Metric.uniformEquicontinuous_iff`. $\square$

- `Metric.uniformEquicontinuous_of_continuity_modulus`: Proposition 9.

For example, a family of $K$-Lipschitz maps has the modulus $b(t) = Kt$, so it is uniformly equicontinuous.

### Examples

**Example (The unit segment).** Let $A = [0, 1] \subseteq \mathbb{R}$ and $\varepsilon > 0$. Points $x_1 < \cdots < x_m$ of an $\varepsilon$-separated subset satisfy $1 \ge x_m - x_1 > (m - 1)\varepsilon$, so $m \le \lceil 1/\varepsilon \rceil$. Equally spaced points reach this bound, so $P(\varepsilon, A) = \lceil 1/\varepsilon \rceil$. With $n = \lceil 1/(2\varepsilon) \rceil$, the centres $\min((2j - 1)\varepsilon, 1)$ for $j = 1, \dots, n$ are in $A$ and cover $[0, 2n\varepsilon] \supseteq A$. So the chain gives

$$\lceil 1/(2\varepsilon) \rceil = P(2\varepsilon, A) \le N^{\mathrm{ext}}(\varepsilon, A) \le N(\varepsilon, A) \le \lceil 1/(2\varepsilon) \rceil.$$

The packing number $P(\varepsilon, A)$ is about twice $N(\varepsilon, A)$. So the factor $2$ in the chain cannot be removed.

**Example (Binary sequences).** Let $X = \{0, 1\}^{\mathbb{N}}$ with $d(x, y) = (1/2)^n$, where $n$ is the first index with $x_n \ne y_n$ (Section 5). This distance is ultrametric (`PiNat.dist_triangle_nonarch`). Two sequences have $d(x, y) \le (1/2)^n$ if and only if they agree at the indices below $n$ (`PiNat.mem_cylinder_iff_dist_le`). So the classes of Theorem 5 for $\varepsilon = (1/2)^n$ are the $2^n$ cylinders, and $N((1/2)^n, X) = P((1/2)^n, X) = 2^n$. Proposition 4 makes the product $X^k$ with the maximum distance ultrametric. Its classes are products of cylinders, so $N((1/2)^n, X^k) = 2^{nk}$, a growth like $\varepsilon^{-k}$.

**Example (Separation).** The set $\{0, 1, 3\} \subseteq \mathbb{R}$ has separation $1$. The set $\{1/n : n \ge 1\}$ has separation $0$, and so has real separation $0$. A singleton has separation $\infty$ and real separation $0$. The set $\mathbb{Z}$ has separation $1$, so $P(\varepsilon, \mathbb{Z}) = \infty$ for $\varepsilon < 1$.

**Example (An open interval).** Let $E = (0, 1) \subseteq \mathbb{R}$. Then $f_{\delta, E}(0) = 1$ for all $\delta > 0$. So by Theorem 7 the thickened indicators tend to the indicator of $[0, 1]$, not of $E$.

**Example (A modulus that is not linear).** For $c \in \mathbb{R}$ let $F_c(x) = \sqrt{|x - c|}$. Then $|F_c(x) - F_c(y)| \le \sqrt{|x - y|}$, so Proposition 9 with $b(t) = \sqrt{|t|}$ makes the family uniformly equicontinuous. No single $F_c$ is Lipschitz near $c$.

### The library around it

The module `Mathlib.Topology.MetricSpace.CoveringNumbers` has the three numbers, the chosen sets, and the inequalities of the chain. Upper and lower bounds come from `Metric.IsCover.coveringNumber_le_encard` and `Metric.IsSeparated.encard_le_packingNumber`. The separation has the criterion `Set.le_einfsep_iff`. The module `Mathlib.Topology.MetricSpace.Equicontinuity` has the criteria `Metric.equicontinuousAt_iff` and `Metric.uniformEquicontinuous_iff` with the modulus forms.

### Exercises

1. (A) Compute $N(\varepsilon, \{0, 1, 3\})$ and $P(\varepsilon, \{0, 1, 3\})$ for $\varepsilon = 1/2, 1, 2, 3$.
2. (A) Show $N(\varepsilon, A \cup B) \le N(\varepsilon, A) + N(\varepsilon, B)$.
3. (A) Show that $\varepsilon < \operatorname{sep}(s)$ implies that $s$ is $\varepsilon$-separated. Give an infinite set with $\operatorname{sep}(s) = \varepsilon$ that is $\varepsilon$-separated, and a set with $\operatorname{sep}(s) = \varepsilon$ that is not.
4. (B) Find $A \subseteq B \subseteq \mathbb{R}$ with $N(1, A) > N(1, B)$. Explain why Theorem 5 forbids this in an ultrametric space.
5. (B) Show that the family $x \mapsto x^n$, $n \ge 1$, is uniformly equicontinuous on $[0, 1/2]$ but not equicontinuous at $1$ on $[0, 1]$.
6. (B) Give bounds of the form $c_1 \varepsilon^{-2} \le N(\varepsilon, [0, 1]^2) \le c_2 \varepsilon^{-2}$ for the square with the maximum distance and $0 < \varepsilon \le 1$.
7. (C) Let $f : X \to Y$ satisfy $d(f(x), f(y)) \le b(d(x, y))$ with $b$ increasing. Show $N(b(\varepsilon), f(A)) \le N(\varepsilon, A)$, and deduce that the image of a totally bounded set under a uniformly continuous map is totally bounded.

### Notes and history

Covering and packing numbers measure the metric entropy of a set, the logarithm of the covering number. It is a standard tool of approximation theory and of the study of random processes. The library has both internal and external covers, since texts use both.

### Reference

<?reference?>
