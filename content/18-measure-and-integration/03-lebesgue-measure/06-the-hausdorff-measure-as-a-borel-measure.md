---
title: The Hausdorff measure as a Borel measure
kind: theory
modules:
  - Mathlib.MeasureTheory.Measure.Hausdorff
explains:
  E3: [MeasureTheory.Measure.hausdorffMeasure, MeasureTheory.OuterMeasure.IsMetric.borel_le_caratheodory]
  E2: [MeasureTheory.OuterMeasure.IsMetric, MeasureTheory.OuterMeasure.mkMetric', MeasureTheory.OuterMeasure.mkMetric, MeasureTheory.Measure.mkMetric', MeasureTheory.Measure.mkMetric]
  E1: auto
lower:
  MeasureTheory.OuterMeasure.IsMetric: "the hypothesis of the E3 theorem IsMetric.borel_le_caratheodory, stated as a definition with no theory of its own"
  MeasureTheory.OuterMeasure.mkMetric': "a construction step of hausdorffMeasure, the E3 definition of this section"
  MeasureTheory.OuterMeasure.mkMetric: "a construction step of hausdorffMeasure, the E3 definition of this section"
  MeasureTheory.Measure.mkMetric': "a construction step of hausdorffMeasure, the E3 definition of this section"
  MeasureTheory.Measure.mkMetric: "a construction step of hausdorffMeasure, the E3 definition of this section"
families: []
requires: [V13, V18.C01, V18.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The Hausdorff measure as a Borel measure

### Overview

Section 4 describes the library of Hausdorff measures. This section gives the proofs behind it. It defines the $d$ dimensional Hausdorff measure $\mathcal{H}^d$ of an extended metric space, proves that it is a metric outer measure, and proves that every Borel set is measurable for a metric outer measure. So $\mathcal{H}^d$ is a Borel measure. The section then proves three first properties: for $d_1 < d_2$ a set has $\mathcal{H}^{d_2}$ measure $0$ or $\mathcal{H}^{d_1}$ measure $\infty$, the measure $\mathcal{H}^0$ counts points, and $\mathcal{H}^1$ on $\mathbb{R}$ is the Lebesgue measure.

Throughout, $X$ is an extended metric space, and $\operatorname{diam} t$ is the supremum of the distances of the points of $t$, with $\operatorname{diam} \emptyset = 0$. For sets $s, t$, the distance $\operatorname{dist}(s, t)$ is the infimum of the distances $d(x, y)$ with $x \in s$ and $y \in t$.

### Definitions

**Definition (Hausdorff measure).** Let $d \ge 0$. For a set $t \subseteq X$ put $m_d(t) = (\operatorname{diam} t)^d$ if $t$ is nonempty, and $m_d(\emptyset) = 0$. For $r > 0$ and $s \subseteq X$, put
$$\mathcal{H}^d_r(s) = \inf \Big\{ \sum_n m_d(t_n) : s \subseteq \bigcup_n t_n, \ \operatorname{diam} t_n \le r \text{ for each } n \Big\},$$
the infimum over the countable covers of $s$ by sets of diameter at most $r$. The *Hausdorff outer measure* is $\mathcal{H}^d(s) = \sup_{r > 0} \mathcal{H}^d_r(s)$. The *$d$ dimensional Hausdorff measure* is the restriction of $\mathcal{H}^d$ to the Borel sets of $X$, which is a measure by Theorem 3 below.

The motivation is a measure of size that does not depend on coordinates. A segment of length $\ell$ in the plane has Lebesgue measure $0$, but small covers of it by sets of diameter $r$ have $\sum \operatorname{diam} t_n$ close to $\ell$. The exponent $d$ selects the dimension in which the size is measured. The limit $r \to 0$ is needed: with a fixed $r$, the cover can use large sets in a way that does not fit the shape of the set, and $\mathcal{H}^d_r$ is not additive on Borel sets (Counterexample below).

The first properties follow from the definition.

- As $r$ decreases, there are fewer admissible covers, so $\mathcal{H}^d_r(s)$ increases. Thus $\mathcal{H}^d(s) = \lim_{r \to 0} \mathcal{H}^d_r(s)$.
- If $s$ has at most one point, then $\mathcal{H}^d(s) \le 1$: the cover by $s$ itself has $m_d(s) \le 1$, since $\operatorname{diam} s = 0$ and $0^d \le 1$.
- If $d_1 \le d_2$, then $\mathcal{H}^{d_2}(s) \le \mathcal{H}^{d_1}(s)$: for $r \le 1$ and a set $t$ of diameter at most $r$, $m_{d_2}(t) \le m_{d_1}(t)$.
- An isometry $f : X \to Y$ maps a cover of $s$ to a cover of $f(s)$ with the same diameters, so $\mathcal{H}^d(f(s)) \le \mathcal{H}^d(s)$. If $f$ is bijective, the inverse gives equality. In particular, on a normed space $\mathcal{H}^d$ is translation invariant.

::: mathlib
`MeasureTheory.Measure.hausdorffMeasure` · `Mathlib.MeasureTheory.Measure.Hausdorff`

`hausdorffMeasure d`, with the notation `μH[d]`, is `MeasureTheory.Measure.mkMetric` for the function $t \mapsto t^d$ on $[0, \infty]$. It is a `Measure X` for an extended metric space `X` with `[BorelSpace X]`, and the parameter `d` is any real number. The formula of the definition is `MeasureTheory.Measure.hausdorffMeasure_apply`.

<?decl MeasureTheory.Measure.hausdorffMeasure?>
:::

**Definition (metric outer measure).** An outer measure $\mu$ on $X$ is *metric* if $\mu(s \cup t) = \mu(s) + \mu(t)$ for all sets $s, t$ with $\operatorname{dist}(s, t) > 0$.

- `MeasureTheory.OuterMeasure.IsMetric`: the predicate, for an outer measure on an extended metric space.

**Definition (The metric outer measure of a function).** Let $m$ be a function from the subsets of $X$ to $[0, \infty]$. For $r > 0$, let $\mu_{m, r}$ be the outer measure of Chapter 2, Section 2 for the function that is $m$ on the nonempty sets of diameter at most $r$ and $\infty$ on the other nonempty sets. Put $\mu_m = \sup_{r > 0} \mu_{m, r}$. When $m(t) = \varphi(\operatorname{diam} t)$ for a function $\varphi : [0, \infty] \to [0, \infty]$, write $\mu_\varphi$ for $\mu_m$. The proofs of Lemmas 1 and 2 below use only these properties of $m_d$, so $\mu_m$ is a metric outer measure, and by Theorem 3 its restriction to the Borel sets is a measure. The Hausdorff measure is the case $\varphi(t) = t^d$.

- `MeasureTheory.OuterMeasure.mkMetric'`: the outer measure $\mu_m$.
- `MeasureTheory.OuterMeasure.mkMetric`: the outer measure $\mu_\varphi$.
- `MeasureTheory.Measure.mkMetric'`: the restriction of $\mu_m$ to the Borel sets, as a `Measure X`.
- `MeasureTheory.Measure.mkMetric`: the restriction of $\mu_\varphi$ to the Borel sets.

### Theorems and proofs

**Lemma 1 (Outer measures).** For each $r > 0$, $\mathcal{H}^d_r$ is an outer measure. So $\mathcal{H}^d$ is an outer measure.

*Proof.* Let $\mathcal{T}_r$ be the family of sets of diameter at most $r$, and put $m(t) = m_d(t)$ for $t \in \mathcal{T}_r$ and $m(t) = \infty$ otherwise. Then $m(\emptyset) = 0$, and $\mathcal{H}^d_r$ is the outer measure of the function $m$ in the sense of Chapter 2, Section 2: a cover with a set outside $\mathcal{T}_r$ has the sum $\infty$ and does not change the infimum. The proposition on the outer measure of a function in that section shows that $\mathcal{H}^d_r$ is an outer measure. A supremum of an increasing family of outer measures is an outer measure: it is $0$ on $\emptyset$ and monotone, and countable subadditivity passes to the supremum because $\mathcal{H}^d_r(\bigcup_n s_n) \le \sum_n \mathcal{H}^d_r(s_n) \le \sum_n \mathcal{H}^d(s_n)$ for each $r$. $\square$

**Lemma 2 (The Hausdorff outer measure is metric).** If $\operatorname{dist}(s, t) > 0$, then $\mathcal{H}^d(s \cup t) = \mathcal{H}^d(s) + \mathcal{H}^d(t)$.

*Proof.* Subadditivity gives $\le$. For the other inequality, let $0 < r < \operatorname{dist}(s, t)$, and let $(u_n)$ be a cover of $s \cup t$ by sets of diameter at most $r$. No $u_n$ meets both $s$ and $t$: two points $x \in s \cap u_n$ and $y \in t \cap u_n$ would have $d(x, y) \le r < \operatorname{dist}(s, t)$. So the sets $u_n$ that meet $s$ cover $s$, the sets that meet $t$ cover $t$, and these are two disjoint subfamilies. Thus $\sum_n m_d(u_n) \ge \mathcal{H}^d_r(s) + \mathcal{H}^d_r(t)$. Taking the infimum over the covers, $\mathcal{H}^d_r(s \cup t) \ge \mathcal{H}^d_r(s) + \mathcal{H}^d_r(t)$. Let $r \to 0$. $\square$

**Theorem 3 (Borel sets are measurable).** Let $\mu$ be a metric outer measure on $X$. Then each Borel set of $X$ is Carathéodory measurable for $\mu$. In particular the Hausdorff measure is a measure on the Borel sets.

*Proof.* By the theorem of Carathéodory (Chapter 2, Section 2) the measurable sets form a σ-algebra. So it suffices to prove that each closed set $F$ is measurable: for each set $A$,
$$\mu(A \cap F) + \mu(A \setminus F) \le \mu(A).$$
If $\mu(A) = \infty$, the inequality holds, so assume $\mu(A) < \infty$. For $n \ge 1$ let $A_n = \{x \in A \setminus F : \operatorname{dist}(x, F) \ge 1/n\}$. Then $\operatorname{dist}(A \cap F, A_n) \ge 1/n > 0$, so
$$\mu(A \cap F) + \mu(A_n) = \mu((A \cap F) \cup A_n) \le \mu(A).$$
It remains to show $\mu(A_n) \to \mu(A \setminus F)$. For $k \ge 1$ let
$$R_k = \{x \in A \setminus F : 1/(k+1) \le \operatorname{dist}(x, F) < 1/k\}.$$
Since $F$ is closed, each $x \notin F$ has $\operatorname{dist}(x, F) > 0$, so $A \setminus F = A_n \cup \bigcup_{k \ge n} R_k$, and
$$\mu(A \setminus F) \le \mu(A_n) + \sum_{k \ge n} \mu(R_k).$$
Let $x \in R_i$ and $y \in R_j$ with $j \ge i + 2$. Then $\operatorname{dist}(x, F) \ge 1/(i+1)$ and $\operatorname{dist}(y, F) < 1/j \le 1/(i+2)$, so $d(x, y) \ge 1/(i+1) - 1/(i+2) > 0$. Thus the sets $R_2, R_4, \dots, R_{2m}$ are at positive distance from each other, and the metric property, applied $m - 1$ times, gives $\sum_{k=1}^{m} \mu(R_{2k}) = \mu(R_2 \cup \dots \cup R_{2m}) \le \mu(A)$. The same holds for the odd indices. So $\sum_k \mu(R_k) \le 2\mu(A) < \infty$, and the tails $\sum_{k \ge n} \mu(R_k)$ tend to $0$. With the monotonicity $\mu(A_n) \le \mu(A \setminus F)$, this gives $\mu(A_n) \to \mu(A \setminus F)$. The last claim follows from Lemmas 1 and 2. $\square$

::: mathlib
`MeasureTheory.OuterMeasure.IsMetric.borel_le_caratheodory` · `Mathlib.MeasureTheory.Measure.Hausdorff`

Theorem 3 for an outer measure `μ` on an extended metric space with `hm : μ.IsMetric`, stated as an inequality of σ-algebras: `borel X ≤ μ.caratheodory`. The Borel measure is then `μ.toMeasure`, as in `MeasureTheory.Measure.mkMetric'`.

<?decl MeasureTheory.OuterMeasure.IsMetric.borel_le_caratheodory?>
:::

**Theorem 4 (Zero or infinity).** Let $0 \le d_1 < d_2$ and $s \subseteq X$. Then $\mathcal{H}^{d_2}(s) = 0$ or $\mathcal{H}^{d_1}(s) = \infty$.

*Proof.* Suppose $\mathcal{H}^{d_1}(s) = c < \infty$, and let $0 < r \le 1$. There is a cover $(t_n)$ of $s$ by sets of diameter at most $r$ with $\sum_n m_{d_1}(t_n) \le c + 1$. For each nonempty $t_n$, $(\operatorname{diam} t_n)^{d_2} \le r^{d_2 - d_1} (\operatorname{diam} t_n)^{d_1}$. So $\mathcal{H}^{d_2}_r(s) \le r^{d_2 - d_1}(c + 1)$. As $r \to 0$, the bound tends to $0$, while $\mathcal{H}^{d_2}_r(s)$ increases to $\mathcal{H}^{d_2}(s)$. So $\mathcal{H}^{d_2}(s) = 0$. $\square$

The theorem shows that for each set $s$ there is at most one $d$ with $0 < \mathcal{H}^d(s) < \infty$. The critical value is the Hausdorff dimension of $s$, which Mathlib defines as `dimH`.

**Proposition 5 (The measure $\mathcal{H}^0$).** For each set $s \subseteq X$, $\mathcal{H}^0(s)$ is the number of points of $s$ if $s$ is finite, and $\infty$ otherwise.

*Proof.* Here $m_0(t) = 1$ for nonempty $t$, so $\mathcal{H}^0_r(s)$ is the least number of nonempty sets of diameter at most $r$ that cover $s$. Let $s$ have $n$ distinct points $x_1, \dots, x_n$ (or more than $n$), and let $r$ be less than all the distances $d(x_i, x_j)$ with $i \ne j$. A set of diameter at most $r$ contains at most one $x_i$, so a cover needs at least $n$ sets, and $\mathcal{H}^0(s) \ge n$. If $s$ has exactly $n$ points, the cover by the singletons gives $\mathcal{H}^0_r(s) \le n$ for each $r$. $\square$

**Theorem 6 (Length on the line).** On $\mathbb{R}$, the measure $\mathcal{H}^1$ is the Lebesgue measure $\lambda$.

*Proof.* First, $\lambda \le \mathcal{H}^1_r$ on all sets, for each $r > 0$. Let $(t_n)$ be a cover of $A$ by sets of diameter at most $r$. A nonempty $t_n$ lies in the closed interval $I_n$ from $\inf t_n$ to $\sup t_n$, whose length is $\operatorname{diam} t_n$. So $\lambda(A) \le \sum_n \lambda(I_n) = \sum_n m_1(t_n)$, and $\lambda(A) \le \mathcal{H}^1_r(A)$.

Second, $\mathcal{H}^1((0, 1]) \le 1$. For $r > 0$, choose $k$ with $1/k \le r$. The intervals $((j-1)/k, j/k]$ with $1 \le j \le k$ cover $(0, 1]$ and have diameter $1/k$. So $\mathcal{H}^1_r((0, 1]) \le 1$.

Now $\mathcal{H}^1$ is a Borel measure by Theorem 3. It is translation invariant, since translations are isometries. It is finite on compact sets: a compact set lies in a finite union of translates of $(0, 1]$. Theorem 1 of Section 2 with $n = 1$ gives $\mathcal{H}^1 = c \lambda$ with $c = \mathcal{H}^1((0, 1])$. The two steps give $1 = \lambda((0, 1]) \le c \le 1$. $\square$

### Examples

**Example (a segment in the plane).** Let $S$ be the segment from $x$ to $y$ in $\mathbb{R}^2$ with the Euclidean distance, and $\ell = |y - x|$. The map $u \mapsto x + u (y - x)/\ell$ is an isometry from $[0, \ell]$ onto $S$. By the isometry property and Theorem 6, $\mathcal{H}^1(S) = \lambda([0, \ell]) = \ell$. By Theorem 4, $\mathcal{H}^2(S) = 0$, which agrees with $\lambda_2(S) = 0$. Mathlib states the first fact in every real normed space as `MeasureTheory.hausdorffMeasure_segment`.

**Example (the Cantor set).** Let $C$ be the Cantor set of Section 1 and $s = \log 2 / \log 3$, so $3^{s} = 2$. At step $n$ the construction leaves $2^n$ closed intervals of length $3^{-n}$ that cover $C$, and
$$\sum m_s(t) = 2^n \cdot 3^{-ns} = 2^n \cdot 2^{-n} = 1.$$
As $3^{-n} \to 0$, this gives $\mathcal{H}^s(C) \le 1$, and by Theorem 4, $\mathcal{H}^d(C) = 0$ for each $d > s$. In particular $\mathcal{H}^1(C) = \lambda(C) = 0$. The lower bound $\mathcal{H}^s(C) > 0$ is also true, but it needs a more careful argument.

**Example (the Lebesgue outer measure is metric).** Let $\lambda^*$ be the Lebesgue outer measure on $\mathbb{R}$, the infimum of $\sum_n (b_n - a_n)$ over the covers of a set by intervals $(a_n, b_n]$. Let $\operatorname{dist}(s, t) = \delta > 0$. An interval $(a, b]$ is a disjoint union of finitely many intervals of length less than $\delta$ with the same total length, so the infimum can use only intervals of length less than $\delta$. Such an interval does not meet both $s$ and $t$, because two of its points are at distance less than $\delta$. So a cover of $s \cup t$ splits into a cover of $s$ and a cover of $t$, and $\lambda^*(s) + \lambda^*(t) \le \lambda^*(s \cup t)$. Subadditivity gives the equality. Theorem 3 then gives again the result of Section 1: each Borel set of $\mathbb{R}$ is Lebesgue measurable.

**Example (counting measure).** By Proposition 5, $\mathcal{H}^0$ on $\mathbb{R}$ is the counting measure. It is not σ-finite, because each set of finite measure is finite and $\mathbb{R}$ is uncountable. So a Hausdorff measure need not be σ-finite, and the uniqueness theorems for σ-finite measures of Chapter 2 do not apply to it.

**Counterexample (a fixed $r$ is not enough).** On $\mathbb{R}$, take $d = 0$ and $r = 1$. Then $\mathcal{H}^0_1(s)$ is the least number of sets of diameter at most $1$ that cover $s$. For $s = [0, \tfrac12]$ and $t = (\tfrac12, 1]$, $\mathcal{H}^0_1(s \cup t) = 1$, but $\mathcal{H}^0_1(s) + \mathcal{H}^0_1(t) = 2$. So $\mathcal{H}^0_1$ is not additive on disjoint Borel sets, and the interval $s$ is not Carathéodory measurable for it. The limit in $r$ makes the outer measure metric.

### The library around it

Mathlib builds $\mathcal{H}^d$ in two steps, as in Section 4. The outer measure `MeasureTheory.OuterMeasure.mkMetric'` takes a function on sets and forms the limit of Lemma 1, and `MeasureTheory.OuterMeasure.mkMetric'_isMetric` is Lemma 2. Theorem 3 is `MeasureTheory.OuterMeasure.IsMetric.borel_le_caratheodory`, stated as an inequality of σ-algebras: `borel X ≤ μ.caratheodory`. Then `MeasureTheory.Measure.mkMetric` turns the outer measure into a measure on the Borel σ-algebra, and `hausdorffMeasure d` is `mkMetric` for $t \mapsto t^d$.

The convention of the definition, $m_d(\emptyset) = 0$ also for $d = 0$, is the one of Mathlib, and `MeasureTheory.Measure.hausdorffMeasure_zero_singleton` gives $\mathcal{H}^0(\{x\}) = 1$. The monotonicity in $d$ is `MeasureTheory.Measure.hausdorffMeasure_mono`, Theorem 4 is `MeasureTheory.Measure.hausdorffMeasure_zero_or_top`, and the bound for sets with at most one point is `MeasureTheory.Measure.hausdorffMeasure_le_one_of_subsingleton`. Theorem 6 is `MeasureTheory.hausdorffMeasure_real`, written as `μH[1] = volume`. Mathlib does not use the normalizing constant of some textbooks, so $\mathcal{H}^n$ on $\mathbb{R}^n$ with the sup distance is the Lebesgue measure (`MeasureTheory.hausdorffMeasure_pi_real`), and with the Euclidean distance it is a multiple of it for $n \ge 2$.

Common errors of a learner:

- Using `μH[d]` on `ℝ × ℝ` and expecting the Euclidean value. The product carries the sup distance, so `μH[1]` of a diagonal segment uses the sup length.
- Expecting `μH[d]` to be σ-finite. For $d$ less than the dimension of the space it is not, so lemmas with `[SigmaFinite μ]` do not apply.

### Exercises

1. (A) Show that $\mathcal{H}^d(\emptyset) = 0$ and that $\mathcal{H}^d(s) = 0$ for each countable $s$ when $d > 0$.
2. (A) Use Theorem 6 to compute $\mathcal{H}^1(\mathbb{Q})$ and $\mathcal{H}^1([0, 2] \cup [5, 6])$.
3. (B) Let $f : X \to Y$ be Lipschitz with constant $K$. Show that $\mathcal{H}^d(f(s)) \le K^d \mathcal{H}^d(s)$ for $d \ge 0$.
4. (B) Show that $\mathcal{H}^d(\mathbb{R}) = \infty$ for $0 \le d < 1$ and $\mathcal{H}^d(\mathbb{R}) = 0$ for $d > 1$.
5. (B) Let $\mu$ be the counting measure on a metric space, as an outer measure. Show that it is metric, and check Theorem 3 for it directly.
6. (B) In the proof of Theorem 3, explain why the sets $R_k$ and $R_{k+1}$ need not be at positive distance, and why the proof splits the indices by parity.
7. (C) Show that the Cantor set has $\mathcal{H}^s(C) > 0$ for $s = \log 2 / \log 3$. *Hint:* let $\nu$ be the probability measure on $C$ that gives each interval of step $n$ the value $2^{-n}$. Show that $\nu(I) \le 4 (\operatorname{diam} I)^s$ for each interval $I$, and compare with a cover.

### Notes and history

The measures carry the name of Felix Hausdorff, and the construction by covers of small diameter uses the outer measures of Carathéodory. The theorem that metric outer measures make the Borel sets measurable is the criterion of Carathéodory, and it is the standard route from an outer measure on a metric space to a Borel measure.

### Reference

<?reference?>
