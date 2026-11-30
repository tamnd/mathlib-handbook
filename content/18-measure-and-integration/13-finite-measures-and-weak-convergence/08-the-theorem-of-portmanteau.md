---
title: The theorem of Portmanteau
kind: theory
modules:
  - Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
  - Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
  - Mathlib.MeasureTheory.Measure.Portmanteau
  - Mathlib.MeasureTheory.Measure.FiniteMeasure
  - Mathlib.MeasureTheory.Measure.ProbabilityMeasure
explains:
  E3: [MeasureTheory.FiniteMeasure.limsup_measure_closed_le_of_tendsto, MeasureTheory.tendsto_measure_of_null_frontier]
  E2: [IsClosed.apprSeq, HasOuterApproxClosed.tendsto_lintegral_apprSeq, MeasureTheory.limsup_measure_closed_le_iff_liminf_measure_open_ge, MeasureTheory.limsup_measure_closed_le_of_forall_tendsto_measure, MeasureTheory.FiniteMeasure.t2Space, MeasureTheory.ProbabilityMeasure.t2Space, MeasureTheory.tendsto_of_forall_isCompact_of_isTightMeasureSet, IsPiSystem.tendsto_probabilityMeasure_of_tendsto_of_mem, Measure.ext_of_integral_prod_mul_prod_boundedContinuousFunction]
  E1: auto
lower:
  IsClosed.apprSeq: "the chosen sequence of the class HasOuterApproxClosed, a tool in the proof of MeasureTheory.FiniteMeasure.limsup_measure_closed_le_of_tendsto"
  HasOuterApproxClosed.tendsto_lintegral_apprSeq: "a technical step of the proof of MeasureTheory.FiniteMeasure.limsup_measure_closed_le_of_tendsto, from the bounded convergence theorem"
  MeasureTheory.limsup_measure_closed_le_iff_liminf_measure_open_ge: "one implication of the theorem of Portmanteau, by complements, between MeasureTheory.FiniteMeasure.limsup_measure_closed_le_of_tendsto and MeasureTheory.tendsto_measure_of_null_frontier"
  MeasureTheory.limsup_measure_closed_le_of_forall_tendsto_measure: "the converse of MeasureTheory.tendsto_measure_of_null_frontier, one implication of the theorem of Portmanteau on a pseudometrizable space"
  MeasureTheory.FiniteMeasure.t2Space: "the API of the weak topology: limits are unique, a consequence of MeasureTheory.ext_of_forall_lintegral_eq_of_IsFiniteMeasure"
  MeasureTheory.ProbabilityMeasure.t2Space: "the form for probability measures of MeasureTheory.FiniteMeasure.t2Space"
  MeasureTheory.tendsto_of_forall_isCompact_of_isTightMeasureSet: "a variant of MeasureTheory.tendsto_of_forall_isOpen_le_liminf for tight families, with compact sets in place of closed sets"
  IsPiSystem.tendsto_probabilityMeasure_of_tendsto_of_mem: "a practical criterion of convergence that reduces to MeasureTheory.tendsto_of_forall_isOpen_le_liminf"
  Measure.ext_of_integral_prod_mul_prod_boundedContinuousFunction: "the form for finite products of spaces of Measure.ext_of_integral_mul_boundedContinuousFunction"
families: []
requires: [V13, V18.C01, V18.C04, V18.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The theorem of Portmanteau

### Overview

Section 5 defines weak convergence of finite measures by the integrals of bounded continuous functions. This definition is good for proofs, but a student often wants to know what happens to the measure of a set. The theorem of Portmanteau answers this question. For probability measures $\mu_i$ and $\mu$ on a metric space and a sequence or a countably generated filter, these conditions are equivalent:

- (T) $\mu_i \to \mu$ weakly;
- (C) $\limsup \mu_i(F) \le \mu(F)$ for every closed set $F$;
- (O) $\mu(G) \le \liminf \mu_i(G)$ for every open set $G$;
- (B) $\mu_i(E) \to \mu(E)$ for every set $E$ with $\mu(\partial E) = 0$.

This section proves (T) to (C), (C) if and only if (O), (O) to (B) and (B) to (C). The step from (O) to (T) is the proposition of Section 2 on open sets. The two theorems of the section are the step (T) to (C), which needs a sequence of continuous functions that approximate the indicator of a closed set from above, and the step (O) to (B), which is the form of the theorem that a student uses most. The section also proves that the weak topology is Hausdorff, and gives two practical criteria of convergence: one for tight families and one with a π-system.

The examples show why the inequalities in (C) and (O) can be strict, and why (B) needs the hypothesis on the boundary.

### Definitions

The space $\Omega$ has the outer approximation property of Section 2: every closed set $F$ has a sequence of bounded continuous functions $f_n : \Omega \to [0, 1]$ with $f_n = 1$ on $F$ and $f_n \to \mathbf{1}_F$ pointwise.

**Definition (Approximating sequence).** For a closed set $F$ in a space with the outer approximation property, the *approximating sequence* of $F$ is one chosen sequence $(f_n)$ of functions in $C_b(\Omega, \mathbb{R}_{\ge 0})$ with these properties. It turns a statement about the measure of $F$ into a statement about integrals of test functions, where weak convergence applies.

::: mathlib
`IsClosed.apprSeq` · `Mathlib.MeasureTheory.Measure.HasOuterApproxClosed`

For `hF : IsClosed F`, the term `hF.apprSeq n` is a bounded continuous function with values in `ℝ≥0`. Its properties are `HasOuterApproxClosed.apprSeq_apply_le_one`, `HasOuterApproxClosed.apprSeq_apply_eq_one` and `HasOuterApproxClosed.tendsto_apprSeq`.

<?decl IsClosed.apprSeq?>
:::

**Example (A metric space).** In a metric space, the functions $f_n(x) = \max(0, 1 - (n + 1) \, d(x, F))$ form an approximating sequence of a closed set $F$. They are Lipschitz, with values in $[0, 1]$, and equal to $1$ on $F$. For $x \notin F$, $d(x, F) > 0$ because $F$ is closed, so $f_n(x) = 0$ for $n + 1 > 1 / d(x, F)$.

**Example (A single point).** On $\mathbb{R}$ with $F = \{0\}$, the function $f_n$ is the tent of height $1$ on the interval $(-\frac{1}{n + 1}, \frac{1}{n + 1})$. For Lebesgue measure restricted to $[0, 1]$, $\int f_n \, d\lambda = \frac{1}{2(n + 1)}$, which tends to $\lambda(\{0\}) = 0$.

**Definition (Continuity set).** Let $\mu$ be a measure on a topological space. A set $E$ is a *continuity set* of $\mu$ if $\mu(\partial E) = 0$, where $\partial E = \overline{E} \setminus E^\circ$ is the boundary of $E$. Condition (B) asks for convergence only on these sets.

**Example (Intervals).** For a measure $\mu$ on $\mathbb{R}$, the interval $(-\infty, x]$ has the boundary $\{x\}$. So it is a continuity set of $\mu$ if and only if $\mu(\{x\}) = 0$, that is, if the distribution function $x \mapsto \mu((-\infty, x])$ is continuous at $x$. This is the origin of the name.

**Example (The rationals).** For Lebesgue measure $\lambda$ on $[0, 1]$, the set $\mathbb{Q} \cap [0, 1]$ has the boundary $[0, 1]$, of measure $1$. So it is not a continuity set of $\lambda$, though $\lambda(\mathbb{Q} \cap [0, 1]) = 0$.

### Theorems and proofs

In this part, the open sets of $\Omega$ are measurable, and $L$ is a filter on an index set $I$.

**Lemma.** Let $\Omega$ have the outer approximation property, let $\mu$ be a finite measure on $\Omega$, and let $(f_n)$ be the approximating sequence of a closed set $F$. Then $\int f_n \, d\mu \to \mu(F)$.

*Proof.* The functions $f_n$ are bounded by the constant $1$, which is integrable for the finite measure $\mu$, and $f_n \to \mathbf{1}_F$ pointwise. The bounded convergence theorem of Section 5 gives $\int f_n \, d\mu \to \int \mathbf{1}_F \, d\mu = \mu(F)$. $\square$

- `HasOuterApproxClosed.tendsto_lintegral_apprSeq`: for a finite measure `μ`, the lower integrals of `hF.apprSeq n` tend to `μ F`.

**Theorem (Closed sets).** Let $\Omega$ have the outer approximation property, and let $\mu_i \to \mu$ in $M_f(\Omega)$ along $L$. Then for every closed set $F \subseteq \Omega$,
$$\limsup_{L} \mu_i(F) \le \mu(F).$$

*Proof.* Let $(f_n)$ be the approximating sequence of $F$. Fix $n$. Since $f_n = 1$ on $F$ and $f_n \ge 0$, $\mathbf{1}_F \le f_n$, so $\mu_i(F) \le \int f_n \, d\mu_i$ for every $i$. The function $f_n$ is in $C_b(\Omega, \mathbb{R}_{\ge 0})$, so the definition of the weak topology gives $\int f_n \, d\mu_i \to \int f_n \, d\mu$ along $L$. Hence
$$\limsup_{L} \mu_i(F) \le \lim_{L} \int f_n \, d\mu_i = \int f_n \, d\mu.$$
This holds for every $n$. The left side does not depend on $n$, and the lemma gives $\int f_n \, d\mu \to \mu(F)$ as $n \to \infty$. So $\limsup_{L} \mu_i(F) \le \mu(F)$. $\square$

::: mathlib
`MeasureTheory.FiniteMeasure.limsup_measure_closed_le_of_tendsto` · `Mathlib.MeasureTheory.Measure.Portmanteau`

The statement for finite measures along any filter, with the values of the measures in `ℝ≥0∞`. The class `HasOuterApproxClosed` gives the approximating sequence, and the form for probability measures is `MeasureTheory.ProbabilityMeasure.limsup_measure_closed_le_of_tendsto`.

<?decl MeasureTheory.FiniteMeasure.limsup_measure_closed_le_of_tendsto?>
:::

The theorem uses only one half of each convergence: the upper bound $\mathbf{1}_F \le f_n$. So the inequality can be strict, and the example of point masses below shows that it often is.

**Proposition.** Let $\mu_i$ and $\mu$ be probability measures. Then (C) holds if and only if (O) holds: $\limsup_L \mu_i(F) \le \mu(F)$ for every closed $F$ if and only if $\mu(G) \le \liminf_L \mu_i(G)$ for every open $G$.

*Proof.* The complement of an open set $G$ is a closed set $F$, and conversely. For probability measures, $\nu(G) = 1 - \nu(F)$ for every $\nu$. The map $t \mapsto 1 - t$ reverses the order of $[0, 1]$, so $\liminf_L \mu_i(G) = 1 - \limsup_L \mu_i(F)$. So $\mu(G) \le \liminf_L \mu_i(G)$ if and only if $\limsup_L \mu_i(F) \le \mu(F)$. $\square$

- `MeasureTheory.limsup_measure_closed_le_iff_liminf_measure_open_ge`: for probability measures, the inequality for all closed sets is equivalent to the inequality for all open sets.

**Theorem (Continuity sets).** Let $\mu_i$ and $\mu$ be probability measures with $\mu(G) \le \liminf_L \mu_i(G)$ for every open set $G$. Then
$$\mu_i(E) \to \mu(E) \quad \text{along } L$$
for every set $E \subseteq \Omega$ with $\mu(\partial E) = 0$.

*Proof.* Let $E^\circ$ be the interior and $\overline{E}$ the closure of $E$. Then $E^\circ \subseteq E \subseteq \overline{E}$ and $\overline{E} = E^\circ \cup \partial E$. So
$$\mu(E^\circ) \le \mu(E) \le \mu(\overline{E}) \le \mu(E^\circ) + \mu(\partial E) = \mu(E^\circ),$$
and the three numbers $\mu(E^\circ)$, $\mu(E)$ and $\mu(\overline{E})$ are equal. The set $E^\circ$ is open, so the hypothesis gives
$$\mu(E) = \mu(E^\circ) \le \liminf_L \mu_i(E^\circ) \le \liminf_L \mu_i(E).$$
The proposition above turns the hypothesis into (C). The set $\overline{E}$ is closed, so
$$\limsup_L \mu_i(E) \le \limsup_L \mu_i(\overline{E}) \le \mu(\overline{E}) = \mu(E).$$
So $\limsup_L \mu_i(E) \le \mu(E) \le \liminf_L \mu_i(E)$. The liminf is at most the limsup, so the two are equal to $\mu(E)$, and this is the convergence $\mu_i(E) \to \mu(E)$ in $[0, 1]$. $\square$

::: mathlib
`MeasureTheory.tendsto_measure_of_null_frontier` · `Mathlib.MeasureTheory.Measure.Portmanteau`

The measures are of type `Measure Ω` with instances `MeasureTheory.IsProbabilityMeasure`, and the set $E$ need not be measurable. With the theorem on closed sets, it gives `MeasureTheory.ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto`: weak convergence implies convergence on continuity sets.

<?decl MeasureTheory.tendsto_measure_of_null_frontier?>
:::

**Proposition.** Let $\Omega$ be pseudometrizable, let $\mu$ be a finite measure and $\mu_i$ measures on $\Omega$. If $\mu_i(E) \to \mu(E)$ along $L$ for every measurable continuity set $E$ of $\mu$, then $\limsup_L \mu_i(F) \le \mu(F)$ for every closed $F$.

*Proof.* Fix a metric $d$ that gives the topology, and let $F_r = \{x : d(x, F) < r\}$. The boundary of $F_r$ is in the sphere $\{x : d(x, F) = r\}$, and these spheres are disjoint for different $r$. A finite measure has at most countably many disjoint sets of positive measure, so there are $r_n \downarrow 0$ with $\mu(\partial F_{r_n}) = 0$. Then $\limsup_L \mu_i(F) \le \lim_L \mu_i(F_{r_n}) = \mu(F_{r_n})$ for every $n$. The sets $F_{r_n}$ decrease to $F$, since $F$ is closed, and $\mu$ is finite, so $\mu(F_{r_n}) \to \mu(F)$. $\square$

- `MeasureTheory.limsup_measure_closed_le_of_forall_tendsto_measure`: on a pseudometrizable space, convergence on the measurable continuity sets of a finite `μ` gives the inequality for closed sets.

With the proposition on open sets of Section 2, the four conditions (T), (C), (O) and (B) are equivalent for probability measures on a pseudometrizable space, along a countably generated filter.

**Corollary (Hausdorff property).** Let $\Omega$ have the outer approximation property and the Borel σ-algebra. Then $M_f(\Omega)$ and $P(\Omega)$ are Hausdorff spaces. So a family of finite measures has at most one weak limit.

*Proof.* Let $\mu \ne \nu$ be finite measures. The uniqueness proposition of Section 2 gives $f \in C_b(\Omega, \mathbb{R}_{\ge 0})$ with $\int f \, d\mu \ne \int f \, d\nu$. The map $\rho \mapsto \int f \, d\rho$ is continuous from $M_f(\Omega)$ to the Hausdorff space $[0, \infty)$. The preimages of two disjoint neighborhoods of the two values are disjoint neighborhoods of $\mu$ and $\nu$. A subspace of a Hausdorff space is Hausdorff, so this holds for $P(\Omega)$ too. $\square$

- `MeasureTheory.FiniteMeasure.t2Space`: the instance `T2Space (FiniteMeasure Ω)` under `HasOuterApproxClosed Ω` and `BorelSpace Ω`.
- `MeasureTheory.ProbabilityMeasure.t2Space`: the same instance for `ProbabilityMeasure Ω`.

**Proposition (Tight families).** Let $\mu_i$ and $\mu$ be probability measures, let $L$ be countably generated, and let the set $\{\mu_i : i \in I\}$ be tight. If $\limsup_L \mu_i(K) \le \mu(K)$ for every compact set $K$, then $\mu_i \to \mu$ along $L$.

*Proof.* Let $F$ be closed and $\varepsilon > 0$. Tightness gives a compact $K$ with $\mu_i(\Omega \setminus K) \le \varepsilon$ for every $i$. The set $F \cap K$ is a closed subset of the compact set $K$, so it is compact. Then $\mu_i(F) \le \mu_i(F \cap K) + \varepsilon$, so $\limsup_L \mu_i(F) \le \mu(F \cap K) + \varepsilon \le \mu(F) + \varepsilon$. This is (C), and (C) gives (O) by the proposition above, then (T) by the proposition on open sets of Section 2. $\square$

- `MeasureTheory.tendsto_of_forall_isCompact_of_isTightMeasureSet`: for a tight family of probability measures along a countably generated filter, the inequality on compact sets gives weak convergence.

**Proposition (Convergence on a π-system).** Let $\Omega$ be second countable, and let $S$ be a π-system of measurable sets such that every open set $G$ contains, for each $x \in G$, a set $s \in S$ that is a neighborhood of $x$. Let $\mu_i$ and $\mu$ be probability measures, with $L$ countably generated. If $\mu_i(s) \to \mu(s)$ for every $s \in S$, then $\mu_i \to \mu$.

*Proof.* Let $G$ be open. The interiors of the sets $s \subseteq G$ in $S$ cover $G$, and a second countable space is Lindelöf, so $G = \bigcup_k s_k$ for a sequence in $S$. The inclusion and exclusion formula writes $\nu(s_1 \cup \dots \cup s_m)$ with the values of $\nu$ on the intersections of the $s_k$, which are in $S$. So $\mu_i(s_1 \cup \dots \cup s_m) \to \mu(s_1 \cup \dots \cup s_m)$ for each $m$. For $\varepsilon > 0$, choose $m$ with $\mu(s_1 \cup \dots \cup s_m) \ge \mu(G) - \varepsilon$; then $\liminf_L \mu_i(G) \ge \mu(G) - \varepsilon$. This is (O), and Section 2 gives $\mu_i \to \mu$. $\square$

- `IsPiSystem.tendsto_probabilityMeasure_of_tendsto_of_mem`: the criterion on a second countable space, with the hypothesis that each open set contains a set of $S$ that is a neighborhood of each of its points.

**Proposition (Finite products).** Let $X_1, \dots, X_m$ and $Y_1, \dots, Y_k$ have the outer approximation property and the Borel σ-algebras, and let $\mu$ and $\nu$ be finite measures on $(\prod_a X_a) \times (\prod_b Y_b)$. If $\mu$ and $\nu$ have the same integrals of all functions $(x, y) \mapsto \prod_a f_a(x_a) \prod_b g_b(y_b)$ with $f_a$ and $g_b$ real, bounded and continuous, then $\mu = \nu$.

*Proof.* Take closed sets $F_a \subseteq X_a$ and $G_b \subseteq Y_b$ and their approximating sequences. The products of the $n$th terms have values in $[0, 1]$ and tend to the indicator of the box $\prod_a F_a \times \prod_b G_b$. Bounded convergence gives the same measure of each box for $\mu$ and $\nu$. The boxes with closed sides form a π-system that contains the whole space and generates the product σ-algebra, so the uniqueness theorem of Chapter 1 gives $\mu = \nu$. $\square$

- `Measure.ext_of_integral_prod_mul_prod_boundedContinuousFunction`: the uniqueness on a product of two finite products of spaces, from the integrals of products of bounded continuous functions.

### Examples

**Example (Point masses).** Let $\mu_n = \delta_{1/n}$ and $\mu = \delta_0$ on $\mathbb{R}$. Then $\mu_n \to \mu$ by the example on point masses of Section 5. For the closed set $F = \{0\}$, $\mu_n(F) = 0$ and $\mu(F) = 1$, so the inequality of the theorem on closed sets is strict. For the open set $G = (0, 1)$, $\mu_n(G) = 1$ for $n \ge 2$ and $\mu(G) = 0$, so (O) is strict too. The set $E = (0, 1]$ has the boundary $\{0, 1\}$, with $\mu(\partial E) = 1$. Here $\mu_n(E) = 1$ and $\mu(E) = 0$, so the hypothesis on the boundary in the theorem on continuity sets is necessary.

**Example (Distribution functions).** Let $\mu_n$ be the normal law with mean $0$ and variance $\frac{1}{n}$, which tends to $\delta_0$ by an exercise of Section 5. For $x \ne 0$, the set $(-\infty, x]$ is a continuity set of $\delta_0$, so $\mu_n((-\infty, x]) \to \mathbf{1}_{[0, \infty)}(x)$. At $x = 0$, $\mu_n((-\infty, 0]) = \frac{1}{2}$ for every $n$, but $\delta_0((-\infty, 0]) = 1$. So the distribution functions converge at the points of continuity of the limit, and only there.

**Example (Discrete laws).** Let $\mu_n$ be the uniform probability measure on $\{\frac{1}{n}, \frac{2}{n}, \dots, 1\}$, and $\lambda$ Lebesgue measure on $[0, 1]$. For $0 \le a \le b \le 1$, the interval $[a, b]$ has $\lambda(\partial [a, b]) = 0$, and $\mu_n([a, b])$ is the number of $k$ with $a \le \frac{k}{n} \le b$ divided by $n$, which is between $b - a - \frac{1}{n}$ and $b - a + \frac{1}{n}$. So $\mu_n([a, b]) \to \lambda([a, b])$. The open intervals with rational ends and the empty set form a π-system $S$ that satisfies the hypothesis of the criterion with a π-system, so $\mu_n \to \lambda$. But $\mu_n(\mathbb{Q} \cap [0, 1]) = 1$ and $\lambda(\mathbb{Q} \cap [0, 1]) = 0$: the rationals are not a continuity set of $\lambda$.

### The library around it

The file `Mathlib.MeasureTheory.Measure.HasOuterApproxClosed` gives the approximating sequences and the uniqueness theorems of Section 2, and the inequality `HasOuterApproxClosed.measure_le_lintegral` is the bound $\mu(F) \le \int f_n \, d\mu$ of the proof of the theorem on closed sets. The class has an instance on every pseudometrizable space, with the thickened indicators of the first example.

The file `Mathlib.MeasureTheory.Measure.Portmanteau` proves the implications for finite measures where it can, and for probability measures where the proof uses complements. The open form of the theorem on closed sets is `MeasureTheory.ProbabilityMeasure.le_liminf_measure_open_of_tendsto`. The converse from open sets is `MeasureTheory.tendsto_of_forall_isOpen_le_liminf`, and the converse from closed sets is `MeasureTheory.tendsto_of_forall_isClosed_limsup_le`. The radii of the proof from continuity sets come from `MeasureTheory.exists_null_frontier_thickening`. For finite measures, the normalization of Section 1 reduces many statements to probability measures, through `MeasureTheory.FiniteMeasure.tendsto_normalize_iff_tendsto`.

### Exercises

1. (A) For $\mu_n = \delta_{1/n}$ and $\mu = \delta_0$, find all the closed sets $F \subseteq \mathbb{R}$ with $\limsup \mu_n(F) < \mu(F)$.
2. (A) Show that every interval $[a, b]$ is a continuity set of a measure on $\mathbb{R}$ with no atoms.
3. (B) Prove the theorem on closed sets for the sequence $\delta_{1/n}$ and $F = \{0\}$ directly with the functions $f_n(x) = \max(0, 1 - (n + 1) |x|)$, and compute $\int f_k \, d\delta_{1/n}$.
4. (B) Let $\mu_i \to \mu$ in $P(\Omega)$ on a metric space. Show that $\mu_i(E) \to \mu(E)$ for the open ball $E = B(x, r)$ whenever $\mu(\{y : d(x, y) = r\}) = 0$, with the theorem on continuity sets.
5. (B) Show that for every finite measure $\mu$ on a metric space and every point $x$, all but countably many balls $B(x, r)$ are continuity sets of $\mu$.
6. (B) Show by an example that the theorem on closed sets fails for finite measures if the closed sets are replaced by open sets.
7. (B) Let $\mu_n$ be the uniform probability measure on $[0, \frac{1}{n}]$. Show that $\mu_n \to \delta_0$, with the criterion with a π-system: take the open intervals with rational ends different from $0$. Explain why the end $0$ must be excluded.
8. (C) Show that the conditions (C) and (T) are not equivalent for finite measures: find finite measures $\mu_n$ and $\mu$ on a point with (C) but not (T).

### Notes and history

The theorem of Portmanteau is in every text on the convergence of probability measures, for example in Billingsley, *Convergence of probability measures*, Section 2, and in Dudley, *Real analysis and probability*, Section 11.1. The name is the word for a large travelling bag: the theorem holds many equivalent conditions. Some texts add conditions with Lipschitz functions or with bounded uniformly continuous functions; Section 2 gives the form with Lipschitz functions. Mathlib states most implications along a filter, and the converse directions need a countably generated filter because their proofs use the lemma of Fatou.

### Reference

<?reference?>
