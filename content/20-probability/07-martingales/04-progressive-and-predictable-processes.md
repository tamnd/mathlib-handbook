---
title: Progressive and predictable processes
kind: theory
modules:
  - Mathlib.Probability.Process.Adapted
  - Mathlib.Probability.Process.Predictable
  - Mathlib.Probability.Process.Filtration
  - Mathlib.Probability.Process.Stopping
explains:
  E3: [MeasureTheory.IsProgressive, MeasureTheory.Filtration.predictable, MeasureTheory.StronglyAdapted.isStronglyProgressive_of_continuous]
  E2: [MeasureTheory.IsStronglyPredictable.iff_measurable_add_one, MeasureTheory.IsStronglyPredictable.isStronglyProgressive, MeasureTheory.IsStronglyProgressive.stoppedProcess, MeasureTheory.memLp_stoppedProcess, MeasureTheory.Filtration.rightCont, MeasureTheory.Filtration.IsRightContinuous, MeasureTheory.Filtration.IsComplete, MeasureTheory.Filtration.instCompleteLattice, MeasureTheory.SigmaFiniteFiltration]
  E1: auto
lower:
  MeasureTheory.IsStronglyPredictable.iff_measurable_add_one: "the description of Filtration.predictable on the time set of the natural numbers, which recovers the definition of Section 1"
  MeasureTheory.IsStronglyPredictable.isStronglyProgressive: "the inclusion of Filtration.predictable in the progressive structure of IsProgressive, a check on the generating sets"
  MeasureTheory.IsStronglyProgressive.stoppedProcess: "the stability of IsStronglyProgressive under stopping, a composition with a measurable map"
  MeasureTheory.memLp_stoppedProcess: "the integrability of stoppedProcess in discrete time, a finite sum of indicators times the process"
  MeasureTheory.Filtration.rightCont: "the right limit of a Filtration, a construction used to state IsRightContinuous"
  MeasureTheory.Filtration.IsRightContinuous: "one half of the usual conditions on a Filtration, used by IsStoppingTime.biInf"
  MeasureTheory.Filtration.IsComplete: "the other half of the usual conditions on a Filtration, a hypothesis on null sets"
  MeasureTheory.Filtration.instCompleteLattice: "the pointwise lattice structure on Filtration, with suprema and infima time by time"
  MeasureTheory.SigmaFiniteFiltration: "a hypothesis class that makes the conditional expectations of a Filtration exist, automatic for a finite measure"
families: []
requires: [V03, V13, V15, V18, V20.C01, V20.C02, V20.C03, V20.C04, V20.C05, V20.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Progressive and predictable processes

### Overview

In discrete time, an adapted process is all that the theory of Sections 1 to 3 needs. In continuous time, adaptedness is too weak. The value $X_\tau$ at a stopping time, the integral $\int_0^t X_s\, ds$ and the hitting times need the joint measurability of $(s, \omega) \mapsto X_s(\omega)$, with the information of time $t$ for the times $s \le t$. This is progressive measurability. A stronger notion, predictability, describes the processes whose value at time $t$ is known just before $t$: the strategies of a player and the integrands of a stochastic integral.

This section defines both notions, proves that an adapted process with continuous paths is progressive, and proves that predictable processes are progressive and that stopping keeps progressive processes progressive. It also states the conditions that the continuous time theory puts on a filtration: right continuity and completeness, the *usual conditions*, and the σ-finiteness that the conditional expectations need.

### Definitions

Let $I$ be a time set with a preorder and a σ-algebra, for example $\mathbb{N}$ or $[0, \infty)$ with the Borel σ-algebra. For $i \in I$, let $I_{\le i} = \{j \in I : j \le i\}$ with the induced σ-algebra. Let $(\mathcal{F}_i)$ be a filtration on $(\Omega, \mathcal{F})$ and $X = (X_j)_{j \in I}$ a process with values in a measurable space $E$.

**Definition (Progressive process).** The process $X$ is *progressive*, or *progressively measurable*, if for each $i \in I$ the map
$$I_{\le i} \times \Omega \to E, \qquad (j, \omega) \mapsto X_j(\omega)$$
is measurable for the product of the σ-algebra of $I_{\le i}$ and $\mathcal{F}_i$.

::: mathlib
`MeasureTheory.IsProgressive` · `Mathlib.Probability.Process.Adapted`

`IsProgressive f u` says `∀ i, Measurable[Subtype.instMeasurableSpace.prod (f i)] fun p : Set.Iic i × Ω ↦ u p.1 p.2`. The form with strong measurability, for a topological codomain, is `IsStronglyProgressive` of Section 1. The two agree for a second countable pseudometrizable Borel codomain such as $\mathbb{R}$: `IsProgressive.isStronglyProgressive` and `IsStronglyProgressive.isProgressive`.

<?decl MeasureTheory.IsProgressive?>
:::

The section of the map at $j = i$ is $X_i$, so a progressive process is adapted (`IsProgressive.adapted`). The examples below show that the converse fails in general, and the theorem below shows that it holds for continuous paths.

Now let $I$ be linearly ordered with a least element $\bot$, for example $\mathbb{N}$ or $[0, \infty)$.

**Definition (Predictable σ-algebra).** The *predictable σ-algebra* of $(\mathcal{F}_i)$ is the σ-algebra on $I \times \Omega$ generated by the sets
$$\{\bot\} \times A \quad (A \in \mathcal{F}_\bot), \qquad (i, \infty) \times A \quad (i \in I,\ A \in \mathcal{F}_i),$$
where $(i, \infty) = \{j \in I : j > i\}$. A process is *predictable* if $(j, \omega) \mapsto X_j(\omega)$ is measurable for it.

::: mathlib
`MeasureTheory.Filtration.predictable` · `Mathlib.Probability.Process.Predictable`

`𝓕.predictable : MeasurableSpace (ι × Ω)` is `generateFrom` of the two families of the text, with `Set.Ioi i ×ˢ A`. The lemmas `measurableSet_predictable_singleton_bot_prod`, `measurableSet_predictable_Ioi_prod` and `measurableSet_predictable_Ioc_prod` give its basic sets. `IsStronglyPredictable 𝓕 u` of Section 1 is `StronglyMeasurable[𝓕.predictable] (uncurry u)`.

<?decl MeasureTheory.Filtration.predictable?>
:::

A set $(i, \infty) \times A$ with $A \in \mathcal{F}_i$ is the event "after time $i$, and $A$ happened by time $i$". So a predictable process is a process whose value at time $j$ is determined by the information strictly before $j$.

**Definition (Usual conditions).** The *right limit* of $(\mathcal{F}_i)$ is the filtration $\mathcal{F}_{i+} = \bigcap_{j > i} \mathcal{F}_j$ at the times $i$ that are limits of later times, and $\mathcal{F}_{i+} = \mathcal{F}_i$ at the other times. The filtration is *right-continuous* if $\mathcal{F}_{i+} = \mathcal{F}_i$ for each $i$. It is *complete* for a measure $\mu$ if each set $s$ with $\mu(s) = 0$ is in $\mathcal{F}_i$ for each $i$. A filtration that is right-continuous and complete satisfies the *usual conditions*.

In Mathlib these are `Filtration.rightCont`, with the notation `𝓕₊`, the class `Filtration.IsRightContinuous` with the field `RC : 𝓕₊ ≤ 𝓕`, and the class `Filtration.IsComplete 𝓕 μ` with the field `measurableSet_of_null`.

**Definition (σ-finite filtration).** A filtration is *σ-finite* for $\mu$ if the restriction of $\mu$ to $\mathcal{F}_i$ is σ-finite for each $i$.

This is the class `SigmaFiniteFiltration μ 𝓕`. The conditional expectation $E[X \mid \mathcal{F}_i]$ of Chapter 6 needs it, and the instance `IsFiniteMeasure.sigmaFiniteFiltration` provides it for each finite measure.

### Theorems and proofs

**Theorem (Continuous adapted processes are progressive).** Let $I$ be metrizable and second countable, with its Borel σ-algebra, and let $E$ be a metrizable space. Let $X$ be adapted, with strongly measurable $X_j$, and with continuous paths $j \mapsto X_j(\omega)$ for each $\omega$. Then $X$ is progressive, in the strongly measurable form.

::: mathlib
`MeasureTheory.StronglyAdapted.isStronglyProgressive_of_continuous` · `Mathlib.Probability.Process.Adapted`

For `StronglyAdapted f u` and `∀ ω, Continuous fun i ↦ u i ω`: `IsStronglyProgressive f u`. The time set is `MetrizableSpace`, `SecondCountableTopology` and `OpensMeasurableSpace`, and the codomain is `PseudoMetrizableSpace`. The proof works on each `Set.Iic i`, as in the text.

<?decl MeasureTheory.StronglyAdapted.isStronglyProgressive_of_continuous?>
:::

*Proof.* Fix $i \in I$ and put $T = I_{\le i}$, with the induced topology and its Borel σ-algebra. Let $v(j, \omega) = X_j(\omega)$ on $T \times \Omega$. The claim is that $v$ is strongly measurable for the product of the Borel σ-algebra of $T$ and $\mathcal{F}_i$.

The space $T$ is a subspace of a metrizable second countable space, so it has a metric $d$ and a dense sequence $(d_k)_{k \ge 1}$. It is not empty, because $i \in T$. For $n \ge 1$ and $j \in T$, let $t_n(j) = d_k$ for the smallest $k \le n$ with $d(j, d_k) = \min_{l \le n} d(j, d_l)$. The set $\{t_n = d_k\}$ is the set of $j$ with $d(j, d_k) < d(j, d_l)$ for $l < k$ and $d(j, d_k) \le d(j, d_l)$ for $k < l \le n$. The maps $j \mapsto d(j, d_l)$ are continuous, so these $n$ sets are Borel, and they form a partition of $T$.

Put $U_n(j, \omega) = X_{t_n(j)}(\omega)$. On the piece $\{t_n = d_k\} \times \Omega$, $U_n$ is $(j, \omega) \mapsto X_{d_k}(\omega)$. Since $d_k \le i$, the variable $X_{d_k}$ is strongly measurable for $\mathcal{F}_{d_k} \subseteq \mathcal{F}_i$, so it is a pointwise limit of $\mathcal{F}_i$-simple functions $s^k_m$. The functions equal to $s^k_m$ on $\{t_n = d_k\} \times \Omega$ for each $k \le n$ are simple for the product σ-algebra, and they converge to $U_n$. So $U_n$ is strongly measurable for the product σ-algebra.

Now fix $(j, \omega)$ and $\varepsilon > 0$. By density there is $k$ with $d(j, d_k) < \varepsilon$, and for $n \ge k$ the choice of $t_n(j)$ gives $d(j, t_n(j)) \le d(j, d_k) < \varepsilon$. So $t_n(j) \to j$, and the continuity of the path of $\omega$ gives $U_n(j, \omega) \to X_j(\omega) = v(j, \omega)$. A pointwise limit of strongly measurable functions with values in a metrizable space is strongly measurable, by Volume 18. So $v$ is strongly measurable. This holds for each $i$, so $X$ is progressive. $\square$

The same proof works for right-continuous paths on $[0, \infty)$, with $t_n(j)$ the next dyadic point to the right of $j$ that is at most $i$.

**Proposition (Predictable processes in discrete time).** On $I = \mathbb{N}$, a process $H$ is predictable if and only if $H_0$ is $\mathcal{F}_0$-measurable and $H_{n+1}$ is $\mathcal{F}_n$-measurable for each $n$.

*Proof.* For $A \in \mathcal{F}_n$, $\{n + 1\} \times A = ((n, \infty) \times A) \setminus ((n + 1, \infty) \times A)$ is predictable, since $A \in \mathcal{F}_{n+1}$ too. Conversely $(n, \infty) \times A = \bigcup_{m > n} \{m\} \times A$, and $A \in \mathcal{F}_{m-1}$ for $m > n$. So the predictable sets are the unions $\bigcup_n \{n\} \times A_n$ with $A_0 \in \mathcal{F}_0$ and $A_{n+1} \in \mathcal{F}_n$. A map on $\mathbb{N} \times \Omega$ is measurable for this σ-algebra if and only if each of its sections has the stated measurability. $\square$

This is `IsStronglyPredictable.iff_measurable_add_one`, so the predictable σ-algebra recovers the definition of Section 1 on $\mathbb{N}$.

**Proposition (Predictable processes are progressive).** If $I$ carries the Borel σ-algebra of an order closed topology, each predictable process is progressive.

*Proof.* Fix $i$. On $I_{\le i} \times \Omega$ the generating sets become $\{\bot\} \times A$ with $A \in \mathcal{F}_\bot \subseteq \mathcal{F}_i$, the empty set when $j \ge i$, and $(j, i] \times A$ with $A \in \mathcal{F}_j \subseteq \mathcal{F}_i$ when $j < i$. Each is a measurable rectangle for the product of the Borel σ-algebra and $\mathcal{F}_i$. So the inclusion of $I_{\le i} \times \Omega$ into $I \times \Omega$ is measurable from this product to the predictable σ-algebra, and a predictable process composed with it is measurable. $\square$

This is `IsStronglyPredictable.isStronglyProgressive`, and the measurability of the inclusion is `measurable_inclusion_predictable`.

**Proposition (Stopped processes).** Let $I$ be second countable and metrizable with the order topology and its Borel σ-algebra. If $X$ is progressive and $\tau$ is a stopping time, the stopped process $X^\tau_j = X_{\min(j, \tau)}$ is progressive.

*Proof.* Fix $i$. On $I_{\le i} \times \Omega$, $X^\tau_j(\omega) = X_{\min(j, \tau(\omega))}(\omega)$ is the composition of $(j, \omega) \mapsto (\min(j, \tau(\omega)), \omega)$, which maps $I_{\le i} \times \Omega$ to itself, with the progressive map. The variable $\min(\tau, i)$ is $\mathcal{F}_i$-measurable, because $\{\min(\tau, i) \le s\}$ is $\{\tau \le s\} \in \mathcal{F}_s \subseteq \mathcal{F}_i$ for $s < i$ and $\Omega$ for $s \ge i$. Since $\min(j, \tau) = \min(j, \min(\tau, i))$ for $j \le i$ and $\min$ is continuous, the first map is measurable for the product σ-algebra. $\square$

This is `IsStronglyProgressive.stoppedProcess`.

**Proposition (Integrability of stopped processes).** On $I = \mathbb{N}$, let $\tau$ be a stopping time and $X_n \in L^p$ for each $n$. Then $X^\tau_n \in L^p$ for each $n$.

*Proof.* $X^\tau_n = \sum_{k < n} \mathbf{1}_{\{\tau = k\}} X_k + \mathbf{1}_{\{\tau \ge n\}} X_n$, a finite sum of $L^p$ variables times indicators. $\square$

This is `memLp_stoppedProcess`, on a time set with finitely many points below each point (`LocallyFiniteOrderBot`). The case $p = 1$ is `integrable_stoppedProcess`.

**Proposition (Right limits).** The right limit satisfies $\mathcal{F}_i \subseteq \mathcal{F}_{i+}$ and $(\mathcal{F}_+)_+ = \mathcal{F}_+$. On $\mathbb{N}$, $\mathcal{F}_+ = \mathcal{F}$.

*Proof.* $\mathcal{F}_i \subseteq \mathcal{F}_j$ for each $j > i$, which gives the inclusion. For a dense time set, each $k > i$ has a $j$ with $i < j < k$, so $\bigcap_{j > i} \bigcap_{k > j} \mathcal{F}_k = \bigcap_{k > i} \mathcal{F}_k$. On $\mathbb{N}$ no time is a limit of later times, so the second clause of the definition applies at each time. $\square$

In Mathlib these are `Filtration.le_rightCont`, `Filtration.rightCont_self` and `Filtration.rightCont_eq_self`, the last for a time set with a successor function.

**Proposition (The lattice of filtrations).** The filtrations on $(\Omega, \mathcal{F})$ with time set $I$ form a complete lattice for the order $\mathcal{F}^1 \le \mathcal{F}^2$ if $\mathcal{F}^1_i \subseteq \mathcal{F}^2_i$ for each $i$. The supremum of a family is the σ-algebra generated by the union at each time, and the infimum of a nonempty family is the intersection at each time. The infimum of the empty family is the constant filtration $\mathcal{F}$.

*Proof.* At each time, the union generates a σ-algebra in $\mathcal{F}$, and the generated σ-algebras increase in $i$ because each member of the family increases. The intersections increase in the same way. The order is defined time by time, so these are the least upper and greatest lower bounds. $\square$

This is the instance `Filtration.instCompleteLattice`, with the formulas `Filtration.sSup_def`, `Filtration.sInf_def`, `Filtration.coeFn_sup` and `Filtration.coeFn_inf`.

### Examples

**Example (Constant processes).** A constant process $X_j(\omega) = b$ is progressive, because a constant map is measurable for each σ-algebra. In Mathlib this is `isProgressive_const`.

**Example (Discrete time).** On $I = \mathbb{N}$, an adapted process is progressive. The set $I_{\le i} = \{0, \ldots, i\}$ is finite with all subsets measurable, and for a measurable $B \subseteq E$ the preimage of $B$ is $\bigcup_{j \le i} \{j\} \times X_j^{-1}(B)$, with $X_j^{-1}(B) \in \mathcal{F}_j \subseteq \mathcal{F}_i$. The strong form is `StronglyAdapted.isStronglyProgressive_of_discrete` of Section 1.

**Counterexample (Adapted is not progressive).** Let $\Omega = [0, 1]$ with the σ-algebra $\mathcal{C}$ of the sets that are countable or have a countable complement, and let $\mathcal{F}_t = \mathcal{C}$ for $t \in [0, 1]$. Put $X_t(\omega) = \mathbf{1}_{\{t = \omega\}}$. Each $X_t$ is the indicator of a point, so the process is adapted. A set $D$ of the product σ-algebra lies in the σ-algebra generated by the Borel sets and countably many sets $C_1, C_2, \ldots$ of $\mathcal{C}$. Outside a countable set $N$, all $\omega$ are in the same sets $C_n$, so the sections $\{t : (t, \omega) \in D\}$ are equal for $\omega, \omega' \notin N$. The diagonal $\{(t, \omega) : t = \omega\}$ has the different sections $\{\omega\}$, so it is not in the product σ-algebra, and $X$ is not progressive. The paths $t \mapsto X_t(\omega)$ are not continuous, so the theorem does not apply.

**Example (Simple predictable processes).** Let $s < u$ be times and $A \in \mathcal{F}_s$. Then $(s, u] \times A = ((s, \infty) \times A) \setminus ((u, \infty) \times A)$ is predictable, since $A \in \mathcal{F}_u$. So $H_j(\omega) = \mathbf{1}_A(\omega)\mathbf{1}_{(s, u]}(j)$ is predictable: it is the strategy "if $A$ happened by time $s$, hold one unit from $s$ to $u$". In Mathlib the set is `measurableSet_predictable_Ioc_prod`. Finite sums of such processes are the integrands of the elementary stochastic integral.

**Example (Left-continuous processes).** On $[0, \infty)$, let $X$ be adapted with left-continuous real paths. For $n \ge 1$ put $X^n_t = X_0 \mathbf{1}_{\{0\}}(t) + \sum_{k \ge 0} X_{k/2^n} \mathbf{1}_{(k/2^n, (k+1)/2^n]}(t)$. Each term is predictable by the previous example and the approximation of $X_{k/2^n}$ by simple functions. For $t > 0$ the left endpoint $k/2^n$ of the interval of $t$ tends to $t$ from the left, so $X^n_t \to X_t$. A pointwise limit of predictable processes is predictable, so $X$ is predictable.

**Example (Infima of stopping times).** Let the filtration on $[0, \infty)$ be right-continuous, and let $\tau_1, \tau_2, \ldots$ be stopping times with infimum $\sigma$. Then $\{\sigma < t\} = \bigcup_n \{\tau_n < t\} \in \mathcal{F}_t$, and $\{\sigma \le t\} = \bigcap_m \{\sigma < t + 1/m\}$ is in $\mathcal{F}_{t + 1/m}$ for each $m$, so it is in $\mathcal{F}_{t+} = \mathcal{F}_t$. So $\sigma$ is a stopping time. This is `IsStoppingTime.biInf`, and Section 5 uses it.

**Counterexample (A filtration that is not σ-finite).** Let $\mu$ be the Lebesgue measure on $\mathbb{R}$ and $\mathcal{F}_i = \{\varnothing, \mathbb{R}\}$ for each $i$. The restriction of $\mu$ to $\mathcal{F}_i$ takes only the values $0$ and $\infty$, so it is not σ-finite. An integrable $X$ with $\int X\, d\mu = 1$ has no conditional expectation given $\mathcal{F}_i$: an $\mathcal{F}_i$-measurable variable is a constant $c$, and $\int_{\mathbb{R}} c\, d\mu = 1$ has no solution.

### The library around it

`Mathlib.Probability.Process.Adapted` has the two forms of progressive measurability and the bridges between them, with `IsStronglyProgressive.stronglyAdapted` and the limit lemma `isStronglyProgressive_of_tendsto`. `Mathlib.Probability.Process.Predictable` has the predictable σ-algebra, `IsStronglyPredictable.stronglyAdapted` and the converse `IsStronglyPredictable.of_measurable_add_one` on $\mathbb{N}$. `Mathlib.Probability.Process.Filtration` has the usual conditions: `Filtration.rightCont_eq` gives the plain formula on a dense time set without maximum, and `Filtration.IsComplete.measurableSet_of_ae_eq` says that a set a.e. equal to an $\mathcal{F}_i$-measurable set is $\mathcal{F}_i$-measurable.

The names of this section at the second depth:

- `IsStronglyPredictable.iff_measurable_add_one`: on `ℕ`, predictability is the measurability of `u 0` for `𝓕 0` and of `u (n + 1)` for `𝓕 n`.
- `IsStronglyPredictable.isStronglyProgressive`: a predictable process is progressive.
- `IsStronglyProgressive.stoppedProcess`: the stopped process of a progressive process is progressive.
- `memLp_stoppedProcess`: in discrete time, the stopped process of a process in $L^p$ is in $L^p$.
- `Filtration.rightCont`: the right limit `𝓕₊` of a filtration.
- `Filtration.IsRightContinuous`: the class `𝓕₊ ≤ 𝓕`.
- `Filtration.IsComplete`: the class that each null set is in each `𝓕 t`.
- `Filtration.instCompleteLattice`: the complete lattice of filtrations, time by time.
- `SigmaFiniteFiltration`: the class that `μ.trim (𝓕.le i)` is σ-finite for each time $i$.

Common errors of a learner:

- On `ℕ` the naive right limit $\bigcap_{j > n} \mathcal{F}_j$ is $\mathcal{F}_{n+1}$, not $\mathcal{F}_n$. The definition of `Filtration.rightCont` uses the test `(𝓝[>] i).NeBot` in the order topology to avoid this.
- `IsProgressive` uses the subtype `Set.Iic i` with the induced σ-algebra, not the product of all of `ι` with `𝓕 i`.
- `Filtration.predictable` needs `OrderBot ι`; on `ℝ` there is no predictable σ-algebra in this sense, and the time set is `ℝ≥0`.

### Exercises

1. (A) Prove that a progressive process is adapted.
2. (A) Prove that the sum of two real progressive processes is progressive.
3. (A) Let $H$ be predictable on $\mathbb{N}$ and $X$ adapted. Prove that $(H \cdot X)_n = \sum_{k = 1}^{n} H_k (X_k - X_{k-1})$ is adapted.
4. (B) Let $X$ be real and progressive on $[0, \infty)$ with bounded paths. Prove that $Y_t = \int_0^t X_s\, ds$ is adapted.
5. (B) Let $X$ be progressive and $\tau$ a stopping time with finite values. Prove that $X_\tau$ is $\mathcal{F}_\tau$-measurable.
6. (B) Prove that the stochastic interval $\{(t, \omega) : t \le \tau(\omega)\}$ of a stopping time $\tau$ on $[0, \infty)$ is progressive, and that $\{(t, \omega) : 0 < t \le \tau(\omega)\}$ is predictable when $\tau$ takes values in the dyadic numbers.
7. (B) Prove that the right limit $\mathcal{F}_+$ of a filtration on $[0, \infty)$ is right-continuous.
8. (C) Let $\mathcal{F}^X$ be the natural filtration of a process $X$ on $[0, \infty)$ with continuous paths, and let $\tau$ be the hitting time of an open set. Prove that $\tau$ is a stopping time for $\mathcal{F}^X_+$, and find an example where it is not a stopping time for $\mathcal{F}^X$.

### Notes and history

Progressive measurability and the predictable σ-algebra are the basic notions of the general theory of processes, in which a filtration that satisfies the usual conditions is the standard frame. Under the usual conditions the hitting time of a Borel set by a progressive process is a stopping time, a deep result that rests on the theory of analytic sets. Mathlib keeps the conditions as classes, so each theorem states the conditions that it needs.

### Reference

<?reference?>
