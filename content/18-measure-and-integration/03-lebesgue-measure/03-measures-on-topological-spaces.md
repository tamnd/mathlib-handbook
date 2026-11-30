---
title: Measures on topological spaces
kind: api
modules:
  - Mathlib.MeasureTheory.Measure.OpenPos
  - Mathlib.MeasureTheory.Measure.Support
  - Mathlib.MeasureTheory.Measure.EverywherePos
  - Mathlib.MeasureTheory.Measure.Interval
  - Mathlib.MeasureTheory.Measure.Doubling
  - Mathlib.MeasureTheory.Measure.SeparableMeasure
  - Mathlib.MeasureTheory.Measure.ContinuousPreimage
  - Mathlib.MeasureTheory.Order.UpperLower
  - Mathlib.MeasureTheory.Topology
explains:
  E2: [Continuous.ae_eq_iff_eq, MeasureTheory.Measure.interior_eq_empty_of_null, MeasureTheory.Measure.support, MeasureTheory.Measure.compl_support_eq_sUnion, MeasureTheory.Measure.isClosed_support, MeasureTheory.Measure.support_eq_sInter, MeasureTheory.Measure.measure_compl_support, MeasureTheory.Measure.support_mem_ae, MeasureTheory.Measure.support_mem_ae_of_isLindelof, MeasureTheory.Measure.measure_compl_support_of_innerRegularWRT_isCompact_isOpen, MeasureTheory.Measure.support_mem_ae_of_innerRegularWRT_isCompact_isOpen, MeasureTheory.Measure.everywherePosSubset_ae_eq, MeasureTheory.Ioo_ae_eq_Icc', IsUnifLocDoublingMeasure, IsUnifLocDoublingMeasure.doublingConstant, IsUnifLocDoublingMeasure.exists_measure_closedBall_le_mul, MeasureTheory.IsSeparable, MeasureTheory.Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite, Set.OrdConnected.null_frontier, IsAntichain.volume_eq_zero]
  E1: auto
lower:
  MeasureTheory.Measure.support: "a definition that no later section of this volume uses; this survey section states it with its first properties"
  MeasureTheory.Measure.compl_support_eq_sUnion: "a reformulation of the definition of the support, with a one line proof"
  MeasureTheory.Measure.isClosed_support: "an immediate consequence of compl_support_eq_sUnion, since a union of open sets is open"
  MeasureTheory.Measure.support_eq_sInter: "a characterization of the support with a two line proof from compl_support_eq_sUnion"
  MeasureTheory.Measure.support_mem_ae: "the filter form of the null complement of the support, for a hereditarily Lindelof space"
  MeasureTheory.Measure.support_mem_ae_of_isLindelof: "the filter form of the null complement of the support, under a Lindelof hypothesis"
  MeasureTheory.Measure.measure_compl_support_of_innerRegularWRT_isCompact_isOpen: "a variant of measure_compl_support with inner regularity in place of a Lindelof hypothesis"
  MeasureTheory.Measure.support_mem_ae_of_innerRegularWRT_isCompact_isOpen: "the filter form of measure_compl_support_of_innerRegularWRT_isCompact_isOpen"
  IsUnifLocDoublingMeasure: "a hypothesis class for the covering and differentiation theorems of Chapter 8, where it is used"
  IsUnifLocDoublingMeasure.doublingConstant: "a chosen constant of the class IsUnifLocDoublingMeasure, with no content of its own"
  MeasureTheory.IsSeparable: "a hypothesis class whose use in this volume is the separability of Lp spaces in Chapter 7"
  Set.OrdConnected.null_frontier: "a consequence of the null frontier of upper and lower sets, with a three line proof"
families: []
requires: [V13, V18.C01, V18.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Measures on topological spaces

### Overview

The Lebesgue measure has two properties that link it to the topology of $\mathbb{R}^n$. Every nonempty open set has positive measure, and every point has measure zero. Many measures of analysis share these properties, and Mathlib states them as classes and predicates that apply to any measure on a topological space. This section collects them: measures that are positive on open sets, the support of a measure, everywhere positive sets, the almost everywhere equality of intervals, doubling measures on metric spaces, and separable measures.

The section also has two results on the Lebesgue measure of $\mathbb{R}^n$ that use the order: the frontier of an upper set is a null set, and an antichain is a null set. The examples use the Lebesgue measure `MeasureTheory.MeasureSpace.volume` of Sections 1 and 2. The results on regularity of measures, inner and outer approximation by compact and open sets, are in Section 1.

### The library around it

#### Measures positive on open sets

The class `MeasureTheory.Measure.IsOpenPosMeasure μ` says that each nonempty open set has positive measure, `IsOpen.measure_pos`. The Lebesgue measure and every Haar measure are instances. Equivalent forms are `IsOpen.measure_eq_zero_iff`, which says that an open set is null only when it is empty, and `MeasureTheory.Measure.measure_pos_of_nonempty_interior`. For a metric space, balls of positive radius have positive measure, `Metric.measure_ball_pos`. On an order, `MeasureTheory.Measure.measure_Ioo_pos` gives $\mu((a, b)) > 0$ if and only if $a < b$, in a densely ordered space.

The main consequence: a null set has empty interior, `MeasureTheory.Measure.interior_eq_empty_of_null`. The interior is an open subset of a null set, so it is null and hence empty. In the same way, an almost everywhere statement holds on a dense set, `MeasureTheory.Measure.dense_of_ae`. For continuous functions this turns almost everywhere equality into equality, `Continuous.ae_eq_iff_eq`:
$$f =_{\mu\text{-a.e.}} g \iff f = g$$
for continuous $f, g$ with values in a Hausdorff space. Proof: the set $\{x \mid f(x) \neq g(x)\}$ is open because the target is Hausdorff and $f$, $g$ are continuous. It is null, so it is empty. The versions on a set, `MeasureTheory.Measure.eqOn_of_ae_eq` and `MeasureTheory.Measure.eqOn_Icc_of_ae_eq`, need the set to be in the closure of its interior. The class is stable: a nonzero scalar multiple keeps it, `MeasureTheory.Measure.isOpenPosMeasure_smul`, a larger measure keeps it, `LE.le.isOpenPosMeasure`, and so does the image under a continuous surjection, `Continuous.isOpenPosMeasure_map`. In a Hausdorff space, a σ-compact null set is meagre, `IsMeagre.of_isSigmaCompact_null`.

#### The support of a measure

**Definition (Support of a measure).** Let $\mu$ be a measure on a topological space $X$ whose σ-algebra contains the open sets. The *support* of $\mu$ is the set of the points $x$ such that every open set $U \ni x$ has $\mu(U) > 0$.

- `MeasureTheory.Measure.support`: the support; the definition in Lean uses the filter of small sets of the neighbourhood filter, `MeasureTheory.Measure.mem_support_iff`.

**Proposition (Complement of the support).** The complement of the support is the union of the open null sets:
$$(\operatorname{supp} \mu)^c = \bigcup \{ U \mid U \text{ open}, \ \mu(U) = 0 \}.$$
So the support is closed, and $\operatorname{supp} \mu = \bigcap \{ t \mid t \text{ closed}, \ \mu(t^c) = 0 \}$.

*Proof.* A point $x$ is not in the support if and only if some open $U \ni x$ has $\mu(U) = 0$, which is the first claim. A union of open sets is open, so the support is closed. If $t$ is closed with $\mu(t^c) = 0$, then $t^c$ is an open null set, so $t^c \subseteq (\operatorname{supp} \mu)^c$ and $\operatorname{supp} \mu \subseteq t$. Conversely, if $x \notin \operatorname{supp} \mu$, take an open null $U \ni x$; the closed set $t = U^c$ has $\mu(t^c) = 0$ and $x \notin t$. $\square$

- `MeasureTheory.Measure.compl_support_eq_sUnion`: the first claim.
- `MeasureTheory.Measure.isClosed_support`: the support is closed.
- `MeasureTheory.Measure.support_eq_sInter`: the support as an intersection of closed sets.

Is the complement of the support a null set? It is a union of open null sets, but the union can be uncountable.

**Proposition (The support has full measure).** The equality $\mu((\operatorname{supp} \mu)^c) = 0$ holds in two cases: when $(\operatorname{supp} \mu)^c$ is a Lindelöf set, for example when $X$ is second countable, and when $\mu(U) = \sup\{\mu(K) : K \subseteq U \text{ compact}\}$ for every open $U$.

*Proof.* In the first case, the open null sets cover $(\operatorname{supp} \mu)^c$, so countably many of them cover it, and a countable union of null sets is null. In the second case, a compact $K \subseteq (\operatorname{supp} \mu)^c$ is covered by finitely many open null sets, so $\mu(K) = 0$; the hypothesis for the open set $(\operatorname{supp} \mu)^c$ then gives measure $0$. $\square$

- `MeasureTheory.Measure.measure_compl_support`: the first case, with the class `HereditarilyLindelofSpace`.
- `MeasureTheory.Measure.support_mem_ae`: the same, in the form $\operatorname{supp} \mu \in$ `ae μ`.
- `MeasureTheory.Measure.support_mem_ae_of_isLindelof`: the first case, for a Lindelöf complement.
- `MeasureTheory.Measure.measure_compl_support_of_innerRegularWRT_isCompact_isOpen`: the second case.
- `MeasureTheory.Measure.support_mem_ae_of_innerRegularWRT_isCompact_isOpen`: the second case, in the form of the filter.

Other versions use the classes of regular measures, `MeasureTheory.Measure.measure_compl_support_of_regular` and `MeasureTheory.Measure.measure_compl_support_of_innerRegular`.

The support behaves well under the operations of Chapter 2. The support of a sum is the union of the supports, `MeasureTheory.Measure.support_add`. A smaller or absolutely continuous measure has a smaller support, `MeasureTheory.Measure.support_mono` and `MeasureTheory.Measure.AbsolutelyContinuous.support_mono`. A measure that is positive on open sets has the whole space as its support, `MeasureTheory.Measure.support_eq_univ`, and the zero measure has empty support, `MeasureTheory.Measure.support_zero`.

#### Everywhere positive sets

A set $s$ is everywhere positive for $\mu$ when each point of $s$ has only neighbourhoods $n$ within $s$ of positive measure. This is `MeasureTheory.Measure.IsEverywherePos μ s`; open sets are examples for an open positive measure, `IsOpen.isEverywherePos`. Every set $s$ contains a largest candidate, `MeasureTheory.Measure.everywherePosSubset μ s`, the set of points of $s$ all of whose neighbourhoods in $s$ have positive measure. For an inner regular measure and a measurable $s$, the difference is a null set, `MeasureTheory.Measure.everywherePosSubset_ae_eq`, and the candidate is everywhere positive, `MeasureTheory.Measure.isEverywherePos_everywherePosSubset`. The proof uses inner regularity: a compact subset of the removed part is covered by finitely many null neighbourhoods. These results support the uniqueness of Haar measure, where `MeasureTheory.Measure.IsEverywherePos.IsGdelta_of_isMulLeftInvariant` says that a compact closed everywhere positive set is a $G_\delta$ set.

#### Intervals up to null sets

The file `Mathlib.MeasureTheory.Measure.Interval` says that the end points of an interval do not matter when they have measure zero. For a measure with $\mu(\{a\}) = 0 = \mu(\{b\})$, `MeasureTheory.Ioo_ae_eq_Icc'` gives $(a, b) = [a, b]$ almost everywhere. The difference is a subset of $\{a, b\}$, a null set. The other pairs have names of the same form, such as `MeasureTheory.Ioc_ae_eq_Icc'` and `MeasureTheory.Iio_ae_eq_Iic'`. The prime marks the version with explicit hypotheses on the points; the version for the class `MeasureTheory.NullSingletonClass` of measures with null points has no prime. The file also gives the limits of the measures of rays and intervals: `MeasureTheory.tendsto_measure_Iic_atTop` says that $\mu((-\infty, x]) \to \mu(\alpha)$ as $x \to \infty$, by continuity from below, and `MeasureTheory.biSup_measure_Iic` is the version with a countable cofinal set.

#### Doubling measures

**Definition (Uniformly locally doubling measure).** A measure $\mu$ on a metric space is *uniformly locally doubling* if there are a constant $C$ and a radius $\varepsilon_0 > 0$ with
$$\mu(\overline{B}(x, 2\varepsilon)) \le C \, \mu(\overline{B}(x, \varepsilon))$$
for all $x$ and all $0 < \varepsilon < \varepsilon_0$. A *doubling constant* of $\mu$ is such a $C$.

- `IsUnifLocDoublingMeasure`: the class, with the existence of $C$ as its field; `IsUnifLocDoublingMeasure.exists_measure_closedBall_le_mul` restates it.
- `IsUnifLocDoublingMeasure.doublingConstant`: a constant $C$ chosen from the class.

An induction on the number of doublings gives a bound for any ratio of radii, `IsUnifLocDoublingMeasure.measure_mul_le_scalingConstantOf_mul`: for $t \le K$ and small $r$, $\mu(B(x, tr)) \le C_K \, \mu(B(x, r))$, where $C_K$ is `IsUnifLocDoublingMeasure.scalingConstantOf μ K`. The Lebesgue measure and every Haar measure on a finite dimensional space are doubling. Doubling measures are the setting of the Vitali covering theorem and the Lebesgue differentiation theorem of Chapter 8.

#### Separable measures

A family $\mathcal{A}$ of measurable sets is measure dense for $\mu$, `MeasureTheory.Measure.MeasureDense μ 𝒜`, when it approximates each measurable set of finite measure: `MeasureTheory.Measure.MeasureDense.approx` gives $t \in \mathcal{A}$ with $\mu(s \mathbin{\triangle} t) < \varepsilon$. The family of all measurable sets is measure dense, `MeasureTheory.measureDense_measurableSet`. 

**Definition (Separable measure).** A measure $\mu$ is *separable* if there is a countable family $\mathcal{A}$ of measurable sets that is measure dense for $\mu$.

- `MeasureTheory.IsSeparable`: the class of separable measures.

The main source of examples: if $\mathcal{A}$ is an algebra of sets that generates the σ-algebra and $\mu$ is finite, then $\mathcal{A}$ is measure dense, `MeasureTheory.Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite`. The proof shows that the sets that can be approximated form a σ-algebra; it is the same argument as in Chapter 2, Section 5. A countable generating family generates a countable algebra, so a σ-finite measure on a countably generated space is separable, `MeasureTheory.isSeparable_of_sigmaFinite`. The use of this class is in Chapter 7: for a separable measure and a separable Banach space $E$, the space $L^p(\mu, E)$ with $1 \le p < \infty$ is second countable, `MeasureTheory.Lp.SecondCountableTopology`.

#### Preimages under continuous maps

The file `Mathlib.MeasureTheory.Measure.ContinuousPreimage` studies a family $f_z$ of continuous measure preserving maps that depends continuously on a parameter $z$. For a set $t$ of finite measure, the set of parameters $z$ with $f_z^{-1}(t) = s$ almost everywhere is closed, `MeasureTheory.isClosed_setOfPred_preimage_ae_eq`. The analytic content is `MeasureTheory.tendsto_measure_symmDiff_preimage_nhds_zero`: if $f_a \to g$ in the compact open topology, then $\mu(f_a^{-1}(s) \mathbin{\triangle} g^{-1}(s)) \to 0$. The proof approximates $s$ from inside by a compact set and from outside by an open set. Dynamics and ergodic theory, Volume 21, use these results.

#### Order and the Lebesgue measure

The file `Mathlib.MeasureTheory.Order.UpperLower` is about the Lebesgue measure on $\mathbb{R}^\iota$ for a finite type $\iota$, with the coordinatewise order. The frontier of an upper set or a lower set is a null set, `IsUpperSet.null_frontier` and `IsLowerSet.null_frontier`. The idea: near a point of the frontier, a small cube in the direction of increase lies inside the set, and a small cube in the other direction lies outside, so the frontier has density less than $1$ at each of its points; by the Lebesgue density theorem it is null. 

**Proposition (Order connected sets).** Let $s \subseteq \mathbb{R}^\iota$ be order connected: $a, b \in s$ and $a \le x \le b$ imply $x \in s$. Then the frontier of $s$ is a null set.

*Proof.* Let $U = \{x : a \le x \text{ for some } a \in s\}$ and $L = \{x : x \le b \text{ for some } b \in s\}$. They are an upper set and a lower set, and $s = U \cap L$ because $s$ is order connected. The frontier of an intersection lies in the union of the frontiers, and the frontiers of $U$ and $L$ are null sets. $\square$

- `Set.OrdConnected.null_frontier`: the proposition, for `volume` on `ι → ℝ`.

It follows that an order connected set is null measurable, `Set.OrdConnected.nullMeasurableSet`, and an antichain is a null set, `IsAntichain.volume_eq_zero`. For the last result, an antichain is order connected and has empty interior, so it lies in its own frontier. The file `Mathlib.MeasureTheory.Topology` has one lemma, `ae_restrict_le_codiscreteWithin`: for a second countable space and a measure with no point masses, a set whose complement in $U$ is discrete is almost all of $U$.

#### Common errors

1. Assuming $\mu((\operatorname{supp}\mu)^c) = 0$ for every measure. This needs a hereditarily Lindelöf space or a regular measure; the lemma `MeasureTheory.Measure.measure_compl_support` has the class `HereditarilyLindelofSpace` as a hypothesis.
2. Using `Continuous.ae_eq_iff_eq` for a measure that is not positive on open sets. For the Dirac measure at $0$ on $\mathbb{R}$, any two continuous functions with the same value at $0$ are equal almost everywhere.
3. Mixing the primed and the unprimed interval lemmas. `MeasureTheory.Ioo_ae_eq_Icc'` needs the two hypotheses $\mu(\{a\}) = 0$ and $\mu(\{b\}) = 0$; the unprimed version needs the class `MeasureTheory.NullSingletonClass`.

### Exercises

1. (A) Compute the support of $\delta_0 + \lambda|_{[1, 2]}$ on $\mathbb{R}$, where $\lambda$ is the Lebesgue measure.
2. (A) Let $\mu$ be positive on open sets. Show that a closed set of full measure is the whole space.
3. (B) Give a measure on an uncountable discrete space for which the complement of the support is not a null set.
4. (B) Show that the Lebesgue measure on $\mathbb{R}$ is doubling with constant $2$, and that the measure $e^{x^2} \, dx$ is not uniformly locally doubling.
5. (B) Prove that an antichain in $\mathbb{R}^2$ for the coordinatewise order is the graph of a decreasing function on a subset of $\mathbb{R}$, and deduce `IsAntichain.volume_eq_zero` in dimension $2$.
6. (C) Prove `MeasureTheory.Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite` from the approximation result of Chapter 2, Section 5.

### Reference

<?reference?>
