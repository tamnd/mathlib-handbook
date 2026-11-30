---
title: The uniqueness of Haar measure
kind: theory
modules:
  - Mathlib.MeasureTheory.Measure.Haar.Unique
  - Mathlib.MeasureTheory.Measure.Haar.Basic
explains:
  E3: []
  E2: [MeasureTheory.Measure.haar, MeasureTheory.Measure.haarMeasure_self, MeasureTheory.Measure.isMulLeftInvariant_haarMeasure, MeasureTheory.Measure.isHaarMeasure_haarMeasure, MeasureTheory.Measure.regular_haarMeasure, MeasureTheory.Measure.integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport, MeasureTheory.Measure.measure_isMulInvariant_eq_smul_of_isCompact_closure, MeasureTheory.Measure.measure_isHaarMeasure_eq_smul_of_isOpen, MeasureTheory.Measure.isMulLeftInvariant_eq_smul_of_regular, MeasureTheory.Measure.isMulLeftInvariant_eq_smul_of_innerRegular, MeasureTheory.Measure.isMulInvariant_eq_smul_of_compactSpace, MeasureTheory.Measure.isHaarMeasure_eq_of_isProbabilityMeasure]
  E1: auto
lower:
  MeasureTheory.Measure.haar: "a fixed choice of haarMeasure for an arbitrary compact set with nonempty interior; haarMeasure is the E3 definition of Section 5"
  MeasureTheory.Measure.haarMeasure_self: "the normalization property of haarMeasure, the E3 definition of Section 5"
  MeasureTheory.Measure.isMulLeftInvariant_haarMeasure: "an instance that records the invariance of haarMeasure, the E3 definition of Section 5"
  MeasureTheory.Measure.isHaarMeasure_haarMeasure: "an instance that records the properties of haarMeasure, the E3 definition of Section 5"
  MeasureTheory.Measure.regular_haarMeasure: "an instance that records the regularity of haarMeasure, the E3 definition of Section 5"
  MeasureTheory.Measure.integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport: "the integral form of the uniqueness theorem whose measure form isAddLeftInvariant_eq_smul is E3 in Section 2; its proof needs Fubini from Chapter 6"
  MeasureTheory.Measure.measure_isMulInvariant_eq_smul_of_isCompact_closure: "a step of the uniqueness theorem whose measure form isAddLeftInvariant_eq_smul is E3 in Section 2; the general proof is long and specific to the library"
  MeasureTheory.Measure.measure_isHaarMeasure_eq_smul_of_isOpen: "a step of the uniqueness theorem whose measure form isAddLeftInvariant_eq_smul is E3 in Section 2; the general proof is long and specific to the library"
  MeasureTheory.Measure.isMulLeftInvariant_eq_smul_of_regular: "a variant under regularity of the uniqueness theorem isAddLeftInvariant_eq_smul, which is E3 in Section 2"
  MeasureTheory.Measure.isMulLeftInvariant_eq_smul_of_innerRegular: "a variant under inner regularity of the uniqueness theorem isAddLeftInvariant_eq_smul, which is E3 in Section 2"
  MeasureTheory.Measure.isMulInvariant_eq_smul_of_compactSpace: "the case of compact groups of the uniqueness theorem isAddLeftInvariant_eq_smul, which is E3 in Section 2"
  MeasureTheory.Measure.isHaarMeasure_eq_of_isProbabilityMeasure: "a normalized form of the uniqueness theorem isAddLeftInvariant_eq_smul, which is E3 in Section 2"
families: []
requires: [V13, V18.C01, V18.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The uniqueness of Haar measure

### Overview

Section 5 constructs, for a compact set $K_0$ with nonempty interior in a locally compact group $G$, the Haar measure $\mu_{K_0}$ normalized by $K_0$. Section 2 states that a Haar measure is unique up to a constant factor, and proves this for $\mathbb{R}^n$ and for second countable groups. This section gives the uniqueness theorems of Mathlib for general locally compact groups. They come in three levels. Two left invariant measures give proportional integrals to continuous functions with compact support. They give proportional values to sets with compact closure, and, when both are Haar measures, to open sets. With a regularity hypothesis, the two measures are proportional on all Borel sets.

The groups here are written multiplicatively, as in the Mathlib names. Each statement has an additive form with the same proof, whose name has `Add` or `add` in place of `Mul` or `mul`.

In this section a *Haar measure* on $G$ is a left invariant Borel measure that is finite on compact sets and positive on nonempty open sets. This is the Mathlib class `IsHaarMeasure`. The definition of Section 2 also asks for regularity; here regularity is a separate hypothesis, because the theorems below show exactly where it is necessary.

### Definitions

Throughout, $G$ is a locally compact Hausdorff topological group with its Borel σ-algebra. A measure $\mu$ is *left invariant* if $\mu(gA) = \mu(A)$ for all $g \in G$ and all Borel $A$. It is *regular* if it is finite on compact sets, outer regular ($\mu(A) = \inf\{\mu(U) : U \supseteq A \text{ open}\}$ for Borel $A$) and inner regular on open sets ($\mu(U) = \sup\{\mu(K) : K \subseteq U \text{ compact}\}$). It is *inner regular* if $\mu(A) = \sup\{\mu(K) : K \subseteq A \text{ compact}\}$ for all Borel $A$.

**Definition (The chosen Haar measure).** The group $G$ has a compact set with nonempty interior: a compact neighbourhood of $1$, which exists by local compactness. Choose one such set $K_0$. The *chosen Haar measure* of $G$ is $\mu_{K_0}$, the Haar measure of Section 5 normalized by $K_0$.

The choice of $K_0$ is arbitrary, and no theorem depends on it. The definition is useful when a statement needs some Haar measure and its normalization is not important. By Theorem 4 below, each other regular Haar measure is a positive multiple of it.

- `MeasureTheory.Measure.haar`: the chosen Haar measure, `haarMeasure` of an arbitrary element of `PositiveCompacts G`; the additive form is `MeasureTheory.Measure.addHaar`.

**Definition (The scalar factor).** Let $\mu$ be a Haar measure and let $\mu'$ be a left invariant measure that is finite on compact sets. Fix a continuous function $g \ge 0$ with compact support and $g(1) > 0$. The *scalar factor* of $\mu'$ with respect to $\mu$ is
$$c(\mu', \mu) = \frac{\int g \, d\mu'}{\int g \, d\mu}.$$
The denominator is positive: $g > g(1)/2$ on an open neighbourhood $U$ of $1$, and $\mu(U) > 0$. Theorem 2 below shows that $c(\mu', \mu)$ does not depend on $g$. The integral is the integral of Chapter 5; for a continuous function with compact support it is a finite number.

On $\mathbb{R}$ with $\mu = \lambda$, the Lebesgue measure, and $\mu' = 2\lambda$, the factor is $2$ for each $g$. In Mathlib the factor is `MeasureTheory.Measure.haarScalarFactor`, with values in $[0, \infty)$, and `MeasureTheory.Measure.haarScalarFactor_eq_integral_div` gives the quotient above.

### Theorems and proofs

**Proposition 1 (The normalized Haar measure).** Let $K_0 \subseteq G$ be compact with nonempty interior. The measure $\mu_{K_0}$ of Section 5 has four properties.

1. $\mu_{K_0}(K_0) = 1$.
2. $\mu_{K_0}$ is left invariant.
3. $\mu_{K_0}$ is a Haar measure: it is finite on compact sets and positive on nonempty open sets.
4. $\mu_{K_0}$ is regular.

*Proof.* Section 5 defines $\mu_{K_0} = \mu_h / \mu_h(K_0)$, so part 1 holds once $0 < \mu_h(K_0) < \infty$. These two inequalities, and parts 2 to 4, are the first properties of $\mu_h$ in Section 5: the content $h$ is left invariant, $h(K_0) = 1$, a compact set lies in an open set with compact closure, a nonempty open set contains a compact set with nonempty interior, and the outer measure and the inner content are an infimum over open sets and a supremum over compact sets. $\square$

- `MeasureTheory.Measure.haarMeasure_self`: part 1, `haarMeasure K₀ K₀ = 1`.
- `MeasureTheory.Measure.isMulLeftInvariant_haarMeasure`: part 2, as an instance.
- `MeasureTheory.Measure.isHaarMeasure_haarMeasure`: part 3, as an instance of `IsHaarMeasure`.
- `MeasureTheory.Measure.regular_haarMeasure`: part 4, as an instance of `MeasureTheory.Measure.Regular`.

**Theorem 2 (Uniqueness for integrals).** Let $\mu$ be a Haar measure on $G$ and let $\mu'$ be a left invariant measure that is finite on compact sets. Let $c = c(\mu', \mu)$. For every continuous $f : G \to \mathbb{R}$ with compact support,
$$\int f \, d\mu' = c \int f \, d\mu.$$

*Proof idea.* Let $\nu$ be the image of $\mu$ under $x \mapsto x^{-1}$; it is right invariant. Let $g$ be the function of the definition of $c$, and $D(y) = \int g(z^{-1} y) \, d\nu(z)$, a positive continuous function. For every left invariant $\rho$ that is finite on compact sets, Fubini's theorem (Chapter 6) and the changes of variables $y \mapsto y x$ and $x \mapsto y^{-1} x$ give
$$\int f \, d\rho = A(f) \int g \, d\rho, \qquad A(f) = \int \frac{f(y)}{D(y)} \, d\nu(y).$$
The number $A(f)$ depends on $\nu$ and $g$ but not on $\rho$. With $\rho = \mu'$ and $\rho = \mu$, $\int f \, d\mu' = A(f) \, c \int g \, d\mu = c \int f \, d\mu$. $\square$

- `MeasureTheory.Measure.integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport`: Theorem 2, with `μ'.haarScalarFactor μ • μ` on the right.

**Theorem 3 (Uniqueness on sets with compact closure and on open sets).** Let $\mu$, $\mu'$ and $c$ be as in Theorem 2.

1. If $A \subseteq G$ is a Borel set whose closure is compact, then $\mu'(A) = c\,\mu(A)$.
2. If $\mu'$ is also a Haar measure and $U \subseteq G$ is open, then $\mu'(U) = c\,\mu(U)$.

*Proof idea.* First let $\mu$ and $\mu'$ be regular. For a compact $K$ and a regular $\rho$,
$$\rho(K) = \inf\Big\{\int f \, d\rho : f \text{ continuous with compact support}, \ \mathbf{1}_K \le f \le 1\Big\}.$$
Each such $f$ has $\int f \, d\rho \ge \rho(K)$. Conversely, outer regularity gives an open $U \supseteq K$ with $\rho(U) < \rho(K) + \varepsilon$, and the lemma of Urysohn (Volume 13) gives an $f$ as above with support in $U$, so $\int f \, d\rho \le \rho(U)$. With Theorem 2 this gives $\mu'(K) = c\,\mu(K)$ for all compact $K$. Without regularity the proof is much longer: it compares $\mu$ and $\mu'$ with the regular measure $\mu_{K_0}$ of Proposition 1 and uses properties of the completion of $\mu_{K_0}$. $\square$

- `MeasureTheory.Measure.measure_isMulInvariant_eq_smul_of_isCompact_closure`: part 1.
- `MeasureTheory.Measure.measure_isHaarMeasure_eq_smul_of_isOpen`: part 2.

**Theorem 4 (Uniqueness for regular measures).** Let $\mu$ be a Haar measure and let $\mu'$ be a left invariant measure. Suppose that $\mu$ and $\mu'$ are both regular, or both inner regular and $\mu'$ is finite on compact sets. Then $\mu' = c\,\mu$ with $c = c(\mu', \mu)$.

*Proof.* A regular measure is finite on compact sets, so Theorem 3 applies in both cases. A compact set is closed in the Hausdorff space $G$, so it is its own closure, and part 1 of Theorem 3 gives $\mu'(K) = c\,\mu(K)$ for every compact $K$.

In the inner regular case, let $A$ be Borel. Then
$$\mu'(A) = \sup_{K \subseteq A} \mu'(K) = \sup_{K \subseteq A} c\,\mu(K) = c\,\mu(A),$$
where $K$ runs over the compact subsets of $A$.

In the regular case, the same computation holds for every open $U$, by inner regularity on open sets. For a Borel set $A$, outer regularity gives
$$\mu'(A) = \inf_{U \supseteq A} \mu'(U) = \inf_{U \supseteq A} c\,\mu(U) = c\,\mu(A),$$
where $U$ runs over the open sets that contain $A$. Multiplication by a constant $c \in [0, \infty)$ commutes with the supremum and with the infimum of a set of values in $[0, \infty]$, which justifies the middle steps. $\square$

- `MeasureTheory.Measure.isMulLeftInvariant_eq_smul_of_regular`: the regular case.
- `MeasureTheory.Measure.isMulLeftInvariant_eq_smul_of_innerRegular`: the inner regular case.

**Corollary 5 (Compact groups).** Let $G$ be compact, let $\mu$ be a Haar measure and let $\mu'$ be a left invariant measure that is finite on compact sets. Then $\mu' = c(\mu', \mu)\,\mu$. No regularity is necessary.

*Proof.* In a compact space every closed set is compact. So each Borel set $A$ has a compact closure, and part 1 of Theorem 3 gives $\mu'(A) = c\,\mu(A)$. $\square$

- `MeasureTheory.Measure.isMulInvariant_eq_smul_of_compactSpace`: Corollary 5.

**Corollary 6 (Haar probability measures).** If $\mu$ and $\mu'$ are Haar measures on $G$ with $\mu(G) = \mu'(G) = 1$, then $\mu' = \mu$.

*Proof.* The set $G$ is open, so part 2 of Theorem 3 gives $1 = \mu'(G) = c\,\mu(G) = c$. Thus $\mu'(U) = \mu(U)$ for every open $U$. The open sets form a π-system, since the intersection of two open sets is open, and they generate the Borel σ-algebra. Two finite measures with the same total mass that agree on a generating π-system are equal, by the uniqueness theorem of Chapter 2, Section 3. $\square$

- `MeasureTheory.Measure.isHaarMeasure_eq_of_isProbabilityMeasure`: Corollary 6, for a locally compact group.

A finite Haar measure exists only on a compact group, so Corollary 6 is a theorem about compact groups. On such a group, $\mu_G$, the Haar measure normalized by $G$ itself, is the unique Haar probability measure.

### Examples

**Example (a discrete group).** Let $G$ be a group with the discrete topology. Each point is open, so a Haar measure $\mu$ has $\mu(\{1\}) > 0$, and left invariance gives $\mu(\{g\}) = \mu(g\{1\}) = \mu(\{1\})$ for all $g$. Let $c = \mu(\{1\})$. Then $\mu(A) = c\,|A|$ for finite $A$, and $\mu(A) \ge c\,n$ for each $n$ when $A$ is infinite. So $\mu = c\,\#$, where $\#$ is the counting measure, which is $\mu_{\{1\}}$. This agrees with Theorem 4, and here the proof needs no regularity. When $G$ is finite, Corollary 6 says that $A \mapsto |A|/|G|$ is the unique Haar probability measure.

**Example (the circle).** Let $\mathbb{T} = \mathbb{R}/\mathbb{Z}$ and let $\pi : \mathbb{R} \to \mathbb{T}$ be the quotient map. The measure $\mu(A) = \lambda(\pi^{-1}(A) \cap [0, 1))$ is left invariant: a translate by $t \in [0, 1)$ moves the part of $[0, 1)$ above $1 - t$ to $[0, t)$, and $\lambda$ is invariant under translations. It is a Haar probability measure, so by Corollary 6 it is the unique one. It is the normalized arc length.

**Example (a factor that is not $1$).** On $\mathbb{R}$, let $\mu'(A) = \lambda(2A)$, where $2A = \{2a : a \in A\}$. Then $\mu'(x + A) = \lambda(2x + 2A) = \lambda(2A) = \mu'(A)$, so $\mu'$ is a Haar measure, and $\mu' = 2\lambda$ by Corollary 3 of Section 2. The scalar factor is $c(\mu', \lambda) = 2$. For $f = \mathbf{1}_{[0, 1]}$, which is not continuous, $\int f \, d\mu' = \lambda([0, 2]) = 2$ as well; Theorem 4 extends Theorem 2 from continuous functions to all integrable functions, because $\mu' = 2\lambda$.

**Counterexample (finiteness on compact sets).** The counting measure $\#$ on $\mathbb{R}$ is left invariant and positive on nonempty open sets. It is not $c\lambda$ for any $c \in [0, \infty)$: $\#([0, 1]) = \infty$, but $c\lambda([0, 1]) = c$. The theorems above do not apply, because $\#$ is not finite on the compact set $[0, 1]$.

### The library around it

The file `Mathlib.MeasureTheory.Measure.Haar.Unique` follows the order of the theorems above. The scalar factor is `MeasureTheory.Measure.haarScalarFactor μ' μ`, and its basic properties are `MeasureTheory.Measure.haarScalarFactor_self`, `MeasureTheory.Measure.haarScalarFactor_smul` and `MeasureTheory.Measure.haarScalarFactor_pos_of_isHaarMeasure`. On a second countable group no regularity is necessary: `MeasureTheory.Measure.isMulLeftInvariant_eq_smul` gives $\mu' = c\,\mu$ for each left invariant $\mu'$ that is finite on compact sets, because on such a group every measure that is finite on compact sets is regular. Its additive form `MeasureTheory.Measure.isAddLeftInvariant_eq_smul` is the theorem of Section 2.

The additive forms carry the same names with `Add` and `add`: `MeasureTheory.Measure.addHaarScalarFactor`, `MeasureTheory.Measure.integral_isAddLeftInvariant_eq_smul_of_hasCompactSupport` and `MeasureTheory.Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure`, for example. The proof of Theorem 2 uses `MeasureTheory.Measure.inv` for the image of $\mu$ under inversion, which is `IsMulRightInvariant`.

Common errors of a learner:

- Using `MeasureTheory.Measure.haar` where a normalization matters. The compact set behind it is an arbitrary choice; use `haarMeasure K₀` or a scalar multiple when the value of a set must be known.
- Expecting `μ' = μ'.haarScalarFactor μ • μ` without a hypothesis. On a group that is not second countable, the regularity classes `Regular` or `InnerRegular` are necessary, as in Theorem 4.
- Forgetting that a Haar measure in the sense of `IsHaarMeasure` need not be regular. The instance `regular_haarMeasure` gives regularity for `haarMeasure K₀` only.

### Exercises

1. (A) Let $G$ be a finite group with the discrete topology. Compute $c(\mu', \mu)$ for $\mu = \#$ and $\mu'(A) = |A|/|G|$, with $g = \mathbf{1}_{\{1\}}$.
2. (A) Let $\mu$ be a Haar measure on a compact group $G$. Show that $\mu(G) < \infty$, and that $\mu / \mu(G)$ is the unique Haar probability measure on $G$.
3. (A) Show that the zero measure on $G$ is left invariant and finite on compact sets, and compute its scalar factor with respect to a Haar measure.
4. (B) Prove the formula for $\rho(K)$ in the proof of Theorem 3 for a regular measure $\rho$ on a locally compact Hausdorff space. Which property of $\rho$ does each inequality use?
5. (B) Let $\mu$ be a regular Haar measure and $\mu'$ a regular left invariant measure. Show that $c(\mu', \mu) = 0$ if and only if $\mu' = 0$, and that $c(\mu, \mu) = 1$.
6. (B) Let $\mu$ and $\mu'$ be Haar measures on a compact group. Show that $c(\mu', \mu) = \mu'(G)/\mu(G)$.
7. (C) Let $\mu$ be a regular Haar measure on $G$ and $g \in G$. Show that $\mu_g(A) = \mu(A g)$ is a regular Haar measure. Deduce that there is a number $\Delta(g) > 0$ with $\mu(A g) = \Delta(g)\,\mu(A)$ for all Borel $A$, and that $\Delta(g h) = \Delta(g)\,\Delta(h)$.
8. (C) Show that $\Delta(g) = 1$ for all $g$ when $G$ is compact or commutative.

### Notes and history

The invariant measure carries the name of Alfréd Haar. The uniqueness theorem for regular measures is classical, and the books of Weil and of Folland give the proof of Theorem 2 by integrals against a right invariant measure. The uniqueness on sets with compact closure without any regularity hypothesis follows an argument of McQuillan, and in Mathlib it is the work of Sébastien Gouëzel. The function $\Delta$ of Exercise 7 is the modular function of $G$.

### Reference

<?reference?>
