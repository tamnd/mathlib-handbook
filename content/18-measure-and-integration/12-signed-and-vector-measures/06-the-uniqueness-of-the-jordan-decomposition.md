---
title: The uniqueness of the Jordan decomposition
kind: theory
modules:
  - Mathlib.MeasureTheory.VectorMeasure.Order
  - Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
  - Mathlib.MeasureTheory.VectorMeasure.Decomposition.Lebesgue
explains:
  E3: [MeasureTheory.SignedMeasure.toSignedMeasure_toJordanDecomposition, MeasureTheory.JordanDecomposition.toSignedMeasure_injective]
  E2: [MeasureTheory.VectorMeasure.instPartialOrder, MeasureTheory.SignedMeasure.toMeasureOfZeroLE, MeasureTheory.SignedMeasure.toMeasureOfLEZero, MeasureTheory.SignedMeasure.toJordanDecompositionEquiv, MeasureTheory.SignedMeasure.HaveLebesgueDecomposition, MeasureTheory.SignedMeasure.singularPart, MeasureTheory.SignedMeasure.rnDeriv]
  E1: auto
lower:
  MeasureTheory.VectorMeasure.instPartialOrder: "the order on vector measures, a piece of API that the definitions of positive and negative sets and the Jordan decomposition use"
  MeasureTheory.SignedMeasure.toMeasureOfZeroLE: "an auxiliary construction for the positive part of the Jordan decomposition MeasureTheory.SignedMeasure.toJordanDecomposition"
  MeasureTheory.SignedMeasure.toMeasureOfLEZero: "the form of MeasureTheory.SignedMeasure.toMeasureOfZeroLE for a negative set, used for the negative part of the Jordan decomposition"
  MeasureTheory.SignedMeasure.toJordanDecompositionEquiv: "the bundled form of the Jordan decomposition theorem, MeasureTheory.SignedMeasure.toSignedMeasure_toJordanDecomposition with MeasureTheory.JordanDecomposition.toSignedMeasure_injective"
  MeasureTheory.SignedMeasure.HaveLebesgueDecomposition: "a hypothesis class for the Lebesgue decomposition of signed measures, which holds for each σ-finite measure by MeasureTheory.SignedMeasure.haveLebesgueDecomposition_of_sigmaFinite"
  MeasureTheory.SignedMeasure.singularPart: "a part of the Lebesgue decomposition MeasureTheory.SignedMeasure.singularPart_add_withDensity_rnDeriv_eq, defined from the singular parts of the Jordan parts"
  MeasureTheory.SignedMeasure.rnDeriv: "a part of the Lebesgue decomposition MeasureTheory.SignedMeasure.singularPart_add_withDensity_rnDeriv_eq, defined from the densities of the Jordan parts"
families: []
requires: [V18.C02, V18.C04, V18.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The uniqueness of the Jordan decomposition

### Overview

A signed measure can be written as a difference of two finite measures in many ways. If $s = \mu - \nu$, then also $s = (\mu + \rho) - (\nu + \rho)$ for each finite measure $\rho$. The Jordan decomposition is the most economical choice: the two measures live on disjoint sets, so no mass cancels. Section 5 of this chapter proves the theorem of Hahn and derives from it the existence of such a decomposition. This section proves that the decomposition is unique. Existence and uniqueness together say that signed measures and pairs of mutually singular finite measures are the same thing.

The uniqueness is the reason why the Jordan decomposition is a good tool. A definition for signed measures can be made on the two parts, and it does not depend on a choice. The section shows this with the Lebesgue decomposition of a signed measure with respect to a measure $\mu$: Mathlib defines its singular part and its density part by applying the decomposition of Chapter 4, Section 3 to the two Jordan parts. The section also states the order on vector measures and the two measures that a positive set and a negative set carry, since the construction of the Jordan decomposition uses them.

### Definitions

Throughout, $(X, \mathcal{A})$ is a measurable space and $s$ is a signed measure on it (Section 1). Two measures $\mu$ and $\nu$ are *mutually singular*, $\mu \perp \nu$, if there is a measurable set $S$ with $\mu(S^c) = 0$ and $\nu(S) = 0$ (Chapter 4, Section 3).

**Definition (Order on vector measures).** For vector measures $v$ and $w$ with values in a partially ordered monoid, $v \le w$ means $v(A) \le w(A)$ for each measurable set $A$.

This is a partial order: antisymmetry holds because a vector measure is determined by its values on measurable sets. With the restriction of Section 1, a measurable set $A$ is positive for $s$ exactly when $0 \le s|_A$, and negative exactly when $s|_A \le 0$. These are the notations `0 ≤[A] s` and `s ≤[A] 0`.

::: mathlib
`MeasureTheory.VectorMeasure.instPartialOrder` · `Mathlib.MeasureTheory.VectorMeasure.Order`

The order is defined by `v ≤ w` if `v i ≤ w i` for each `i` with `MeasurableSet i`. The lemma `MeasureTheory.VectorMeasure.le_iff` unfolds it, and `MeasureTheory.VectorMeasure.restrict_le_restrict_iff` gives the form for restrictions.

<?decl MeasureTheory.VectorMeasure.instPartialOrder?>
:::

**Definition (Measures on positive and negative sets).** Let $P$ be a measurable positive set for $s$. The measure $s_P$ is $s_P(E) = s(P \cap E)$. Let $N$ be a measurable negative set for $s$. The measure $s^N$ is $s^N(E) = -s(N \cap E)$.

The values of $s_P$ are nonnegative because $P \cap E$ is a subset of a positive set, and $s_P$ is countably additive because $s$ is. The same holds for $s^N$. If $(P, N)$ is a Hahn decomposition, then $s_P$ and $s^N$ are the two parts of the Jordan decomposition of Section 5.

::: mathlib
`MeasureTheory.SignedMeasure.toMeasureOfZeroLE` · `Mathlib.MeasureTheory.VectorMeasure.Order`

The measure `s.toMeasureOfZeroLE i hi₁ hi₂` needs the proofs `hi₁ : MeasurableSet i` and `hi₂ : 0 ≤[i] s`. Its value on a measurable `j` is `s (i ∩ j)` as an element of `ℝ≥0∞`, by `MeasureTheory.SignedMeasure.toMeasureOfZeroLE_apply`. The measure `MeasureTheory.SignedMeasure.toMeasureOfLEZero` is the same construction for `-s` on a negative set.

<?decl MeasureTheory.SignedMeasure.toMeasureOfZeroLE?>
<?decl MeasureTheory.SignedMeasure.toMeasureOfLEZero?>
:::

Section 2 of this chapter defines a *Jordan decomposition* as a pair $(\mu, \nu)$ of finite measures with $\mu \perp \nu$, with the signed measure $\mu - \nu$. It also describes the structure `MeasureTheory.JordanDecomposition` and the map `MeasureTheory.SignedMeasure.toJordanDecomposition`, which sends $s$ to $(s_P, s^N)$ for a Hahn decomposition $(P, N)$ chosen by the definition.

### Theorems and proofs

The first lemma turns a Jordan decomposition into a Hahn decomposition. It is the bridge between the two notions.

**Lemma (A carrier is a Hahn set).** Let $s = \mu - \nu$ with $\mu$, $\nu$ finite, and let $S$ be measurable with $\mu(S^c) = 0$ and $\nu(S) = 0$. Then $(S, S^c)$ is a Hahn decomposition of $s$, and $\mu(E) = s(E \cap S)$ and $\nu(E) = -s(E \cap S^c)$ for each measurable $E$.

*Proof.* Let $E \subseteq S$ be measurable. Then $\nu(E) \le \nu(S) = 0$, so $s(E) = \mu(E) \ge 0$. So $S$ is positive. Let $E \subseteq S^c$ be measurable. Then $\mu(E) = 0$, so $s(E) = -\nu(E) \le 0$. So $S^c$ is negative. For the second claim, $\mu(E) = \mu(E \cap S) + \mu(E \cap S^c) = \mu(E \cap S)$, and $\mu(E \cap S) = s(E \cap S)$ by the first part. The claim for $\nu$ is the same with the roles of $S$ and $S^c$ exchanged. $\square$

**Theorem (Jordan decomposition).** Let $s$ be a signed measure on $X$.

1. *Existence.* There is a pair $(s^+, s^-)$ of finite mutually singular measures with $s = s^+ - s^-$.
2. *Uniqueness.* If $(\mu_1, \nu_1)$ and $(\mu_2, \nu_2)$ are pairs of finite measures with $\mu_1 \perp \nu_1$, $\mu_2 \perp \nu_2$ and $\mu_1 - \nu_1 = \mu_2 - \nu_2$, then $\mu_1 = \mu_2$ and $\nu_1 = \nu_2$.

::: mathlib
`MeasureTheory.SignedMeasure.toSignedMeasure_toJordanDecomposition` · `Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan`

Part 1 is `s.toJordanDecomposition.toSignedMeasure = s`: the Jordan decomposition that the definition chooses gives back $s$. Part 2 is `MeasureTheory.JordanDecomposition.toSignedMeasure_injective`, the injectivity of the map from Jordan decompositions to signed measures. The mutual singularity is a field of the structure, so part 2 needs no extra hypothesis.

<?decl MeasureTheory.SignedMeasure.toSignedMeasure_toJordanDecomposition?>
<?decl MeasureTheory.JordanDecomposition.toSignedMeasure_injective?>
:::

*Proof.* Part 1. By the theorem of Hahn (Section 5 of this chapter), there is a Hahn decomposition $(P, N)$ of $s$. Put $s^+ = s_P$ and $s^- = s^N$, the measures of the definition above. The corollary on the Jordan decomposition in Section 5 shows that they are finite measures, that $s^+(N) = 0$ and $s^-(P) = 0$, and that $s(E) = s(E \cap P) + s(E \cap N) = s^+(E) - s^-(E)$ for each measurable $E$. The set $P$ witnesses $s^+ \perp s^-$.

Part 2. Let $s = \mu_1 - \nu_1 = \mu_2 - \nu_2$. Choose measurable sets $S_1$ and $S_2$ with $\mu_i(S_i^c) = 0$ and $\nu_i(S_i) = 0$. By the lemma, $(S_1, S_1^c)$ and $(S_2, S_2^c)$ are two Hahn decompositions of $s$. The proposition on uniqueness up to null sets in Section 5 says that $s(F) = 0$ for each measurable $F \subseteq S_1 \mathbin{\triangle} S_2$. Let $E$ be measurable. The set $E \cap S_1$ is the disjoint union of $E \cap S_1 \cap S_2$ and $E \cap (S_1 \setminus S_2)$, and the second set lies in $S_1 \mathbin{\triangle} S_2$. The lemma gives
$$\mu_1(E) = s(E \cap S_1) = s(E \cap S_1 \cap S_2) + s(E \cap (S_1 \setminus S_2)) = s(E \cap S_1 \cap S_2).$$
In the same way, $\mu_2(E) = s(E \cap S_2) = s(E \cap S_1 \cap S_2)$. So $\mu_1(E) = \mu_2(E)$. Finally $\nu_i = \mu_i - s$ as real valued set functions, so $\nu_1 = \nu_2$ as well. $\square$

The uniqueness has a useful form. If $s = \mu - \nu$ with $\mu \perp \nu$, then $\mu = s^+$ and $\nu = s^-$. So to compute the Jordan decomposition of $s$, it is enough to guess two mutually singular measures with difference $s$. Mathlib states this as `MeasureTheory.SignedMeasure.toJordanDecomposition_eq`.

**Corollary (Signed measures and Jordan decompositions).** The map $(\mu, \nu) \mapsto \mu - \nu$ is a bijection from the pairs of finite mutually singular measures to the signed measures. Its inverse sends $s$ to $(s^+, s^-)$.

*Proof.* Part 1 of the theorem says that the map is onto, with $s \mapsto (s^+, s^-)$ as a right inverse. Part 2 says that it is injective. A bijection with a right inverse has this right inverse as its inverse. $\square$

::: mathlib
`MeasureTheory.SignedMeasure.toJordanDecompositionEquiv` · `Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan`

The equivalence `SignedMeasure α ≃ JordanDecomposition α` has `MeasureTheory.SignedMeasure.toJordanDecomposition` as its forward map and `MeasureTheory.JordanDecomposition.toSignedMeasure` as its inverse.

<?decl MeasureTheory.SignedMeasure.toJordanDecompositionEquiv?>
:::

#### The Lebesgue decomposition of a signed measure

The uniqueness lets a definition for measures pass to signed measures. Let $\mu$ be a measure. Chapter 4, Section 3 gives, for a measure $\rho$ with a Lebesgue decomposition with respect to $\mu$, a singular part $\rho_\perp \perp \mu$ and a density $d\rho / d\mu$ with $\rho = \rho_\perp + \frac{d\rho}{d\mu} \mu$.

**Definition (Lebesgue decomposition of a signed measure).** The signed measure $s$ *has a Lebesgue decomposition* with respect to $\mu$ if both $s^+$ and $s^-$ have one. Then the *singular part* and the *density* of $s$ are
$$s_\perp = (s^+)_\perp - (s^-)_\perp, \qquad \frac{ds}{d\mu} = \frac{ds^+}{d\mu} - \frac{ds^-}{d\mu}.$$

The parts $s^\pm$ are unique, so these objects depend only on $s$ and $\mu$. Each finite measure has a Lebesgue decomposition with respect to a σ-finite $\mu$ (Chapter 4, Section 3), so the hypothesis holds for each σ-finite $\mu$. Section 2 of this chapter states the decomposition $s = s_\perp + \frac{ds}{d\mu} \mu$ and the theorem of Radon and Nikodym for signed measures.

::: mathlib
`MeasureTheory.SignedMeasure.singularPart` · `Mathlib.MeasureTheory.VectorMeasure.Decomposition.Lebesgue`

The hypothesis is the class `MeasureTheory.SignedMeasure.HaveLebesgueDecomposition s μ`, with the two fields for the Jordan parts, and `MeasureTheory.SignedMeasure.haveLebesgueDecomposition_of_sigmaFinite` provides it. The singular part `s.singularPart μ` is a signed measure, and the density `MeasureTheory.SignedMeasure.rnDeriv s μ` is a function `α → ℝ`, the difference of the real parts of the two densities in $[0, \infty]$, by `MeasureTheory.SignedMeasure.rnDeriv_def`.

<?decl MeasureTheory.SignedMeasure.HaveLebesgueDecomposition?>
<?decl MeasureTheory.SignedMeasure.singularPart?>
<?decl MeasureTheory.SignedMeasure.rnDeriv?>
:::

### Examples

**Example (Two point masses).** On $X = \{0, 1\}$ with all subsets measurable, let $s = 2\delta_0 - 3\delta_1$. The measures $\mu = 2\delta_0$ and $\nu = 3\delta_1$ are finite, and the set $S = \{0\}$ shows $\mu \perp \nu$. By the theorem, $s^+ = 2\delta_0$ and $s^- = 3\delta_1$. No Hahn decomposition is needed: the guess and the uniqueness give the answer. The pair $(3\delta_0 + \delta_1, \delta_0 + 4\delta_1)$ also has difference $s$, but its two measures are not mutually singular, since both charge each point.

**Example (A density).** On $[0, 1]$ with Lebesgue measure $\lambda$, let $s(E) = \int_E \sin(2\pi x) \, dx$. Put $f^+ = \max(f, 0)$ and $f^- = \max(-f, 0)$ for $f(x) = \sin(2\pi x)$. Then $s = f^+ \lambda - f^- \lambda$. The measure $f^+ \lambda$ lives on $[0, \frac{1}{2}]$ and $f^- \lambda$ lives on $(\frac{1}{2}, 1]$, so they are mutually singular. By the uniqueness, $s^+ = f^+ \lambda$ and $s^- = f^- \lambda$. In general, for an integrable real function $f$, the Jordan parts of $f \lambda$ are $f^+ \lambda$ and $f^- \lambda$.

**Example (A Lebesgue decomposition).** On $[0, 1]$ let $s = f \lambda - \delta_{1/2}$ with $f(x) = \sin(2\pi x)$ as above. The measures $f^+ \lambda$ and $f^- \lambda + \delta_{1/2}$ are mutually singular: the set $[0, \frac{1}{2})$ carries the first and is null for the second. So they are $s^+$ and $s^-$. With respect to $\lambda$, the part $s^+$ is absolutely continuous, and $s^-$ has the singular part $\delta_{1/2}$ and the density $f^-$. So
$$s_\perp = 0 - \delta_{1/2} = -\delta_{1/2}, \qquad \frac{ds}{d\lambda} = f^+ - f^- = f$$
almost everywhere. This is the expected answer: the point mass is the part of $s$ that $\lambda$ does not see.

### The library around it

- `MeasureTheory.SignedMeasure.toJordanDecomposition_eq`: if a Jordan decomposition `j` has `j.toSignedMeasure = s`, then `s.toJordanDecomposition = j`. This is the form of the uniqueness for computations.
- `MeasureTheory.SignedMeasure.toJordanDecomposition_spec`: for each signed measure there are a measurable set $i$ with $0 \le s$ on $i$ and $s \le 0$ on $i^c$, and the two parts are given by `MeasureTheory.SignedMeasure.toMeasureOfZeroLE` and `MeasureTheory.SignedMeasure.toMeasureOfLEZero` on $i$ and $i^c$.
- `MeasureTheory.SignedMeasure.singularPart_mutuallySingular`: the singular parts of $s^+$ and $s^-$ with respect to $\mu$ are mutually singular, so the definition of $s_\perp$ is again a difference of mutually singular measures.
- `MeasureTheory.SignedMeasure.integrable_rnDeriv`: the density of a signed measure with respect to $\mu$ is integrable for $\mu$.
- `MeasureTheory.SignedMeasure.toJordanDecomposition_eq_of_eq_add_withDensity`: the Jordan decomposition of a sum $t + f\mu$ with $t$ singular, written with the Jordan parts of $t$ and the positive and negative parts of $f$.

### Exercises

1. (A) Let $s = \mu - \nu$ for finite measures $\mu$ and $\nu$, not necessarily mutually singular. Show that $s^+ \le \mu$ and $s^- \le \nu$. Hint: $s^+(E) = s(E \cap P) \le \mu(E \cap P)$.
2. (A) Let $c > 0$. Show that $(c s)^+ = c s^+$ and $(c s)^- = c s^-$, and that $(-s)^+ = s^-$. Use only the uniqueness part of the theorem.
3. (B) Let $s$ and $t$ be signed measures. Show by an example on a two point space that $(s + t)^+ = s^+ + t^+$ can fail. Show that it holds when $s$ and $t$ have a common Hahn decomposition $(P, N)$.
4. (B) Let $(P, N)$ be a Hahn decomposition of $s$. Show that $s_P$ and $s^N$, the measures of the definition in this section, do not depend on the choice of $(P, N)$. Deduce this both from the uniqueness theorem and directly from the proposition on uniqueness up to null sets in Section 5.
5. (B) Show that $s \le t$ in the order on vector measures if and only if $(t - s)^- = 0$.
6. (B) Let $\mu$ be σ-finite and let $s$ be absolutely continuous with respect to $\mu$. Show that $s_\perp = 0$ and that $s(E) = \int_E \frac{ds}{d\mu} \, d\mu$ for each measurable $E$.
7. (C) Let $s$ be a signed measure. Show that $s^+(E) = \sup \{ s(F) : F \subseteq E, \ F \text{ measurable} \}$ for each measurable $E$. Deduce a second proof of the uniqueness part of the theorem.

### Notes and history

The decomposition of a function of bounded variation as a difference of two increasing functions is the origin of the name of Jordan. The form for signed measures follows from the theorem of Hahn, and the uniqueness is the reason why the total variation $\lvert s \rvert = s^+ + s^-$ of Section 3 is well defined. Exercise 7 gives the description of $s^+$ as a supremum, which some texts take as the definition. The Lebesgue decomposition and the theorem of Radon and Nikodym pass from measures to signed measures through the two Jordan parts, as this section shows. Mathlib follows this route in `Mathlib.MeasureTheory.VectorMeasure.Decomposition.Lebesgue`. The book of Folland, *Real Analysis*, Section 3.1, treats the same material.

### Reference

<?reference?>
