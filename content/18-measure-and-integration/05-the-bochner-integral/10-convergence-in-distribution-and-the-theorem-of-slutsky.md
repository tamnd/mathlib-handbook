---
title: Convergence in distribution and the theorem of Slutsky
kind: theory
modules:
  - Mathlib.MeasureTheory.Function.ConvergenceInDistribution
explains:
  E3: [MeasureTheory.TendstoInDistribution.continuous_comp, MeasureTheory.TendstoInDistribution.continuous_comp_prodMk_of_tendstoInMeasure_const]
  E2: [MeasureTheory.TendstoInDistribution.prodMk_of_tendstoInMeasure_const, MeasureTheory.tendstoInDistribution_of_tendstoInMeasure_sub, MeasureTheory.TendstoInMeasure.tendstoInDistribution]
  E1: auto
lower:
  MeasureTheory.TendstoInDistribution.prodMk_of_tendstoInMeasure_const: "the step of the proof of the theorem of Slutsky, MeasureTheory.TendstoInDistribution.continuous_comp_prodMk_of_tendstoInMeasure_const, before the continuous map"
  MeasureTheory.tendstoInDistribution_of_tendstoInMeasure_sub: "a technical step of the proof of the theorem of Slutsky, MeasureTheory.TendstoInDistribution.continuous_comp_prodMk_of_tendstoInMeasure_const"
  MeasureTheory.TendstoInMeasure.tendstoInDistribution: "a special case of MeasureTheory.tendstoInDistribution_of_tendstoInMeasure_sub with a constant sequence"
families: []
requires: [V13, V18.C02, V18.C04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Convergence in distribution and the theorem of Slutsky

### Overview

Section 3 compares convergence almost everywhere with convergence in measure. Probability theory uses a third, weaker mode: convergence in distribution, which looks only at the laws of the random variables. This section defines it and proves two theorems on it. The continuous mapping theorem says that a continuous function keeps convergence in distribution. The theorem of Slutsky says that if $X_n \to Z$ in distribution and $Y_n \to c$ in probability, with $c$ a constant, then $g(X_n, Y_n) \to g(Z, c)$ in distribution for each continuous $g$. A typical use: if $X_n \to Z$ in distribution and $Y_n \to 1$ in probability, then $X_n Y_n \to Z$ and $X_n + Y_n \to Z + 1$.

The proof needs a criterion with Lipschitz test functions, and the section proves it first. Chapter 13 studies the topology of weak convergence in general. This section uses only its definition.

### Definitions

Throughout, a *random variable* with values in a topological space $E$ is a map $X : \Omega \to E$ on a probability space $(\Omega, \mu)$ that is almost everywhere equal to a measurable map, where $E$ has its Borel σ-algebra. Its *law* is the image measure $X_* \mu$, a probability measure on $E$. For a bounded measurable $h : E \to \mathbb{R}$, the image measure gives
$$\int_E h \, d(X_* \mu) = \int_\Omega h(X(\omega)) \, d\mu(\omega).$$
For nonnegative $h$ this is the formula for the integral against an image measure of Chapter 4, Section 2, and the general case follows with $h = h^+ - h^-$.

**Definition (convergence in distribution).** Let $X_n : \Omega_n \to E$ be random variables on probability spaces $(\Omega_n, \mu_n)$, and $Z : \Omega' \to E$ a random variable on $(\Omega', \mu')$. Then $X_n$ *converges in distribution* to $Z$ if
$$\int_{\Omega_n} h(X_n) \, d\mu_n \to \int_{\Omega'} h(Z) \, d\mu'$$
for each bounded continuous $h : E \to \mathbb{R}$.

The motivation is that many limit theorems of probability, such as the central limit theorem, say nothing about the values $X_n(\omega)$. They say only that the probabilities $\mu_n(X_n \in A)$ approach those of a limit law. The random variables may even live on different spaces. Bounded continuous test functions are the right class: indicator functions of sets would ask too much (Counterexample below).

First properties. The definition depends only on the laws $(X_n)_* \mu_n$ and $Z_* \mu'$, so a random variable with the same law as $Z$ is also a limit. If $\Omega_n = \Omega'$ and $X_n \to Z$ almost everywhere, then $X_n \to Z$ in distribution: for bounded continuous $h$, $h(X_n) \to h(Z)$ almost everywhere, with the constant bound $\sup |h|$, which is integrable for a probability measure, and the dominated convergence theorem of Section 3 applies.

::: mathlib
`MeasureTheory.TendstoInDistribution` · `Mathlib.MeasureTheory.Function.ConvergenceInDistribution`

`TendstoInDistribution X l Z μ μ'` is a structure with three fields: each `X i` is `AEMeasurable` for `μ i`, the limit `Z` is `AEMeasurable` for `μ'`, and the laws `(μ i).map (X i)` tend to `μ'.map Z` along the filter `l` in the type `ProbabilityMeasure E`. The topology of that type is the topology of weak convergence, in which convergence means the convergence of the integrals of bounded continuous functions, as in the definition.

<?decl MeasureTheory.TendstoInDistribution?>
:::

**Definition (convergence in probability).** For random variables $Y_n, Y : \Omega \to E$ on one probability space, with $E$ a normed space, $Y_n \to Y$ *in probability* if $Y_n \to Y$ in measure in the sense of Section 3: $\mu(\|Y_n - Y\| \ge \varepsilon) \to 0$ for each $\varepsilon > 0$.

### Theorems and proofs

In this part, $E$ and $E'$ are normed spaces with a countable base of their topology, and all random variables are measurable after a change on a null set. The countable base makes the Borel σ-algebra of $E \times E'$ the product of the Borel σ-algebras, so a pair $(X, Y)$ of random variables is a random variable.

**Theorem 1 (Continuous mapping).** Let $X_n \to Z$ in distribution with values in a topological space $E$, and let $g : E \to F$ be continuous into a topological space $F$. Then $g(X_n) \to g(Z)$ in distribution.

*Proof.* A continuous map is Borel measurable, so $g \circ X_n$ and $g \circ Z$ are random variables. Let $h : F \to \mathbb{R}$ be bounded and continuous. Then $h \circ g : E \to \mathbb{R}$ is bounded and continuous, and the definition, applied to $h \circ g$, gives $\int h(g(X_n)) \, d\mu_n \to \int h(g(Z)) \, d\mu'$. $\square$

::: mathlib
`MeasureTheory.TendstoInDistribution.continuous_comp` · `Mathlib.MeasureTheory.Function.ConvergenceInDistribution`

`Continuous g → TendstoInDistribution X l Z μ μ' → TendstoInDistribution (fun n ↦ g ∘ X n) l (g ∘ Z) μ μ'`, for `[OpensMeasurableSpace E]` and `[BorelSpace F]`. The filter `l` is arbitrary.

<?decl MeasureTheory.TendstoInDistribution.continuous_comp?>
:::

**Lemma 2 (Lipschitz test functions suffice).** Let $\nu_n, \nu$ be probability measures on a metric space $E$, and suppose that $\int f \, d\nu_n \to \int f \, d\nu$ for each bounded Lipschitz $f : E \to \mathbb{R}$. Then the same holds for each bounded continuous $f$.

*Proof.* Step 1: closed sets. Let $C \subseteq E$ be closed and nonempty, and $f_k(x) = \max(0, 1 - k \operatorname{dist}(x, C))$. Each $f_k$ is Lipschitz with values in $[0, 1]$, and $\mathbf{1}_C \le f_k$. For $x \notin C$, $\operatorname{dist}(x, C) > 0$ since $C$ is closed, so $f_k(x) = 0$ for large $k$. Thus the $f_k$ decrease to $\mathbf{1}_C$. For each $k$,
$$\limsup_n \nu_n(C) \le \lim_n \int f_k \, d\nu_n = \int f_k \, d\nu.$$
The theorem on decreasing sequences of Chapter 4, Section 2 applies, since $\int f_1 \, d\nu \le 1$, and gives $\int f_k \, d\nu \to \nu(C)$. So $\limsup_n \nu_n(C) \le \nu(C)$. The case $C = \emptyset$ is clear.

Step 2: continuous functions. Let $f$ be bounded and continuous. After an affine change $a f + b$ with $a > 0$, which does not change the claim, $0 < f < 1$. Fix $k \ge 1$ and let $F_i = \{f \ge i/k\}$, a closed set. Split $E$ into the sets $A_j = \{(j - 1)/k \le f < j/k\}$ with $1 \le j \le k$. For each probability measure $\rho$, the bounds $(j-1)/k \le f < j/k$ on $A_j$ give
$$\frac{1}{k} \sum_{i=1}^{k-1} \rho(F_i) \le \int f \, d\rho \le \frac{1}{k} + \frac{1}{k} \sum_{i=1}^{k-1} \rho(F_i),$$
because $\sum_j j \, \rho(A_j) = \sum_{i=0}^{k-1} \rho(F_i)$ and $\rho(F_0) = 1$. Step 1 gives
$$\limsup_n \int f \, d\nu_n \le \frac{1}{k} + \frac{1}{k} \sum_{i=1}^{k-1} \nu(F_i) \le \frac{1}{k} + \int f \, d\nu.$$
Let $k \to \infty$: $\limsup_n \int f \, d\nu_n \le \int f \, d\nu$. The same for $1 - f$ gives $\liminf_n \int f \, d\nu_n \ge \int f \, d\nu$. $\square$

**Lemma 3 (Small perturbations).** Let $X_n, Y_n : \Omega \to E$ be random variables on one probability space $(\Omega, \mu)$. If $X_n \to Z$ in distribution and $Y_n - X_n \to 0$ in probability, then $Y_n \to Z$ in distribution.

*Proof.* By Lemma 2 it suffices to test with a bounded Lipschitz $f$. Let $L$ be its Lipschitz constant and $M$ a bound for $|f(x) - f(y)|$. Fix $\varepsilon > 0$ and put $B_n = \{\|Y_n - X_n\| \ge \varepsilon\}$. On $\Omega \setminus B_n$, $|f(Y_n) - f(X_n)| \le L \varepsilon$, and on $B_n$ it is at most $M$. So
$$\Big| \int f(Y_n) \, d\mu - \int f(X_n) \, d\mu \Big| \le \int |f(Y_n) - f(X_n)| \, d\mu \le L \varepsilon + M \mu(B_n).$$
The hypothesis gives $\mu(B_n) \to 0$, and $\int f(X_n) \, d\mu \to \int f(Z) \, d\mu'$. Thus $\limsup_n |\int f(Y_n) \, d\mu - \int f(Z) \, d\mu'| \le L \varepsilon$ for each $\varepsilon > 0$. $\square$

**Theorem 4 (Slutsky).** Let $X_n : \Omega \to E$ and $Y_n : \Omega \to E'$ be random variables on one probability space, with $X_n \to Z$ in distribution and $Y_n \to c$ in probability for a constant $c \in E'$. Let $g : E \times E' \to F$ be continuous. Then $g(X_n, Y_n) \to g(Z, c)$ in distribution.

*Proof.* Give $E \times E'$ the norm $\|(x, y)\| = \max(\|x\|, \|y\|)$, whose topology is the product topology. The map $x \mapsto (x, c)$ is continuous, so Theorem 1 gives $(X_n, c) \to (Z, c)$ in distribution. The difference $(X_n, Y_n) - (X_n, c) = (0, Y_n - c)$ has the norm $\|Y_n - c\|$, so it tends to $0$ in probability. Lemma 3 gives $(X_n, Y_n) \to (Z, c)$ in distribution, and Theorem 1 for $g$ gives the claim. $\square$

::: mathlib
`MeasureTheory.TendstoInDistribution.continuous_comp_prodMk_of_tendstoInMeasure_const` · `Mathlib.MeasureTheory.Function.ConvergenceInDistribution`

Theorem 4 for a countably generated filter `l`, with the hypotheses `Continuous g`, `TendstoInDistribution X l Z (fun _ ↦ μ'') μ'`, `TendstoInMeasure μ'' Y l (fun _ ↦ c)` and `∀ i, AEMeasurable (Y i) μ''`. The pair alone is `MeasureTheory.TendstoInDistribution.prodMk_of_tendstoInMeasure_const`, and Lemma 3 is `MeasureTheory.tendstoInDistribution_of_tendstoInMeasure_sub`.

<?decl MeasureTheory.TendstoInDistribution.continuous_comp_prodMk_of_tendstoInMeasure_const?>
:::

**Corollary 5 (Convergence in probability).** If $X_n \to Z$ in probability on one probability space, then $X_n \to Z$ in distribution.

*Proof.* The constant sequence $Z$ tends to $Z$ in distribution. Apply Lemma 3 to $Z$ and $X_n$. $\square$

**Corollary 6 (The pair).** Let $X_n : \Omega \to E$ and $Y_n : \Omega \to E'$ be random variables on one probability space, with $X_n \to Z$ in distribution and $Y_n \to c$ in probability for a constant $c \in E'$. Then $(X_n, Y_n) \to (Z, c)$ in distribution in $E \times E'$.

*Proof.* This is the step before the last one in the proof of Theorem 4: Theorem 1 gives $(X_n, c) \to (Z, c)$, and Lemma 3 replaces $(X_n, c)$ by $(X_n, Y_n)$. $\square$

::: mathlib
`MeasureTheory.TendstoInDistribution.prodMk_of_tendstoInMeasure_const` · `Mathlib.MeasureTheory.Function.ConvergenceInDistribution`

Corollary 6, with the same hypotheses as the Mathlib form of Theorem 4 except `Continuous g`. Lemma 3 is `MeasureTheory.tendstoInDistribution_of_tendstoInMeasure_sub`, with the hypothesis `TendstoInMeasure μ'' (Y - X) l 0` and `∀ i, AEMeasurable (Y i) μ''`. Corollary 5 is `MeasureTheory.TendstoInMeasure.tendstoInDistribution`. It needs only an extended distance on the target, and asks `[l.NeBot]` and `∀ i, AEMeasurable (X i) μ'`.

<?decl MeasureTheory.TendstoInDistribution.prodMk_of_tendstoInMeasure_const?>
<?decl MeasureTheory.tendstoInDistribution_of_tendstoInMeasure_sub?>
<?decl MeasureTheory.TendstoInMeasure.tendstoInDistribution?>
:::

### Examples

**Example (sums and products).** Let $X_n \to Z$ in distribution in $\mathbb{R}$ and $Y_n \to c$ in probability. Theorem 4 with $g(x, y) = x + y$ gives $X_n + Y_n \to Z + c$, and with $g(x, y) = xy$ gives $X_n Y_n \to cZ$. This is the step that lets a statistician replace an unknown scale by a consistent estimate of it: if $Y_n \to c > 0$ in probability, the quotient $X_n / Y_n$ tends to $Z / c$, with $g(x, y) = x / \max(y, c/2)$, which is continuous and agrees with $x / y$ when $y > c/2$, and Lemma 3 handles the event $Y_n \le c/2$, whose probability tends to $0$.

**Example (a squared limit).** Let $X_n \to Z$ in distribution in $\mathbb{R}$, where $Z$ has the law $\frac12 (\delta_{-1} + \delta_1)$. By Theorem 1 with $g(x) = x^2$, $X_n^2 \to 1$ in distribution: the law of $Z^2$ is $\delta_1$.

**Counterexample (two limits in distribution do not add).** On $\Omega = \{0, 1\}$ with $\mu(\{0\}) = \mu(\{1\}) = \frac12$, let $Z(\omega) = 1$ if $\omega = 1$ and $Z(\omega) = -1$ if $\omega = 0$. Let $X_n = Z$ and $Y_n = -Z$. Then $Y_n$ has the same law as $Z$, so $X_n \to Z$ and $Y_n \to Z$ in distribution. But $X_n + Y_n = 0$, while $Z + Z = 2Z$ has the law $\frac12(\delta_{-2} + \delta_2)$. Theorem 4 needs the second limit to be a constant.

**Counterexample (indicator test functions).** Let $X_n = 1/n$, a constant on any probability space. Then $X_n \to 0$ in distribution, since $h(1/n) \to h(0)$ for continuous $h$. But with $h = \mathbf{1}_{(-\infty, 0]}$, $\int h(X_n) = 0$ for all $n$ and $\int h(0) = 1$. So the definition cannot use all bounded measurable test functions.

### The library around it

The file `Mathlib.MeasureTheory.Function.ConvergenceInDistribution` builds on the type `MeasureTheory.ProbabilityMeasure` and its topology, which Chapter 13 studies. The proof of Lemma 3 there uses the criterion `MeasureTheory.tendsto_iff_forall_lipschitz_integral_tendsto` of `Mathlib.MeasureTheory.Measure.Portmanteau`, which is Lemma 2. Corollary 5 is `MeasureTheory.TendstoInMeasure.tendstoInDistribution`, and the sum of Example 1 is `MeasureTheory.TendstoInDistribution.add_of_tendstoInMeasure_const`.

The definition allows a family indexed by a filter `l` and, for each index, its own probability space `Ω i`. Slutsky's theorem needs one space `Ω''` for `X n` and `Y n`, written `fun _ ↦ μ''`, because the difference `Y n - X n` must make sense.

Common errors of a learner:

- Expecting `TendstoInDistribution` to imply convergence in measure. The random variables need not live on one space, and even on one space the first counterexample shows that the laws can converge while the values do not.
- Forgetting that the measures must be probability measures: the structure asks for `[∀ i, IsProbabilityMeasure (μ i)]` and `[IsProbabilityMeasure μ']`.

### Exercises

1. (A) Show that if $X_n = x_n$ are constants in $\mathbb{R}$ and $x_n \to x$, then $X_n \to x$ in distribution.
2. (A) Let $X_n \to Z$ in distribution in $\mathbb{R}$. Show that $3 X_n - 1 \to 3 Z - 1$ and $\sin X_n \to \sin Z$ in distribution.
3. (B) Let $X_n \to Z$ in distribution in $\mathbb{R}$, and let $a_n \to a$ be real numbers. Show that $a_n X_n \to a Z$ in distribution.
4. (B) Show that if $X_n \to c$ in distribution for a constant $c$, and all $X_n$ live on one space, then $X_n \to c$ in probability. *Hint:* use Step 1 of Lemma 2 for the closed set $\{x : |x - c| \ge \varepsilon\}$.
5. (B) In Step 2 of Lemma 2, check the identity $\sum_{j=1}^{k} j \, \rho(A_j) = \sum_{i=0}^{k-1} \rho(F_i)$.
6. (B) Let $X_n \to Z$ in distribution in $\mathbb{R}$ and $Y_n \to 0$ in probability. Show that $X_n Y_n \to 0$ in probability, not only in distribution.
7. (C) Show that convergence in distribution in $\mathbb{R}$ implies $\mu_n(X_n \le t) \to \mu'(Z \le t)$ at each $t$ with $\mu'(Z = t) = 0$. *Hint:* bound $\mathbf{1}_{(-\infty, t]}$ above and below by Lipschitz functions.

### Notes and history

The theorem carries the name of Evgeny Slutsky, and it is the standard tool to combine a limit in distribution with consistent estimates in statistics. Convergence in distribution is also called weak convergence of the laws, or convergence in law. Lemma 2 is one part of the portmanteau theorem, which Chapter 13 proves in full.

### Reference

<?reference?>
