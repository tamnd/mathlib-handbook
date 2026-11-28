---
title: The convergence theorem of Lévy
kind: theory
modules:
  - Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
  - Mathlib.MeasureTheory.Measure.LevyConvergence
explains:
  E3: [MeasureTheory.charFun, MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  E1: auto
families: []
requires: [V13, V15, V16, V18.C04, V18.C05, V18.C06, V18.C08]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The convergence theorem of Lévy

### Overview

To show that a sequence of probability measures converges weakly, the criterion of Section 5 asks for the convergence of $\int g \, d\mu_n$ for every bounded continuous $g$. The convergence theorem of Lévy reduces this to one family of functions, the functions $x \mapsto e^{i \langle x, t \rangle}$. Their integrals form the characteristic function $\varphi_\mu$. In a finite dimensional space, $\mu_n \to \mu$ weakly if and only if $\varphi_{\mu_n}(t) \to \varphi_\mu(t)$ for every $t$. Characteristic functions are often easy to compute, and the characteristic function of a sum of independent random variables is a product, so the theorem is the standard tool for the central limit theorem.

Section 4 of this chapter describes the API of characteristic functions. This section defines them, proves their basic properties, proves a bound of the tails of a measure by its characteristic function near $0$, and proves the theorem of Lévy. The proof has two steps: the bound gives the tightness of the sequence, and the theorem of Prokhorov of Section 6 then gives the limit points, which the uniqueness theorem of Section 4 identifies.

### Definitions

Throughout, $E$ is a real inner product space with the Borel σ-algebra, and $\langle \cdot, \cdot \rangle$ is its inner product.

**Definition (Characteristic function).** Let $\mu$ be a finite measure on $E$. Its *characteristic function* is the function $\varphi_\mu : E \to \mathbb{C}$,
$$\varphi_\mu(t) = \int e^{i \langle x, t \rangle} \, d\mu(x) = \int \cos \langle x, t \rangle \, d\mu(x) + i \int \sin \langle x, t \rangle \, d\mu(x).$$
The integrand has modulus $1$, so it is integrable for a finite measure.

::: mathlib
`MeasureTheory.charFun` · `Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic`

The definition needs only an inner product, `Inner ℝ E`, and takes any `Measure E`; for a measure that is not finite, the integrand is not integrable, and the Bochner integral gives the value $0$. The formula is `MeasureTheory.charFun_apply`, and on $\mathbb{R}$ it is `MeasureTheory.charFun_apply_real`.

<?decl MeasureTheory.charFun?>
:::

**Example (Point masses).** For $\delta_a$, $\varphi_{\delta_a}(t) = e^{i \langle a, t \rangle}$, which is `MeasureTheory.charFun_dirac`. For the measure $\frac{1}{2}(\delta_{-1} + \delta_1)$ on $\mathbb{R}$, the integral is linear in the measure, so
$$\varphi(t) = \frac{1}{2}\big(e^{-it} + e^{it}\big) = \cos t.$$

**Example (Uniform law).** Let $\mu$ be the uniform probability measure on $[-1, 1]$, with density $\frac{1}{2}$. For $t \ne 0$, the sine part vanishes by symmetry, and
$$\varphi_\mu(t) = \frac{1}{2} \int_{-1}^{1} \cos(t x) \, dx = \frac{\sin t}{t}.$$
The value at $t = 0$ is $1$. The function is real, as for every measure with $\mu(-A) = \mu(A)$.

**Example (Poisson law).** Let $\mu = \sum_{k \ge 0} e^{-\lambda} \frac{\lambda^k}{k!} \delta_k$ on $\mathbb{R}$, with $\lambda > 0$. The integral of a bounded function against a countable sum of measures is the sum of the integrals, so
$$\varphi_\mu(t) = \sum_{k \ge 0} e^{-\lambda} \frac{(\lambda e^{it})^k}{k!} = \exp\big(\lambda (e^{it} - 1)\big).$$

### Theorems and proofs

**Proposition (Basic properties).** Let $\mu$ and $\nu$ be finite measures on $E$.

1. $\varphi_\mu(0) = \mu(E)$ and $|\varphi_\mu(t)| \le \mu(E)$.
2. $\varphi_\mu(-t)$ is the complex conjugate of $\varphi_\mu(t)$.
3. $\varphi_\mu$ is continuous.
4. If $E$ is finite dimensional, the convolution $\mu * \nu$, the image of $\mu \otimes \nu$ under $(x, y) \mapsto x + y$, has $\varphi_{\mu * \nu} = \varphi_\mu \varphi_\nu$.

*Proof.* (1) The integrand is $1$ at $t = 0$, and its modulus is $1$, so $|\varphi_\mu(t)| \le \int 1 \, d\mu$. (2) The conjugate of $e^{i \theta}$ is $e^{-i \theta}$, and the integral commutes with conjugation, since conjugation is a continuous real linear map. (3) Let $t_n \to t$. Then $e^{i \langle x, t_n \rangle} \to e^{i \langle x, t \rangle}$ for every $x$, by the continuity of the inner product and of the exponential, and the moduli are bounded by $1$, which is integrable for $\mu$. The dominated convergence theorem of Chapter 5 gives $\varphi_\mu(t_n) \to \varphi_\mu(t)$. A space with an inner product is metric, so sequences suffice. (4) By the formula for the integral against an image measure and the theorem of Fubini of Chapter 6, applied to a bounded measurable function on $E \times E$,
$$\varphi_{\mu * \nu}(t) = \int \Big( \int e^{i \langle x + y, t \rangle} \, d\nu(y) \Big) d\mu(x) = \int e^{i \langle x, t \rangle} \, d\mu(x) \int e^{i \langle y, t \rangle} \, d\nu(y),$$
since $e^{i \langle x + y, t \rangle} = e^{i \langle x, t \rangle} e^{i \langle y, t \rangle}$. $\square$

::: mathlib
`MeasureTheory.charFun_conv` · `Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic`

The other parts are `MeasureTheory.charFun_zero`, `MeasureTheory.norm_charFun_le_one` for probability measures, `MeasureTheory.charFun_neg` and `MeasureTheory.continuous_charFun`. The convolution needs a space with a second countable topology, which holds in finite dimension.

<?decl MeasureTheory.charFun_conv?>
:::

**Lemma (Tails from the characteristic function).** Let $\mu$ be a probability measure on $\mathbb{R}$ and $r > 0$. Then
$$\mu(\{x : |x| > r\}) \le \frac{r}{2} \Big| \int_{-2/r}^{2/r} \big(1 - \varphi_\mu(t)\big) \, dt \Big|.$$

*Proof.* Put $\delta = 2/r$. For real $x \ne 0$,
$$\int_{-\delta}^{\delta} \big(1 - e^{itx}\big) \, dt = 2\delta - \frac{2 \sin(\delta x)}{x},$$
since the integral of $\sin(tx)$ over the symmetric interval is $0$. For $x = 0$ the integral is $0$. The integrand $(t, x) \mapsto 1 - e^{itx}$ is bounded and measurable on $[-\delta, \delta] \times \mathbb{R}$, and the product of Lebesgue measure on $[-\delta, \delta]$ with $\mu$ is finite, so the theorem of Fubini applies:
$$\frac{1}{\delta} \int_{-\delta}^{\delta} \big(1 - \varphi_\mu(t)\big) \, dt = 2 \int h(x) \, d\mu(x), \qquad h(x) = 1 - \frac{\sin(\delta x)}{\delta x},$$
with $h(0) = 0$. Since $|\sin y| \le |y|$, $h \ge 0$, so the left side is a real number that is at least $0$. For $|x| > r$, $\delta |x| > 2$, so $\frac{\sin(\delta x)}{\delta x} \le \frac{1}{\delta |x|} < \frac{1}{2}$ and $h(x) > \frac{1}{2}$. Hence
$$2 \int h \, d\mu \ge 2 \cdot \frac{1}{2} \mu(\{x : |x| > r\}).$$
The factor $\frac{1}{\delta}$ is $\frac{r}{2}$, which gives the claim. $\square$

For a probability measure $\mu$ on $E$ and a vector $z$, the image of $\mu$ under $x \mapsto \langle z, x \rangle$ is a probability measure on $\mathbb{R}$ with the characteristic function $s \mapsto \varphi_\mu(s z)$. The lemma applied to it bounds $\mu(\{x : |\langle z, x \rangle| > r\})$ by $\frac{r}{2} |\int_{-2/r}^{2/r} (1 - \varphi_\mu(t z)) \, dt|$.

::: mathlib
`MeasureTheory.measureReal_abs_gt_le_integral_charFun` · `Mathlib.MeasureTheory.Measure.IntegralCharFun`

The measure is real valued, `μ.real`, and the integral is an interval integral. The form for the projections is `MeasureTheory.measureReal_abs_inner_gt_le_integral_charFun`.

<?decl MeasureTheory.measureReal_abs_gt_le_integral_charFun?>
:::

**Lemma (Tightness).** Let $E$ be finite dimensional and $\mu_n$ probability measures on $E$. Suppose that $\varphi_{\mu_n}(t) \to f(t)$ for every $t \in E$, where $f$ is continuous at $0$. Then $\{\mu_n : n \in \mathbb{N}\}$ is tight.

*Proof.* First $f(0) = \lim \varphi_{\mu_n}(0) = 1$. Let $z$ be a unit vector and $\varepsilon > 0$. Choose $\eta > 0$ with $|1 - f(s)| < \varepsilon / 4$ for $\|s\| < \eta$, and $r > 0$ with $2 / r < \eta$. On $[-2/r, 2/r]$, the functions $t \mapsto 1 - \varphi_{\mu_n}(t z)$ are bounded by $2$ and tend to $1 - f(t z)$, and $f$ is measurable as a pointwise limit of continuous functions. Dominated convergence on the interval gives
$$\frac{r}{2} \Big| \int_{-2/r}^{2/r} \big(1 - \varphi_{\mu_n}(t z)\big) dt \Big| \to \frac{r}{2} \Big| \int_{-2/r}^{2/r} \big(1 - f(t z)\big) dt \Big| \le \frac{r}{2} \cdot \frac{4}{r} \cdot \frac{\varepsilon}{4} = \frac{\varepsilon}{2}.$$
By the lemma on tails for the projections, there is $N_z$ such that $\mu_n(\{x : |\langle z, x \rangle| > r\}) < \varepsilon$ for $n \ge N_z$. The same holds for every $r' \ge r$, since the sets decrease in $r$.

Let $e_1, \dots, e_d$ be an orthonormal basis of $E$, and choose $r$ as above for each $e_j$. If $\|x\| > r \sqrt{d}$, then $|\langle e_j, x \rangle| > r$ for some $j$, since $\|x\|^2 = \sum_j \langle e_j, x \rangle^2$. So for $n \ge N = \max_j N_{e_j}$,
$$\mu_n(\{x : \|x\| > r \sqrt{d}\}) < d \, \varepsilon.$$
For each of the finitely many $n < N$, the sets $\{\|x\| > R\}$ decrease to $\emptyset$ as $R \to \infty$, so $\mu_n(\{\|x\| > R\}) < d\varepsilon$ for large $R$, by continuity from above. Let $R_0$ be the largest of these radii and $r\sqrt{d}$. The closed ball of radius $R_0$ is compact, since $E$ is finite dimensional, and its complement has measure less than $d \varepsilon$ for every $\mu_n$. Since $\varepsilon$ is arbitrary, the set is tight. $\square$

::: mathlib
`MeasureTheory.isTightMeasureSet_of_tendsto_charFun` · `Mathlib.MeasureTheory.Measure.LevyConvergence`

The sequence is a sequence of terms of `Measure E` with instances `IsProbabilityMeasure`, and the conclusion is the tightness of `Set.range μ`. The reduction to projections is `MeasureTheory.isTightMeasureSet_range_of_tendsto_limsup_measureReal_inner_of_norm_eq_one`, with a limit superior in place of the index $N_z$.

<?decl MeasureTheory.isTightMeasureSet_of_tendsto_charFun?>
:::

**Theorem (Convergence theorem of Lévy).** Let $E$ be a finite dimensional real inner product space, and let $\mu_n$ and $\mu$ be probability measures on $E$. Then $\mu_n \to \mu$ weakly if and only if $\varphi_{\mu_n}(t) \to \varphi_\mu(t)$ for every $t \in E$.

::: mathlib
`MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_charFun` · `Mathlib.MeasureTheory.Measure.LevyConvergence`

The measures are terms of `ProbabilityMeasure E`, indexed by `ℕ` along `atTop`, and the space has the instance `FiniteDimensional ℝ E`. The converse direction alone is `MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_charFun`.

<?decl MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_charFun?>
:::

*Proof.* Suppose that $\mu_n \to \mu$. For fixed $t$, the functions $x \mapsto \cos \langle x, t \rangle$ and $x \mapsto \sin \langle x, t \rangle$ are bounded and continuous with real values. The criterion with real functions of Section 5 gives the convergence of their integrals, so $\varphi_{\mu_n}(t) \to \varphi_\mu(t)$. The same argument shows that $\nu \mapsto \varphi_\nu(t)$ is continuous on $P(E)$.

Conversely, suppose that $\varphi_{\mu_n}(t) \to \varphi_\mu(t)$ for every $t$. The limit $\varphi_\mu$ is continuous, by the proposition, so the lemma on tightness applies, and $S = \{\mu_n\}$ is tight. By the theorem of Prokhorov of Section 6, the closure $\overline{S}$ is compact in $P(E)$. Suppose that $\mu_n$ does not converge to $\mu$. Then there are an open set $V \ni \mu$ and infinitely many $n$ with $\mu_n \notin V$. These $\mu_n$ form a sequence in $\overline{S} \setminus V$, a closed subset of a compact set, so a compact set. The sequence has a cluster point $\nu \in \overline{S} \setminus V$. For each $t$, the map $\nu \mapsto \varphi_\nu(t)$ is continuous, so $\varphi_\nu(t)$ is a cluster point of a subsequence of $\varphi_{\mu_n}(t)$. That sequence converges to $\varphi_\mu(t)$, and $\mathbb{C}$ is Hausdorff, so $\varphi_\nu(t) = \varphi_\mu(t)$. The uniqueness theorem of Section 4, `MeasureTheory.Measure.ext_of_charFun`, applies to a finite dimensional space, which is complete and separable, and gives $\nu = \mu$. This contradicts $\nu \notin V$. So $\mu_n \to \mu$. $\square$

The proof of the converse has the form of a general principle: a sequence in a compact set with a unique cluster point converges to it. Tightness supplies the compactness, and the characteristic functions identify the cluster point.

### Examples

**Example (Point masses).** Let $a_n \to a$ in $E$. Then $\varphi_{\delta_{a_n}}(t) = e^{i \langle a_n, t \rangle} \to e^{i \langle a, t \rangle}$ for every $t$, so $\delta_{a_n} \to \delta_a$, as Section 5 shows directly.

**Example (Binomial laws and the Poisson law).** Let $\lambda > 0$ and let $\mu_n$ be the binomial law with parameters $n$ and $p = \lambda / n$, the convolution of $n$ copies of $(1 - p) \delta_0 + p \delta_1$. By the proposition,
$$\varphi_{\mu_n}(t) = \Big(1 + \frac{\lambda (e^{it} - 1)}{n}\Big)^n \to \exp\big(\lambda (e^{it} - 1)\big),$$
since $(1 + w/n)^n \to e^w$ for complex $w$. The limit is the characteristic function of the Poisson law with parameter $\lambda$, so the binomial laws converge weakly to the Poisson law.

**Example (Spreading normal laws).** Let $\mu_n$ be the normal law on $\mathbb{R}$ with mean $0$ and variance $n$. Its characteristic function is $e^{-n t^2 / 2}$, by `ProbabilityTheory.charFun_gaussianReal`. The limit is $1$ at $t = 0$ and $0$ elsewhere. It is not continuous at $0$, so the lemma on tightness does not apply, and indeed the sequence has no weak limit: the limit would have a continuous characteristic function equal to this limit, by the theorem.

**Example (Discrete uniform laws).** Let $\mu_n$ be the uniform law on $\{\frac{1}{n}, \dots, \frac{n}{n}\}$. Then
$$\varphi_{\mu_n}(t) = \frac{1}{n} \sum_{k = 1}^{n} e^{itk/n} \to \int_0^1 e^{itx} \, dx,$$
a limit of Riemann sums. The limit is the characteristic function of Lebesgue measure on $[0, 1]$, and the theorem gives the weak convergence of Section 5 again.

### The library around it

The file `Mathlib.MeasureTheory.Measure.LevyConvergence` splits the converse in two. The lemma `MeasureTheory.ProbabilityMeasure.tendsto_of_tight_of_separatesPoints` says that a tight family converges to $\mu$ if the integrals converge for every element of a star subalgebra of bounded continuous functions that separates points. The proof uses an ultrafilter in place of the cluster point of a sequence, and the uniqueness result `MeasureTheory.ext_of_forall_mem_subalgebra_integral_eq_of_pseudoEMetric_complete_countable` of Section 1. The trigonometric polynomials form such an algebra, and `MeasureTheory.ProbabilityMeasure.tendsto_charPoly_of_tendsto_charFun` gives the convergence of their integrals. For random variables, the theorem is `MeasureTheory.tendstoInDistribution_iff_tendsto_charFun`.

The characteristic function of a translate is `MeasureTheory.charFun_map_const_add`, and of a dilation on $\mathbb{R}$ is `MeasureTheory.charFun_map_mul`. The bound $|1 - \varphi_\mu(t)| \le 2$ for a probability measure is `MeasureTheory.norm_one_sub_charFun_le_two`. The integral of the character as a bounded continuous function is `MeasureTheory.charFun_eq_integral_innerProbChar`.

Common errors of a learner:

- Checking only the convergence of $\varphi_{\mu_n}$ to some function. The limit must be continuous at $0$, or the limit must be known to be a characteristic function.
- Using the theorem for a family indexed by a general filter. Mathlib states it for sequences indexed by `ℕ` along `atTop`.
- Expecting the convergence of $\mu_n(A)$ for every Borel set $A$. The theorem gives weak convergence only, and $\delta_{1/n} \to \delta_0$ with $\delta_{1/n}(\{0\}) = 0$.

### Exercises

1. (A) Compute the characteristic function of the uniform probability measure on $[0, 1]$, and check that it is $1$ at $0$ and continuous there.
2. (A) Show that $\varphi_\mu(t) = e^{i \langle a, t \rangle}$ for all $t$ implies $\mu = \delta_a$, with the uniqueness theorem.
3. (B) Let $\mu$ be a probability measure on $\mathbb{R}$. Show that $\varphi_\mu$ is uniformly continuous. Hint: bound $|e^{ixs} - 1|$ by $\min(2, |x s|)$.
4. (B) Let $\mu_n$ be the uniform probability measure on $[-\frac{1}{n}, \frac{1}{n}]$. Use the theorem of Lévy to show that $\mu_n \to \delta_0$.
5. (B) Let $X_n$ have the geometric law $\mu_n(\{k\}) = \frac{1}{n} (1 - \frac{1}{n})^{k - 1}$ for $k \ge 1$. Show that the laws of $X_n / n$ converge weakly to the exponential law with density $e^{-x}$ on $[0, \infty)$, whose characteristic function is $\frac{1}{1 - it}$.
6. (B) Show that if $\varphi_{\mu_n} \to \varphi_\mu$ pointwise, then $\int g \, d\mu_n \to \int g \, d\mu$ for every $g$ that is a finite linear combination of the functions $x \mapsto e^{i \langle x, t \rangle}$, without the theorem.
7. (C) Show by an example on $\mathbb{R}$ that the lemma on tightness fails without the continuity of $f$ at $0$, and by the uniform laws on $[-n, n]$ that the limit of the characteristic functions need not be a characteristic function.

### Notes and history

The characteristic function is the Fourier transform of the measure, with the sign and the normalization of probability theory. The theorem is named after Lévy, and the form of the converse that needs only a limit continuous at $0$ is often called the continuity theorem. The proof through tightness and the theorem of Prokhorov is the usual proof in textbooks of probability.

### Reference

<?reference?>
