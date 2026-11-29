---
title: Integrability of powers and inequalities for averages
kind: theory
modules:
  - Mathlib.Analysis.SpecialFunctions.NonIntegrable
  - Mathlib.Analysis.SpecialFunctions.Pow.Integral
  - Mathlib.Analysis.SpecialFunctions.JapaneseBracket
  - Mathlib.Analysis.SpecialFunctions.Pochhammer
  - Mathlib.Analysis.SpecialFunctions.MulExpNegMulSqIntegral
explains:
  E2: [not_intervalIntegrable_of_tendsto_norm_atTop_of_deriv_isBigO_punctured, not_intervalIntegrable_of_tendsto_norm_atTop_of_deriv_isBigO_filter, not_intervalIntegrable_of_sub_inv_isBigO_punctured, intervalIntegrable_sub_inv_iff, MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul, MeasureTheory.locallyIntegrable_of_norm_le_rpow, integrable_one_add_norm, descPochhammer_eval_le_sum_descFactorial, descPochhammer_eval_div_factorial_le_sum_choose, dist_integral_mulExpNegMulSq_comp_le]
  E1: auto
lower:
  not_intervalIntegrable_of_tendsto_norm_atTop_of_deriv_isBigO_punctured: "a test for non-integrability by the fundamental theorem of calculus, a tool for the case of 1/x"
  not_intervalIntegrable_of_tendsto_norm_atTop_of_deriv_isBigO_filter: "the general form with a filter of the punctured test, used to cover one-sided limits"
  not_intervalIntegrable_of_sub_inv_isBigO_punctured: "the punctured test applied to the primitive log of the distance to c"
  intervalIntegrable_sub_inv_iff: "the translate of intervalIntegrable_inv_iff, a corollary of the punctured test"
  MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul: "the variant with strict level sets of the layer-cake formula MeasureTheory.lintegral_rpow_eq_lintegral_meas_le_mul"
  MeasureTheory.locallyIntegrable_of_norm_le_rpow: "a sufficient condition for local integrability by a sum over dyadic shells"
  integrable_one_add_norm: "a decay condition for integrability on a finite-dimensional space, used for Schwartz functions"
  descPochhammer_eval_le_sum_descFactorial: "a special case of the Jensen inequality for a convex polynomial"
  descPochhammer_eval_div_factorial_le_sum_choose: "the form for binomial coefficients of descPochhammer_eval_le_sum_descFactorial, after division by n factorial"
  dist_integral_mulExpNegMulSq_comp_le: "an estimate inside the proof that a separating algebra of functions determines a finite measure"
families: []
requires: [V13, V15.C01, V15.C02, V15.C03, V15.C05, V15.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Integrability of powers and inequalities for averages

### Overview

Section 3 of this chapter collects the integrability facts for the elementary functions. This section proves the results of that list whose proofs need an idea. The first group decides when a function fails to be integrable. The test is simple: if $\|f(x)\| \to \infty$ at a point $c$ and $f'$ is bounded by a multiple of $g$ near $c$, then $g$ is not integrable near $c$, because the fundamental theorem of calculus would make $f$ bounded. With $f(x) = \log|x - c|$ this decides the integrability of $1/(x - c)$.

The second group proves integrability of powers of the norm on a space $E$ of finite dimension $d$. The function $\|x\|^{-\alpha}$ is integrable near $0$ for $\alpha < d$, and $(1 + \|x\|)^{-r}$ is integrable on all of $E$ for $r > d$. One method gives both: cut $E$ into dyadic shells $\{2^k < \|x\| \le 2^{k+1}\}$, bound the function on each shell, and sum a geometric series. The section also proves the variant with strict level sets of the layer-cake formula of Section 3.

The third group consists of two inequalities for averages. The first is a Jensen inequality for binomial coefficients: the descending Pochhammer polynomial $x(x - 1)\cdots(x - n + 1)$ is convex on $[n - 1, \infty)$. The second compares the integrals of the bounded function $f e^{-\varepsilon f^2}$ for two finite measures that agree on an algebra of test functions. It is the key estimate in the proof that such an algebra determines a finite measure.

The proofs use the integral of Volume 18: the Lebesgue integral, the theorem of Tonelli, the theorem of dominated convergence, and the fundamental theorem of calculus for an integrable derivative.

### Definitions

**Definition (Interval integrability).** Let $a, b \in \mathbb{R}$ and let $g$ be a function on $\mathbb{R}$ with values in a normed space. The function $g$ is interval integrable on $a, b$ if it is integrable for Lebesgue measure on the interval between $a$ and $b$, in either order. The set $[a, b]$ if $a \le b$, or $[b, a]$ if $b < a$, is written $I(a, b)$ below.

The order of $a$ and $b$ does not matter, so the statements below need no case split on it. Mathlib writes `IntervalIntegrable g volume a b` and `Set.uIcc a b` for the interval.

**Definition (Local integrability).** A function $f$ on a topological space with a measure $\mu$ is locally integrable if each point has a neighborhood on which $f$ is $\mu$-integrable.

On a space in which closed balls are compact, $f$ is locally integrable if and only if it is integrable on each ball. The function $1/x$ on $\mathbb{R}$ is not locally integrable, by the next part, and $|x|^{-1/2}$ is.

**Definition (Descending Pochhammer polynomial).** For $n \in \mathbb{N}$, the descending Pochhammer polynomial is $P_n(x) = x(x - 1)\cdots(x - n + 1)$, with $P_0 = 1$.

For a natural number $p$, $P_n(p)$ is the descending factorial $p(p - 1)\cdots(p - n + 1)$, and $P_n(p) = n!\binom{p}{n}$. For $p < n$ one factor is $0$, so $P_n(p) = 0$. The roots of $P_n$ are $0, 1, \dots, n - 1$. In Mathlib this is `descPochhammer ℝ n`, and the descending factorial is `Nat.descFactorial`, with `Nat.descFactorial_eq_factorial_mul_choose`.

### Theorems and proofs

**Theorem (A growing primitive).** Let $f$ be differentiable at each point near $c$ other than $c$, with values in a normed space, and let $\|f(x)\| \to \infty$ as $x \to c$ with $x \ne c$. Let $g$ be a function with $\|f'(x)\| \le C\|g(x)\|$ for all $x \ne c$ near $c$. If $a \ne b$ and $c \in I(a, b)$, then $g$ is not interval integrable on $a, b$.

*Proof.* Assume that $g$ is interval integrable on $a, b$, and let $a < b$; the other order is the same. Since $c \in [a, b]$ and $a < b$, at least one of $c < b$ and $a < c$ holds. Let $c < b$; the case $a < c$ is symmetric. Choose $\delta > 0$ with $c + \delta \le b$ such that $f$ is differentiable on $(c, c + \delta]$ and $\|f'\| \le C\|g\|$ there. Then $f'$ is integrable on $(c, c + \delta]$, because $g$ is. For $c < x < c + \delta$ the fundamental theorem of calculus for an integrable derivative (Volume 18) gives
$$f(c + \delta) - f(x) = \int_x^{c + \delta} f'(t)\,dt, \qquad \|f(x)\| \le \|f(c + \delta)\| + C \int_c^{c + \delta} \|g(t)\|\,dt.$$
The right side does not depend on $x$. So $\|f(x)\|$ stays bounded as $x \to c$ from the right, and this contradicts $\|f(x)\| \to \infty$. $\square$

::: mathlib
`not_intervalIntegrable_of_tendsto_norm_atTop_of_deriv_isBigO_punctured` · `Mathlib.Analysis.SpecialFunctions.NonIntegrable`

The hypotheses are filter statements for `nhdsWithin c {c}ᶜ`: eventual differentiability, `Tendsto (fun x ↦ ‖f x‖) _ atTop` and `deriv f =O[_] g`. The conclusion is `¬IntervalIntegrable g volume a b` for `a ≠ b` and `c ∈ Set.uIcc a b`.

<?decl not_intervalIntegrable_of_tendsto_norm_atTop_of_deriv_isBigO_punctured?>
:::

The proof uses only one side of $c$. Mathlib states the general form with a filter $l$ in place of the punctured neighborhood: `not_intervalIntegrable_of_tendsto_norm_atTop_of_deriv_isBigO_filter`. The filter must satisfy $I(a, b) \in l$, and the closed interval between two points that tend to $l$ must tend to $l$ (the class `Filter.TendstoIxxClass`). The filter of right neighborhoods of $c$ is an example, and it gives the test at an end point $c = a$.

**Corollary (Comparison with $1/(x - c)$).** Let $1/(x - c) = O(g(x))$ as $x \to c$ with $x \ne c$. If $a \ne b$ and $c \in I(a, b)$, then $g$ is not interval integrable on $a, b$.

*Proof.* Let $f(x) = \log|x - c|$. For $x \ne c$, $f'(x) = 1/(x - c)$ by the derivative of $\log|x|$ of Chapter 5, Section 2, and $|f(x)| \to \infty$ as $x \to c$. The hypothesis says that $f' = O(g)$ near $c$. The theorem applies. $\square$

This is `not_intervalIntegrable_of_sub_inv_isBigO_punctured`.

**Corollary (Integrability of $1/(x - c)$).** The function $x \mapsto 1/(x - c)$ is interval integrable on $a, b$ if and only if $a = b$ or $c \notin I(a, b)$.

*Proof.* If $a = b$, the interval has measure $0$. If $c \notin I(a, b)$, the function is continuous on the compact interval $I(a, b)$, so it is bounded and integrable there. Conversely, if $a \ne b$ and $c \in I(a, b)$, apply the previous corollary with $g(x) = 1/(x - c)$. $\square$

This is `intervalIntegrable_sub_inv_iff`. The case $c = 0$ is `intervalIntegrable_inv_iff` of Section 3. Mathlib gives the junk value $1/0 = 0$ at $x = c$, and this one value changes nothing, since a point has measure $0$.

**Proposition (Layer cake with strict level sets).** Let $f \ge 0$ be a measurable function on a measure space $(X, \mu)$, and let $p > 0$. Then
$$\int_X f^p\,d\mu = p\int_0^\infty \mu\{x : f(x) > t\}\,t^{p-1}\,dt,$$
as integrals with values in $[0, \infty]$.

*Proof idea.* For each $x$, $f(x)^p = \int_0^{f(x)} p t^{p-1}\,dt = \int_0^\infty \mathbf{1}_{\{t < f(x)\}}\,p t^{p-1}\,dt$. Integrate over $x$ and exchange the two integrals by the theorem of Tonelli. The integral over $x$ of the indicator of $\{t < f(x)\}$ is $\mu\{f > t\}$. $\square$

The version with $\mu\{f \ge t\}$ is `MeasureTheory.lintegral_rpow_eq_lintegral_meas_le_mul` of Section 3. For $s < t$, $\mu\{f > t\} \le \mu\{f \ge t\} \le \mu\{f > s\}$. So the two functions of $t$ agree at each point where the decreasing function $t \mapsto \mu\{f > t\}$ is continuous, that is, at all $t$ except countably many, and the two integrals over $t$ agree. The strict form is `MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul`, and both follow from the general layer-cake formulas `MeasureTheory.lintegral_comp_eq_lintegral_meas_lt_mul` and `MeasureTheory.lintegral_comp_eq_lintegral_meas_le_mul`. Tonelli's theorem needs a σ-finite measure. Mathlib proves the formulas for every measure, with a separate argument for the part of $X$ that is not σ-finite.

For the next two results let $E$ be a real normed space of finite dimension $d$, with an additive Haar measure $\mu$, such as Lebesgue measure on $\mathbb{R}^d$. Volume 18 proves the scaling law $\mu(\bar B(0, r)) = r^d\,\mu(\bar B(0, 1))$ for the closed balls, and $\mu(\bar B(0, 1))$ is finite. So the shell $\{s < \|x\| \le r\}$ has measure at most $r^d \mu(\bar B(0, 1))$.

**Theorem (Local integrability under a power bound).** Let $d \ge 1$, let $\alpha < d$, and let $f$ be an almost everywhere strongly measurable function on $E$ with $\|f(x)\| \le C\|x\|^{-\alpha}$ for almost all $x$. Then $f$ is locally integrable.

*Proof.* Each point has a neighborhood inside a closed ball $\bar B(0, R)$. So it suffices to prove that $h(x) = \|x\|^{-\alpha}$ is integrable on $\bar B(0, R)$, since $f$ is measurable and $\|f\| \le Ch$. If $\alpha \le 0$, then $h \le R^{-\alpha}$ on the ball, which has finite measure. Let $0 < \alpha < d$. The point $0$ has measure $0$, because $\mu(\bar B(0, r)) = r^d \mu(\bar B(0, 1)) \to 0$ as $r \to 0$; here $d \ge 1$ is used. The rest of the ball is the union of the shells $S_k = \{2^{-k-1}R < \|x\| \le 2^{-k}R\}$ for $k \ge 0$. On $S_k$, $h \le (2^{-k-1}R)^{-\alpha}$, and $\mu(S_k) \le (2^{-k}R)^d \mu(\bar B(0, 1))$. So
$$\int_{\bar B(0, R)} h\,d\mu \le \sum_{k \ge 0} 2^{\alpha} R^{d - \alpha} \mu(\bar B(0, 1))\,2^{-k(d - \alpha)},$$
a geometric series with ratio $2^{-(d - \alpha)} < 1$. $\square$

::: mathlib
`MeasureTheory.locallyIntegrable_of_norm_le_rpow` · `Mathlib.Analysis.SpecialFunctions.Pow.Integral`

The hypotheses are `1 ≤ Module.finrank ℝ E`, `α < Module.finrank ℝ E`, the bound `∀ᵐ x ∂μ, ‖f x‖ ≤ C * ‖x‖ ^ (-α)` and `AEStronglyMeasurable f μ`, for an `IsAddHaarMeasure`. The conclusion is `LocallyIntegrable f μ`.

<?decl MeasureTheory.locallyIntegrable_of_norm_le_rpow?>
:::

Mathlib assumes $d \ge 1$, and the proof above uses it at one step: the point $0$ has measure $0$. For $d = 0$ the space is $\{0\}$, and the Haar measure gives this point a positive mass.

**Theorem (Decay at infinity).** Let $r > d$. Then $x \mapsto (1 + \|x\|)^{-r}$ is integrable on $E$.

*Proof.* On $\bar B(0, 1)$ the function is at most $1$, and the ball has finite measure. The rest of $E$ is the union of the shells $T_k = \{2^k < \|x\| \le 2^{k+1}\}$ for $k \ge 0$. On $T_k$, $(1 + \|x\|)^{-r} \le 2^{-kr}$, since $r > d \ge 0$. The measure of $T_k$ is at most $2^{(k+1)d}\mu(\bar B(0, 1))$. So the integral over the union of the shells is at most $2^d \mu(\bar B(0, 1)) \sum_{k \ge 0} 2^{-k(r - d)}$, a geometric series with ratio $2^{-(r - d)} < 1$. $\square$

::: mathlib
`integrable_one_add_norm` · `Mathlib.Analysis.SpecialFunctions.JapaneseBracket`

`↑(Module.finrank ℝ E) < r → Integrable (fun x ↦ (1 + ‖x‖) ^ (-r)) μ` for an `IsAddHaarMeasure`. The version for the Japanese bracket $(1 + \|x\|^2)^{1/2}$ is `integrable_rpow_neg_one_add_norm_sq`. The proof in Mathlib uses the layer-cake formula in place of the shells.

<?decl integrable_one_add_norm?>
:::

**Lemma (Convexity of $P_n$).** For each $n$, $P_n$ is nondecreasing and convex on $[n - 1, \infty)$.

*Proof.* For $n = 0$, $P_0 = 1$. Let $n \ge 1$. By the product rule, $P_n'(x) = \sum_{k=0}^{n-1} \prod_{j \ne k} (x - j)$, with $j$ in $\{0, \dots, n - 1\}$. For $x \ge n - 1$ each factor $x - j$ is nonnegative and increasing in $x$. A product of nonnegative increasing functions is nonnegative and increasing, so $P_n' \ge 0$ and $P_n'$ is increasing on $[n - 1, \infty)$. By the mean value theorem of Chapter 3, $P_n$ is nondecreasing there, and a function with an increasing derivative is convex. $\square$

**Theorem (Jensen inequality for binomial coefficients).** Let $w_1, \dots, w_k \ge 0$ with $\sum_i w_i = 1$, let $p_1, \dots, p_k \in \mathbb{N}$, and let $m = \sum_i w_i p_i$. If $m \ge n - 1$, then
$$P_n(m) \le \sum_i w_i\,p_i(p_i - 1)\cdots(p_i - n + 1), \qquad \frac{P_n(m)}{n!} \le \sum_i w_i \binom{p_i}{n}.$$

*Proof.* For $n = 0$ both sides of the first inequality are $1$. Let $n \ge 1$, and define $\varphi(x) = P_n(\max(x, n - 1))$. The function $x \mapsto \max(x, n - 1)$ is convex, and $P_n$ is convex and nondecreasing on $[n - 1, \infty)$ by the lemma. So $\varphi$ is convex on $\mathbb{R}$: for $x, y \in \mathbb{R}$ and $0 \le s \le 1$, $\max((1 - s)x + sy, n - 1) \le (1 - s)\max(x, n - 1) + s\max(y, n - 1)$, and monotonicity and convexity of $P_n$ give the inequality for $\varphi$. Next, $\varphi(p) = p(p - 1)\cdots(p - n + 1)$ for every natural $p$. For $p \ge n - 1$ this is the definition. For $p < n - 1$, $\varphi(p) = P_n(n - 1) = 0$, because $n - 1$ is a root, and the descending factorial is $0$, because $p < n$. The Jensen inequality for the convex function $\varphi$ and the weights $w_i$ gives $\varphi(m) \le \sum_i w_i \varphi(p_i)$. Since $m \ge n - 1$, $\varphi(m) = P_n(m)$. Divide by $n!$ and use $p(p - 1)\cdots(p - n + 1) = n!\binom{p}{n}$ for the second form. $\square$

The Jensen inequality for finitely many points follows from the definition of convexity by induction on the number of points. Mathlib uses the same function $\varphi$, written as a piecewise function on `Set.Ici (n - 1)`, with `convexOn_descPochhammer_eval` and `ConvexOn.map_sum_le`.

::: mathlib
`descPochhammer_eval_le_sum_descFactorial` · `Mathlib.Analysis.SpecialFunctions.Pochhammer`

The hypotheses are `∀ i ∈ t, 0 ≤ w i`, `∑ i ∈ t, w i = 1` and `↑n - 1 ≤ ∑ i ∈ t, w i * ↑(p i)`. The conclusion compares `Polynomial.eval (∑ i ∈ t, w i * ↑(p i)) (descPochhammer ℝ n)` with `∑ i ∈ t, w i * ↑((p i).descFactorial n)`. The form with `Nat.choose` is `descPochhammer_eval_div_factorial_le_sum_choose`.

<?decl descPochhammer_eval_le_sum_descFactorial?>
:::

The last result is an estimate for integrals. Let $\varepsilon > 0$ and $\varphi_\varepsilon(x) = x e^{-\varepsilon x^2}$, the cut-off of Section 4 of this chapter. Section 4 proves $|\varphi_\varepsilon(x)| \le \varepsilon^{-1/2}$ and $|\varphi_\varepsilon(x) - \varphi_\varepsilon(y)| \le |x - y|$ for all $x, y$. For a function $g$ the composite $\varphi_\varepsilon \circ g$ is bounded by $\varepsilon^{-1/2}$, even if $g$ is not bounded.

**Lemma (The cut-off of an element of the algebra).** Let $P$ and $P'$ be finite measures on a topological space $E$, and let $\mathcal{A}$ be an algebra of bounded continuous real functions on $E$ with $\int g\,dP = \int g\,dP'$ for all $g \in \mathcal{A}$. Then $\int \varphi_\varepsilon \circ g\,dP = \int \varphi_\varepsilon \circ g\,dP'$ for each $g \in \mathcal{A}$.

*Proof.* Put $g_n = g\,(1 - \varepsilon g^2/n)^n$. Each $g_n$ is a polynomial in $g$, so $g_n \in \mathcal{A}$, and $\int g_n\,dP = \int g_n\,dP'$. As $n \to \infty$, $(1 + y/n)^n \to e^y$ by Chapter 5, Section 1, so $g_n \to \varphi_\varepsilon \circ g$ pointwise. For $n \ge \varepsilon \sup |g|^2$, $0 \le 1 - \varepsilon g^2/n \le 1$, so $|g_n| \le \sup|g|$. The constant $\sup|g|$ is integrable for a finite measure. Dominated convergence gives the limit of both sides. $\square$

**Theorem (Comparison of two measures through the cut-off).** Let $E$ be a complete separable metric space with its Borel sets, let $P$ and $P'$ be finite measures on $E$, and let $\mathcal{A}$ be an algebra of bounded continuous real functions that separates the points of $E$. If $\int g\,dP = \int g\,dP'$ for all $g \in \mathcal{A}$, then for each bounded continuous $f$ and each $\varepsilon > 0$,
$$\Bigl|\int \varphi_\varepsilon \circ f\,dP - \int \varphi_\varepsilon \circ f\,dP'\Bigr| \le 6\sqrt{\varepsilon}.$$

*Proof.* If $P = P' = 0$, both integrals are $0$. Otherwise $M = \max(P(E), P'(E)) > 0$. A finite measure on a complete separable metric space is inner regular (Volume 18), so there is a compact set $K$ with $P(E \setminus K) < \varepsilon$ and $P'(E \setminus K) < \varepsilon$. By the theorem of Stone and Weierstrass (Volume 13, Chapter 11, Section 6), the restrictions of $\mathcal{A}$ to $K$ are dense in the continuous functions on $K$, so there is $g \in \mathcal{A}$ with $|g - f| < \sqrt{\varepsilon}/M$ on $K$. Write $I_Q(h) = \int \varphi_\varepsilon \circ h\,dQ$ and $J_Q(h) = \int_K \varphi_\varepsilon \circ h\,dQ$. Then
$$I_P(f) - I_{P'}(f) = \bigl(I_P(f) - J_P(f)\bigr) + \bigl(J_P(f) - J_P(g)\bigr) + \bigl(J_P(g) - I_P(g)\bigr) + \bigl(I_P(g) - I_{P'}(g)\bigr) + \bigl(I_{P'}(g) - J_{P'}(g)\bigr) + \bigl(J_{P'}(g) - J_{P'}(f)\bigr) + \bigl(J_{P'}(f) - I_{P'}(f)\bigr).$$
The fourth term is $0$ by the lemma. The first, third, fifth and seventh terms are integrals over $E \setminus K$ of a function bounded by $\varepsilon^{-1/2}$, so each is less than $\varepsilon \cdot \varepsilon^{-1/2} = \sqrt{\varepsilon}$. The second and sixth terms are integrals over $K$ of $|\varphi_\varepsilon \circ f - \varphi_\varepsilon \circ g| \le |f - g| < \sqrt{\varepsilon}/M$, so each is at most $\sqrt{\varepsilon}/M \cdot M = \sqrt{\varepsilon}$. The sum of the six bounds is $6\sqrt{\varepsilon}$. $\square$

::: mathlib
`dist_integral_mulExpNegMulSq_comp_le` · `Mathlib.Analysis.SpecialFunctions.MulExpNegMulSqIntegral`

The space is a `PseudoEMetricSpace` with `CompleteSpace` and `SecondCountableTopology`, and `A` is a `Subalgebra ℝ (E →ᵇ ℝ)` whose image in `C(E, ℝ)` separates points. The lemma is `integral_mulExpNegMulSq_comp_eq`, and the cut-off is `Real.mulExpNegMulSq`.

<?decl dist_integral_mulExpNegMulSq_comp_le?>
:::

As $\varepsilon \to 0$, $\int \varphi_\varepsilon \circ f\,dQ \to \int f\,dQ$ by dominated convergence (`tendsto_integral_mulExpNegMulSq_comp`). So the theorem gives $\int f\,dP = \int f\,dP'$ for every bounded continuous $f$, and then $P = P'$. This is `MeasureTheory.ext_of_forall_mem_subalgebra_integral_eq_of_pseudoEMetric_complete_countable`. The cut-off is needed because $f$ is approximated by $g$ only on $K$: off $K$ the function $g$ can be large, and $\varphi_\varepsilon \circ g$ is bounded there.

### Examples

**Example.** The tangent on $[0, \pi]$. Let $f(x) = -\log|\cos x|$. For $\cos x \ne 0$, $f'(x) = \tan x$, and $|f(x)| \to \infty$ as $x \to \pi/2$. The theorem with $g = \tan$ shows that $\tan$ is not interval integrable on $0, \pi$.

**Example.** A power in $\mathbb{R}^3$. The function $x \mapsto 1/\|x\|$ on $\mathbb{R}^3$ is locally integrable, since $\alpha = 1 < 3$. The function $(1 + \|x\|)^{-4}$ is integrable, since $4 > 3$.

**Example.** Binomial coefficients. Take $n = 2$, $p = (0, 4)$ and $w = (\frac12, \frac12)$. Then $m = 2 \ge 1$, $P_2(2) = 2$, and the right side is $\frac12 \cdot 0 + \frac12 \cdot 12 = 6$.

**Counterexample.** The hypothesis $m \ge n - 1$ is necessary. Take $n = 3$, $p = (0, 1)$ and $w = (\frac12, \frac12)$, so $m = \frac12$. The right side is $0$, but $P_3(\frac12) = \frac12 \cdot (-\frac12) \cdot (-\frac32) = \frac38 > 0$.

### The library around it

The module `Mathlib.Analysis.SpecialFunctions.NonIntegrable` holds the test for non-integrability and its corollaries. `Mathlib.Analysis.SpecialFunctions.Pow.Integral` holds the layer-cake formulas for powers and the local integrability of power bounds. `Mathlib.Analysis.SpecialFunctions.JapaneseBracket` holds the decay results, with `integrable_rpow_neg_one_add_norm_sq` for $(1 + \|x\|^2)^{-r/2}$. The Jensen inequality is in `Mathlib.Analysis.SpecialFunctions.Pochhammer`, and the cut-off estimate is in `Mathlib.Analysis.SpecialFunctions.MulExpNegMulSqIntegral`.

### Exercises

1. (A) Show that $x \mapsto 1/(x^2 - 1)$ is not interval integrable on $0, 2$.
2. (A) Use the layer-cake formula with $f(x) = x$ on $[0, 1]$ to compute $\int_0^1 x^p\,dx = 1/(p + 1)$.
3. (B) Show that $(1 + \|x\|)^{-3}$ is not integrable on $\mathbb{R}^3$. Use the shells $2^k < \|x\| \le 2^{k + 1}$.
4. (B) Prove the Jensen inequality for $n = 1$ directly, and show that it is then an equality.
5. (C) In the lemma on the cut-off, show that the hypothesis "$\mathcal{A}$ is an algebra" cannot be replaced by "$\mathcal{A}$ is a vector space".

### Notes and history

The comparison with a primitive that tends to infinity is the standard test for improper integrals. The cut-off $x e^{-\varepsilon x^2}$ lets a proof use the theorem of Stone and Weierstrass on a compact set and still control the functions off that set.

### Reference

<?reference?>
