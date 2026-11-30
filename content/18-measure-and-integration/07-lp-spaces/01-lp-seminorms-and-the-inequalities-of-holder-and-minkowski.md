---
title: Lp seminorms and the inequalities of Hölder and Minkowski
kind: theory
modules:
  - Mathlib.MeasureTheory.Function.LpSeminorm.Defs
  - Mathlib.MeasureTheory.Function.LpSeminorm.Basic
  - Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
  - Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
  - Mathlib.MeasureTheory.Function.EssSup
  - Mathlib.MeasureTheory.Integral.MeanInequalities
  - Mathlib.MeasureTheory.Function.LpSpace.Basic
  - Mathlib.MeasureTheory.Function.L2Space
explains:
  E3: [MeasureTheory.eLpNorm, MeasureTheory.MemLp, essSup, ENNReal.lintegral_mul_le_Lp_mul_Lq, ENNReal.lintegral_Lp_add_le, MeasureTheory.eLpNorm_add_le, NNReal.lintegral_mul_le_Lp_mul_Lq]
  E2: [MeasureTheory.eLpNorm', MeasureTheory.eLpNormEssSup, MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal, MeasureTheory.eLpNorm_one_eq_lintegral_eNorm, MeasureTheory.eLpNorm_exponent_top, MeasureTheory.eLpNorm_of_not_aestronglyMeasurable, essSup_eq_sInf, ENNReal.ae_le_essSup, MeasureTheory.eNorm_ae_le_eLpNormEssSup, MeasureTheory.eLpNorm_eq_zero_iff, MeasureTheory.MemLp.add, MeasureTheory.eLpNorm_add_le', MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ, MeasureTheory.MemLp.mono_exponent, MeasureTheory.eLpNorm_smul_le_mul_eLpNorm, MeasureTheory.inhmgELpNorm, ENNReal.lintegral_mul_norm_pow_le, ENNReal.lintegral_prod_norm_pow_le, ContinuousLinearMap.compLp, MeasureTheory.Lp.posPart, MeasureTheory.Lp.negPart, MeasureTheory.L2.integrable_inner, MeasureTheory.L2.mem_L1_inner]
  E1: auto
lower:
  MeasureTheory.inhmgELpNorm: "a variant of the Lp seminorm for exponents below 1, a convenience of the library"
  ENNReal.lintegral_mul_norm_pow_le: "the inequality of Hoelder with the exponents 1/p and 1/q, a change of variables in Theorem 2"
  ENNReal.lintegral_prod_norm_pow_le: "the inequality of Hoelder for finitely many functions, an induction on the weighted form"
  ContinuousLinearMap.compLp: "Proposition 8 for a continuous linear map, passed to classes"
  MeasureTheory.Lp.posPart: "Proposition 8 for the map t to max(t, 0), passed to classes"
  MeasureTheory.Lp.negPart: "the positive part of the negative class"
  MeasureTheory.L2.integrable_inner: "Cauchy-Schwarz and Theorem 2, Corollary 9"
  MeasureTheory.L2.mem_L1_inner: "Corollary 9 stated for the class of the function"
families: []
requires: [V15, V18.C04, V18.C05]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Lp seminorms and the inequalities of Hölder and Minkowski

### Overview

For $1 \le p < \infty$, the quantity $\|f\|_p = (\int |f|^p \, d\mu)^{1/p}$ measures the size of a function in a way that weighs large values more as $p$ grows. This section defines it for all $0 < p \le \infty$ and proves the two inequalities that make it a seminorm: Hölder's inequality $\int |fg| \le \|f\|_p \|g\|_q$ and Minkowski's inequality $\|f + g\|_p \le \|f\|_p + \|g\|_p$. It ends with the comparison of the exponents on a space of finite measure.

### Definitions

Let $(X, \mu)$ be a measure space and $f : X \to E$ measurable, with $E = \mathbb{R}$, $\mathbb{C}$ or a normed space.

**Definition (The $L^p$ seminorm).** For $0 < p < \infty$,
$$\|f\|_p = \Big( \int_X |f|^p \, d\mu \Big)^{1/p} \in [0, \infty].$$

**Definition (Essential supremum).** For $h : X \to [0, \infty]$, the essential supremum is $\operatorname{ess\,sup} h = \inf\{a \in [0, \infty] : \mu(\{h > a\}) = 0\}$. Then $\|f\|_\infty = \operatorname{ess\,sup} |f|$.

**Definition ($\mathcal{L}^p$).** The function $f$ belongs to $\mathcal{L}^p(\mu)$ if $\|f\|_p < \infty$.

**Definition (Conjugate exponents).** Exponents $p, q \in [1, \infty]$ are conjugate if $\frac{1}{p} + \frac{1}{q} = 1$, with $\frac{1}{\infty} = 0$.

**Definition (Inhomogeneous seminorm).** For $0 < p < 1$, put $N_p(f) = \int_X |f|^p \, d\mu$, without the root. For $p = 0$, put $N_0(f) = \mu(\{f \ne 0\})$, and for $p \ge 1$ put $N_p(f) = \|f\|_p$.

For $p < 1$ the counterexample below shows that $\|\cdot\|_p$ fails the triangle inequality. The function $N_p$ satisfies it for all $p$, so $N_p(f - g)$ is a distance on functions modulo null sets. For $0 < p < 1$ the reason is $(a + b)^p \le a^p + b^p$ for $a, b \ge 0$. If $a + b > 0$, then $t \le t^p$ for $t \in [0, 1]$ gives $\frac{a}{a + b} + \frac{b}{a + b} \le \frac{a^p + b^p}{(a + b)^p}$, and the left side is $1$. So $|f + g|^p \le |f|^p + |g|^p$, and integration gives $N_p(f + g) \le N_p(f) + N_p(g)$. For $p = 0$, the set $\{f + g \ne 0\}$ is inside $\{f \ne 0\} \cup \{g \ne 0\}$.

The value $\|f\|_p$ does not change when $f$ changes on a null set. For $p < \infty$ this holds because the integral does not see null sets. For $p = \infty$ it is part of the next lemma.

### Theorems and proofs

**Lemma 1 (The essential supremum is attained).** For measurable $h \ge 0$, $h \le \operatorname{ess\,sup} h$ almost everywhere.

*Proof.* Let $M = \operatorname{ess\,sup} h$. If $M = \infty$ there is nothing to prove. Otherwise choose $a_n$ in the defining set with $a_n \downarrow M$. Then $\{h > M\} = \bigcup_n \{h > a_n\}$ is a countable union of null sets, so it is null. $\square$

**Theorem 2 (Hölder's inequality).** Let $p, q$ be conjugate. Then $\int |f g| \, d\mu \le \|f\|_p \, \|g\|_q$.

*Proof.* First let $p = 1$ and $q = \infty$. By Lemma 1, $|fg| \le |f| \, \|g\|_\infty$ almost everywhere, and integration gives the result. The case $p = \infty$ is the same.

Now let $1 < p < \infty$. If $\|f\|_p = 0$, then $|f|^p$ has integral zero, so $f = 0$ almost everywhere and the left side is $0$. The same holds if $\|g\|_q = 0$. If one of the norms is $\infty$ and the other is positive, the right side is $\infty$. So let $0 < \|f\|_p, \|g\|_q < \infty$, and put $F = |f| / \|f\|_p$ and $G = |g| / \|g\|_q$. Then $\int F^p = \int G^q = 1$. Young's inequality of Volume 15 gives $ab \le \frac{a^p}{p} + \frac{b^q}{q}$ for $a, b \ge 0$. With $a = F(x)$ and $b = G(x)$, integration gives
$$\int F G \, d\mu \le \frac{1}{p} \int F^p \, d\mu + \frac{1}{q} \int G^q \, d\mu = \frac{1}{p} + \frac{1}{q} = 1.$$
Multiply by $\|f\|_p \, \|g\|_q$. $\square$

**Theorem 3 (Minkowski's inequality).** Let $1 \le p \le \infty$. Then $\|f + g\|_p \le \|f\|_p + \|g\|_p$.

*Proof.* For $p = 1$, integrate $|f + g| \le |f| + |g|$. For $p = \infty$, Lemma 1 gives $|f + g| \le \|f\|_\infty + \|g\|_\infty$ almost everywhere, so $\|f + g\|_\infty \le \|f\|_\infty + \|g\|_\infty$.

Let $1 < p < \infty$, and let the right side be finite. The function $t \mapsto t^p$ is convex, so $\big(\frac{a + b}{2}\big)^p \le \frac{a^p + b^p}{2}$, and $|f + g|^p \le 2^{p - 1}(|f|^p + |g|^p)$. So $S = \int |f + g|^p \, d\mu$ is finite. If $S = 0$ there is nothing to prove. Let $q = \frac{p}{p - 1}$ be the conjugate exponent. Then
$$S \le \int |f| \, |f + g|^{p - 1} \, d\mu + \int |g| \, |f + g|^{p - 1} \, d\mu \le \big(\|f\|_p + \|g\|_p\big) \Big( \int |f + g|^{(p - 1) q} \, d\mu \Big)^{1/q},$$
by Hölder applied to each term. Since $(p - 1)q = p$, the last factor is $S^{1/q}$. Divide by $S^{1/q}$, which is finite and positive: $S^{1 - 1/q} = S^{1/p} = \|f + g\|_p \le \|f\|_p + \|g\|_p$. $\square$

So $\mathcal{L}^p(\mu)$ is a vector space for $1 \le p \le \infty$, and $\|\cdot\|_p$ is a seminorm on it. It is not a norm: $\|f\|_p = 0$ exactly when $f = 0$ almost everywhere. Section 2 removes this defect.

**Proposition 4 (Comparison of exponents).** Let $\mu(X) < \infty$ and $0 < p \le q \le \infty$. Then $\|f\|_p \le \|f\|_q \, \mu(X)^{1/p - 1/q}$. In particular $\mathcal{L}^q(\mu) \subseteq \mathcal{L}^p(\mu)$.

*Proof.* For $q = \infty$, integrate $|f|^p \le \|f\|_\infty^p$. For $q < \infty$, put $r = q/p \ge 1$ and let $r'$ be its conjugate exponent, with $1/r' = 1 - p/q$. Hölder for $|f|^p$ and $1$ gives
$$\int |f|^p \, d\mu \le \Big( \int |f|^q \, d\mu \Big)^{p/q} \mu(X)^{1 - p/q}.$$
Take the power $1/p$. $\square$

::: mathlib
`MeasureTheory.eLpNorm` · `Mathlib.MeasureTheory.Function.LpSeminorm.Defs`

Mathlib writes `eLpNorm f p μ : ℝ≥0∞` with `p : ℝ≥0∞`. The definition has three cases: `0` for `p = 0`, `eLpNormEssSup f μ` for `p = ∞`, and `eLpNorm' f p.toReal μ` otherwise, where `eLpNorm' f q μ = (∫⁻ a, ‖f a‖ₑ ^ q ∂μ) ^ (1/q)`. In this edition the value is `∞` when `f` is not a.e. strongly measurable (`eLpNorm_of_not_aestronglyMeasurable`). Then `MemLp f p μ` is `eLpNorm f p μ < ∞`. To compute, use `eLpNorm_eq_lintegral_rpow_eNorm_toReal`, `eLpNorm_one_eq_lintegral_eNorm` and `eLpNorm_exponent_top`. The value in `ℝ≥0∞` avoids a separate proof of finiteness before each inequality.

<?decl MeasureTheory.eLpNorm?>
<?decl MeasureTheory.MemLp?>
<?decl MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal?>
<?decl MeasureTheory.eLpNorm_eq_zero_iff?>
:::

::: mathlib
`essSup` · `Mathlib.MeasureTheory.Function.EssSup`

Mathlib defines `essSup f μ` as the limit superior of `f` along the filter `ae μ`, for values in any conditionally complete lattice. The lemma `essSup_eq_sInf` gives the formula of the definition above. Lemma 1 is `ENNReal.ae_le_essSup`, and for norms it is `eNorm_ae_le_eLpNormEssSup`.

<?decl essSup?>
<?decl essSup_eq_sInf?>
<?decl ENNReal.ae_le_essSup?>
:::

::: mathlib
`ENNReal.lintegral_mul_le_Lp_mul_Lq` · `Mathlib.MeasureTheory.Integral.MeanInequalities`

Hölder for functions with values in `ℝ≥0∞` is `ENNReal.lintegral_mul_le_Lp_mul_Lq`, with `p.HolderConjugate q` for real exponents. Its proof is the normalization above, with Young's inequality `ENNReal.young_inequality` and a separate treatment of the values $0$ and $\infty$. Minkowski in the same setting is `ENNReal.lintegral_Lp_add_le`. For `eLpNorm` the forms are `eLpNorm_smul_le_mul_eLpNorm`, with a class `HolderTriple p q r` for $\frac{1}{p} + \frac{1}{q} = \frac{1}{r}$, and `eLpNorm_add_le (hp1 : 1 ≤ p)`, which needs no measurability.

<?decl ENNReal.lintegral_mul_le_Lp_mul_Lq?>
<?decl ENNReal.lintegral_Lp_add_le?>
<?decl MeasureTheory.eLpNorm_add_le?>
<?decl MeasureTheory.eLpNorm_smul_le_mul_eLpNorm?>
:::

**Corollary 5 (Hölder for functions with values in $[0, \infty)$).** Let $1 < p < \infty$ and $\frac1p + \frac1q = 1$, and let $f, g : X \to [0, \infty)$ be almost everywhere equal to measurable functions. Then, in $[0, \infty]$,
$$\int f g \, d\mu \le \Big( \int f^p \, d\mu \Big)^{1/p} \Big( \int g^q \, d\mu \Big)^{1/q}.$$

*Proof.* The functions are nonnegative, so $|fg| = fg$, $\|f\|_p = (\int f^p \, d\mu)^{1/p}$ and $\|g\|_q = (\int g^q \, d\mu)^{1/q}$, all as elements of $[0, \infty]$. Theorem 2 gives the claim. The integrals of Chapter 4 do not change when $f$ and $g$ change on a null set, so the hypothesis of measurability almost everywhere is enough. $\square$

The point of the corollary is the type of the values. A function with values in $[0, \infty)$ has finite values at every point, and the product $f(x) g(x)$ is the product of real numbers, with no convention for $0 \cdot \infty$.

::: mathlib
`NNReal.lintegral_mul_le_Lp_mul_Lq` · `Mathlib.MeasureTheory.Integral.MeanInequalities`

For `f g : α → ℝ≥0` with `AEMeasurable f μ` and `AEMeasurable g μ`, and `p.HolderConjugate q` for real `p, q`: `∫⁻ a, ↑((f * g) a) ∂μ ≤ (∫⁻ a, ↑(f a) ^ p ∂μ) ^ (1 / p) * (∫⁻ a, ↑(g a) ^ q ∂μ) ^ (1 / q)`. Mathlib proves it from `ENNReal.lintegral_mul_le_Lp_mul_Lq`, because the coercion `ℝ≥0 → ℝ≥0∞` maps products to products.

<?decl NNReal.lintegral_mul_le_Lp_mul_Lq?>
:::

**Corollary 6 (Hölder with weights).** Let $f, g : X \to [0, \infty]$ be almost everywhere measurable, and let $p, q \ge 0$ with $p + q = 1$. Then
$$\int f^p g^q \, d\mu \le \Big( \int f \, d\mu \Big)^p \Big( \int g \, d\mu \Big)^q.$$

*Proof.* If $q = 0$, then $p = 1$ and $g^0 = 1$, so both sides are $\int f \, d\mu$. The case $p = 0$ is the same. Otherwise $P = 1/p$ and $Q = 1/q$ are conjugate exponents in $(1, \infty)$. Theorem 2 for the functions $f^p$ and $g^q$ with values in $[0, \infty]$ gives
$$\int f^p g^q \, d\mu \le \Big( \int f^{pP} \, d\mu \Big)^{1/P} \Big( \int g^{qQ} \, d\mu \Big)^{1/Q} = \Big( \int f \, d\mu \Big)^p \Big( \int g \, d\mu \Big)^q. \qquad \square$$

**Corollary 7 (Hölder for finitely many functions).** Let $f_1, \dots, f_n : X \to [0, \infty]$ be almost everywhere measurable, and let $p_1, \dots, p_n \ge 0$ with $\sum_i p_i = 1$. Then
$$\int \prod_i f_i^{p_i} \, d\mu \le \prod_i \Big( \int f_i \, d\mu \Big)^{p_i}.$$

*Proof.* Induction on $n$. For $n = 1$, $p_1 = 1$ and the two sides are equal. Let $n \ge 2$. If $p_n = 1$, the other weights are $0$ and the claim is the case $n = 1$. Otherwise put $r = 1 - p_n > 0$ and $F = \prod_{i < n} f_i^{p_i / r}$. Then $\prod_i f_i^{p_i} = F^r f_n^{p_n}$. Corollary 6 gives $\int F^r f_n^{p_n} \, d\mu \le (\int F \, d\mu)^r (\int f_n \, d\mu)^{p_n}$. The weights $p_i / r$ for $i < n$ sum to $1$, so the induction hypothesis gives $\int F \, d\mu \le \prod_{i < n} (\int f_i \, d\mu)^{p_i / r}$. Raise this to the power $r$ and combine. $\square$

::: mathlib
`ENNReal.lintegral_mul_norm_pow_le` · `Mathlib.MeasureTheory.Integral.MeanInequalities`

Corollary 6 is `ENNReal.lintegral_mul_norm_pow_le`, for real `p q` with `0 ≤ p`, `0 ≤ q` and `p + q = 1`, and functions `f g : α → ℝ≥0∞` with `AEMeasurable`. Corollary 7 is `ENNReal.lintegral_prod_norm_pow_le`, for a `Finset` of indices. The inhomogeneous seminorm is `inhmgELpNorm f p μ`. It takes the value `∞` when `f` is not almost everywhere strongly measurable, and its triangle inequality is `inhmgELpNorm_add_le`.

<?decl ENNReal.lintegral_mul_norm_pow_le?>
<?decl ENNReal.lintegral_prod_norm_pow_le?>
<?decl MeasureTheory.inhmgELpNorm?>
:::

**Proposition 8 (Composition with a Lipschitz map).** Let $0 < p \le \infty$, and let $\varphi : E \to F$ satisfy $\varphi(0) = 0$ and $\|\varphi(y) - \varphi(z)\| \le c \|y - z\|$. If $f \in \mathcal{L}^p(\mu)$ has values in $E$, then $\varphi \circ f \in \mathcal{L}^p(\mu)$ and $\|\varphi \circ f\|_p \le c \|f\|_p$. If $f = g$ almost everywhere, then $\varphi \circ f = \varphi \circ g$ almost everywhere.

*Proof.* The map $\varphi$ is continuous, so $\varphi \circ f$ is almost everywhere strongly measurable. For each $x$, $\|\varphi(f(x))\| = \|\varphi(f(x)) - \varphi(0)\| \le c \|f(x)\|$. For $p < \infty$, raise this to the power $p$ and integrate. For $p = \infty$, take the essential supremum. The last claim is clear. $\square$

Two cases are frequent. A continuous linear map $L : E \to F$ satisfies the hypothesis with $c = \|L\|$. On $\mathbb{R}$, the map $t \mapsto \max(t, 0)$ satisfies it with $c = 1$, so the parts $f^+ = \max(f, 0)$ and $f^- = \max(-f, 0)$ of a real $f \in \mathcal{L}^p$ are in $\mathcal{L}^p$, with $\|f^+\|_p \le \|f\|_p$ and $\|f^-\|_p \le \|f\|_p$. By the last claim, the three operations pass to the classes of Section 2.

**Corollary 9 (Pointwise inner product).** Let $E$ be a real or complex inner product space, and let $f, g \in \mathcal{L}^2(\mu)$ have values in $E$. Then $x \mapsto \langle f(x), g(x) \rangle$ is integrable, and $\int |\langle f(x), g(x) \rangle| \, d\mu(x) \le \|f\|_2 \|g\|_2$.

*Proof.* The inner product is continuous, so the function is almost everywhere strongly measurable. The inequality of Cauchy-Schwarz in $E$ gives $|\langle f(x), g(x) \rangle| \le \|f(x)\| \, \|g(x)\|$. Theorem 2 with $p = q = 2$ for the functions $\|f\|$ and $\|g\|$ gives the bound, which is finite. $\square$

::: mathlib
`ContinuousLinearMap.compLp` · `Mathlib.MeasureTheory.Function.LpSpace.Basic`

On the classes of Section 2, Proposition 8 for a continuous linear `L` is `ContinuousLinearMap.compLp`, a map `Lp E p μ → Lp F p μ` with the bound `ContinuousLinearMap.norm_compLp_le`. The general form is `LipschitzWith.compLp`. For real classes, `Lp.posPart f` is the case $t \mapsto \max(t, 0)$ and `Lp.negPart f` is `Lp.posPart (-f)`. Corollary 9 is `L2.integrable_inner` for `f g : α →₂[μ] E`, and `L2.mem_L1_inner` states that the class of the function is in `Lp 𝕜 1 μ`.

<?decl ContinuousLinearMap.compLp?>
<?decl MeasureTheory.Lp.posPart?>
<?decl MeasureTheory.Lp.negPart?>
<?decl MeasureTheory.L2.integrable_inner?>
<?decl MeasureTheory.L2.mem_L1_inner?>
:::

### Examples

**Example (Powers on the interval and on the half line).** Let $a > 0$ and $f(x) = x^{-a}$. On $(0, 1)$ with Lebesgue measure, $\int_0^1 x^{-ap} \, dx$ is $\frac{1}{1 - ap}$ if $ap < 1$ and $\infty$ otherwise (Chapter 8, Section 1). So $f \in \mathcal{L}^p(0, 1)$ exactly when $p < 1/a$. On $(1, \infty)$, the integral $\int_1^\infty x^{-ap} \, dx$ is finite exactly when $ap > 1$. So $f \in \mathcal{L}^p(1, \infty)$ exactly when $p > 1/a$. With $a = 1/2$: $x^{-1/2}$ on $(0, 1)$ is in $\mathcal{L}^1$ but not in $\mathcal{L}^2$, which agrees with Proposition 4. The function $x^{-1}$ on $(1, \infty)$ is in $\mathcal{L}^2$ but not in $\mathcal{L}^1$. So Proposition 4 fails when $\mu(X) = \infty$, and on $(0, \infty)$ neither of $\mathcal{L}^1$ and $\mathcal{L}^2$ contains the other.

**Counterexample (Minkowski fails for $p < 1$).** On $[0, 1]$ let $f = \mathbf{1}_{[0, 1/2]}$ and $g = \mathbf{1}_{(1/2, 1]}$. Then $\|f\|_p = \|g\|_p = 2^{-1/p}$ and $\|f + g\|_p = 1$. For $0 < p < 1$, $\|f\|_p + \|g\|_p = 2^{1 - 1/p} < 1$. So $\|\cdot\|_p$ is not a seminorm for $p < 1$. The proof of Theorem 3 breaks because $t \mapsto t^p$ is concave there, and Hölder needs $p \ge 1$.

**Example (Equality in Hölder).** On $[0, 1]$ let $f(x) = x$, $p = q = 2$, and $g = f$. Then $\int fg = \int_0^1 x^2 \, dx = \frac{1}{3}$ and $\|f\|_2 \|g\|_2 = \frac{1}{3}$. Equality holds, as it does in general when $|f|^p$ and $|g|^q$ are proportional, which is the case of equality in Young.

**Example (Cauchy-Schwarz for sequences).** Let $\mu$ be the counting measure on $\{1, \dots, n\}$, $p = q = 2$, and $f(i) = a_i$, $g(i) = b_i$ with $a_i, b_i \ge 0$. Corollary 5 gives $\sum_i a_i b_i \le (\sum_i a_i^2)^{1/2} (\sum_i b_i^2)^{1/2}$.

**Example (A weighted mean).** On a probability space, take $g = 1$. Corollary 5 gives $\int f \, d\mu \le (\int f^p \, d\mu)^{1/p}$: the mean of $f$ is at most its $p$-th power mean. For $f$ with the values $1$ and $3$, each with probability $\frac12$, and $p = 2$: $2 \le \sqrt{5}$.

### The library around it

::: mathlib
`MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ` · `Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp`

Proposition 4 is `eLpNorm_le_eLpNorm_mul_rpow_measure_univ`, and the inclusion is `MemLp.mono_exponent`, with `[IsFiniteMeasure μ]`. For a probability measure, `eLpNorm_le_eLpNorm_of_exponent_le` drops the factor. For $p < 1$, Mathlib still has a triangle inequality with a constant: `eLpNorm_add_le'` multiplies by `LpAddConst p`, which is $2^{1/p - 1}$ for $0 < p < 1$ and $1$ otherwise.

<?decl MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ?>
<?decl MeasureTheory.MemLp.mono_exponent?>
<?decl MeasureTheory.eLpNorm_add_le'?>
:::

The closure of `MemLp` under addition is `MemLp.add`, a direct consequence of `eLpNorm_add_le`.

Common errors of a learner:

- Using `eLpNorm f 2 μ` and expecting a real number. It is in `ℝ≥0∞`; the norm in `ℝ` comes in Section 2.
- Forgetting the measurability in `MemLp`. In this edition, `eLpNorm f p μ` is `∞` for a function that is not a.e. strongly measurable, so `MemLp` contains the measurability.
- Applying Proposition 4 on $\mathbb{R}$ with Lebesgue measure. The first example shows that it fails there.
- Writing $\|f\|_\infty = \sup |f|$. The essential supremum ignores null sets: $\|\mathbf{1}_{\mathbb{Q}}\|_\infty = 0$.

### Exercises

1. (A) Compute $\|f\|_p$ for $f = \mathbf{1}_A$ and every $0 < p \le \infty$.
2. (A) Show that $\|cf\|_p = |c| \, \|f\|_p$ for $c \in \mathbb{R}$.
3. (A) Show that $\|fg\|_1 \le \|f\|_1 \, \|g\|_\infty$ and give an example of equality.
4. (B) Let $\mu(X) = 1$. Show that $\|f\|_p \to \|f\|_\infty$ as $p \to \infty$. Hint: for $a < \|f\|_\infty$, bound $\|f\|_p$ below by $a \, \mu(\{|f| > a\})^{1/p}$.
5. (B) Let $p < r < q$ and $\frac{1}{r} = \frac{\theta}{p} + \frac{1 - \theta}{q}$. Show that $\|f\|_r \le \|f\|_p^\theta \, \|f\|_q^{1 - \theta}$. Hint: Hölder for $|f|^{\theta r}$ and $|f|^{(1 - \theta) r}$ with the exponents $\frac{p}{\theta r}$ and $\frac{q}{(1 - \theta) r}$.
6. (B) Show that $\mathcal{L}^p \cap \mathcal{L}^\infty \subseteq \mathcal{L}^q$ for $p \le q$, on every measure space. Hint: $|f|^q \le \|f\|_\infty^{q - p} |f|^p$ almost everywhere.
7. (C) Let $f \in \mathcal{L}^1(\mathbb{R})$, $g \in \mathcal{L}^p(\mathbb{R})$ with $1 \le p < \infty$, and $h(x) = \int |f(y)| \, |g(x - y)| \, dy$. Show that $\|h\|_p \le \|f\|_1 \, \|g\|_p$. Hint: write $|f| |g(x - \cdot)| = |f|^{1/q} \cdot |f|^{1/p} |g(x - \cdot)|$, apply Hölder in $y$, then Tonelli (Chapter 6, Section 2) and the translation invariance of Lebesgue measure.

### Notes and history

The two inequalities carry the names of Otto Hölder and Hermann Minkowski. Minkowski used his inequality for sums in the geometry of numbers. In Mathlib, the files on the definition and basic properties of `eLpNorm` have Rémy Degenne and Sébastien Gouëzel as authors, the files on the triangle inequality, the essential supremum and the mean inequalities have Rémy Degenne, and the file on the comparison of exponents has Rémy Degenne and Eric Wieser.

### Reference

<?reference?>
