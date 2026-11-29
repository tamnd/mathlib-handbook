---
title: Polynomials on the unit circle and the Mahler measure
kind: theory
modules:
  - Mathlib.Analysis.Polynomial.Fourier
  - Mathlib.Analysis.Polynomial.MahlerMeasure
explains:
  E3: [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, Polynomial.mahlerMeasure_le_sqrt_sum_sq_norm_coeff]
  E2: [Polynomial.toAddCircle, Polynomial.fourierCoeff_toAddCircle, Polynomial.fourierCoeff_toAddCircle_natCast, Polynomial.sum_sq_norm_coeff_eq_circleAverage, Polynomial.norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure]
  E1: auto
lower:
  Polynomial.toAddCircle: "the device that views a complex polynomial as a continuous function on the circle, used to state Polynomial.fourierCoeff_toAddCircle and Polynomial.sum_sq_norm_coeff_eq_circleAverage"
  Polynomial.fourierCoeff_toAddCircle: "the computation of the Fourier coefficients of Polynomial.toAddCircle, a step toward Polynomial.sum_sq_norm_coeff_eq_circleAverage"
  Polynomial.fourierCoeff_toAddCircle_natCast: "a variant of Polynomial.fourierCoeff_toAddCircle for natural indices"
  Polynomial.sum_sq_norm_coeff_eq_circleAverage: "the special case for polynomials of Parseval's identity AddCircle.tsum_sq_fourierCoeff, a step of the proof of Polynomial.mahlerMeasure_le_sqrt_sum_sq_norm_coeff"
  Polynomial.norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure: "a corollary of Polynomial.norm_coeff_le_choose_mul_mahlerMeasure and Polynomial.mahlerMeasure_mul for a factor g of g h"
families: []
requires: [V02, V06, V13, V15.C01, V15.C05, V15.C06, V18]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Polynomials on the unit circle and the Mahler measure

### Overview

A complex polynomial $p(X) = a_0 + a_1 X + \dots + a_n X^n$ is a function on the unit circle $|z| = 1$. On the circle, $z = e^{i\theta}$, and $p(e^{i\theta}) = \sum_k a_k e^{ik\theta}$ is a trigonometric polynomial. So the theory of Fourier series applies to $p$. Its Fourier coefficients are the coefficients of $p$, and the average of $|p|^2$ over the circle is the sum $\sum_k |a_k|^2$. This is Parseval's identity for polynomials.

The Mahler measure $M(p)$ is the geometric mean of $|p|$ on the circle: the exponential of the average of $\log |p(e^{i\theta})|$. It measures the size of a polynomial in a different way from the coefficients. Its main property is a formula in terms of the roots: $M(p)$ is $|a_n|$ times the product of the absolute values of the roots outside the unit disc. The formula follows from two facts. The Mahler measure is multiplicative, $M(pq) = M(p)M(q)$, which Section 1 of this chapter proves. For a linear factor, the average of $\log|e^{i\theta} - z|$ is $\log^+|z| = \max(0, \log|z|)$, which is the simplest case of Jensen's formula. This section proves the linear case in full with a power series and one classical integral.

The Mahler measure then connects the coefficients and the roots. Parseval's identity and the inequality $\log t \le t - 1$ give Landau's inequality $M(p) \le (\sum_k |a_k|^2)^{1/2}$. In the other direction, the formula with the roots gives $|a_k| \le \binom{n}{k} M(p)$. Together with the multiplicativity, this gives the bound of Mignotte for the coefficients of a factor. These bounds are the base of the algorithms that factor polynomials with integer coefficients.

### Definitions

**Definition (Polynomial on the circle).** For $p \in \mathbb{C}[X]$, the function $p^\circ$ on the circle $\mathbb{R}/2\pi\mathbb{Z}$ is $p^\circ(\theta) = p(e^{i\theta})$. The map $p \mapsto p^\circ$ is a homomorphism of $\mathbb{C}$-algebras from $\mathbb{C}[X]$ to the continuous functions on the circle, and it sends $X^k$ to the character $\theta \mapsto e^{ik\theta}$.

The map is the bridge from algebra to Fourier analysis. It is a homomorphism because evaluation at the point $e^{i\theta}$ is a homomorphism for each $\theta$.

::: mathlib
`Polynomial.toAddCircle` · `Mathlib.Analysis.Polynomial.Fourier`

Mathlib defines `Polynomial.toAddCircle` as an algebra map from `ℂ[X]` to `C(AddCircle (2 * π), ℂ)`, by `Polynomial.aeval` at the function $\theta \mapsto e^{i\theta}$. The image of $X^n$ is `AddCircle.fourier n` (`Polynomial.toAddCircle_X_pow_eq_fourier`).

<?decl Polynomial.toAddCircle?>
:::

**Definition (Mahler measure).** For $p \in \mathbb{C}[X]$ with $p \ne 0$, the logarithmic Mahler measure and the Mahler measure are
$$m(p) = \frac{1}{2\pi} \int_0^{2\pi} \log |p(e^{i\theta})| \, d\theta, \qquad M(p) = e^{m(p)}.$$
For $p = 0$, put $M(0) = 0$.

The integral exists. The function $\log|p(e^{i\theta})|$ has a singularity only at the finitely many $\theta$ with $p(e^{i\theta}) = 0$, and the proof of Lemma (Linear factor) below shows that each singularity is integrable. The first properties are direct: $M(c) = |c|$ for a constant $c$, $M(X^k) = 1$, and $M(cp) = |c| M(p)$. Section 1 of this chapter gives the Mathlib names of these definitions and proves $M(pq) = M(p) M(q)$ (`Polynomial.mahlerMeasure_mul`).

### Theorems and proofs

**Proposition (Fourier coefficients of a polynomial).** Let $p = \sum_k a_k X^k$. The $n$th Fourier coefficient of $p^\circ$ is
$$\widehat{p^\circ}(n) = \frac{1}{2\pi}\int_0^{2\pi} p(e^{i\theta}) e^{-in\theta}\, d\theta = \begin{cases} a_n & n \ge 0, \\ 0 & n < 0. \end{cases}$$

*Proof.* For an integer $m$, the average of $e^{im\theta}$ over $[0, 2\pi]$ is $1$ for $m = 0$, and it is $(e^{2\pi i m} - 1)/(2\pi i m) = 0$ for $m \ne 0$. The integral is linear and the sum is finite, so $\widehat{p^\circ}(n) = \sum_k a_k \cdot \frac{1}{2\pi}\int_0^{2\pi} e^{i(k - n)\theta}\, d\theta$. Only the term $k = n$ survives, and it exists only for $n \ge 0$. $\square$

::: mathlib
`Polynomial.fourierCoeff_toAddCircle` · `Mathlib.Analysis.Polynomial.Fourier`

Mathlib states `AddCircle.fourierCoeff (toAddCircle p) n = if 0 ≤ n then p.coeff n.natAbs else 0` for `n : ℤ`. The variant `Polynomial.fourierCoeff_toAddCircle_natCast` gives `p.coeff n` for `n : ℕ` and avoids the case split.

<?decl Polynomial.fourierCoeff_toAddCircle?>
:::

**Proposition (Parseval's identity for polynomials).** For $p = \sum_k a_k X^k$,
$$\sum_k |a_k|^2 = \frac{1}{2\pi}\int_0^{2\pi} |p(e^{i\theta})|^2\, d\theta.$$

*Proof.* On the circle, $|p(e^{i\theta})|^2 = p(e^{i\theta})\overline{p(e^{i\theta})} = \sum_{j,k} a_j \overline{a_k}\, e^{i(j - k)\theta}$, a finite sum. The average of $e^{i(j-k)\theta}$ is $1$ for $j = k$ and $0$ otherwise, as in the proof above. So the average of $|p|^2$ is $\sum_k a_k \overline{a_k} = \sum_k |a_k|^2$. $\square$

::: mathlib
`Polynomial.sum_sq_norm_coeff_eq_circleAverage` · `Mathlib.Analysis.Polynomial.Fourier`

The sum runs over the support of $p$, and the right side is `Real.circleAverage (fun θ ↦ ‖eval θ p‖ ^ 2) 0 1`, the average over the circle of center $0$ and radius $1$. Mathlib deduces it from the general identity `AddCircle.tsum_sq_fourierCoeff` for $L^2$ functions on the circle and the proposition above.

<?decl Polynomial.sum_sq_norm_coeff_eq_circleAverage?>
:::

The next two lemmas compute the Mahler measure of a linear factor. The first lemma is a classical integral. It is needed for a root on the circle, where $\log|e^{i\theta} - z|$ has a singularity.

**Lemma (The integral of $\log \sin$).** The integral $J = \int_0^\pi \log \sin x \, dx$ converges, and $J = -\pi \log 2$.

*Proof.* The sine is concave on $[0, \pi/2]$, so $\sin x \ge 2x/\pi$ there. So $0 \le -\log \sin x \le -\log(2x/\pi)$ on $(0, \pi/2]$, and the right side is integrable at $0$. By the symmetry $x \mapsto \pi - x$, the integral also converges at $\pi$, and $J = 2K$ with $K = \int_0^{\pi/2} \log \sin x \, dx$. The substitution $x \mapsto \pi/2 - x$ gives $K = \int_0^{\pi/2} \log \cos x \, dx$. Now substitute $x = 2t$ in $J$ and use $\sin 2t = 2 \sin t \cos t$:
$$J = 2\int_0^{\pi/2} \log \sin 2t \, dt = 2\int_0^{\pi/2} (\log 2 + \log \sin t + \log \cos t)\, dt = \pi \log 2 + 2K + 2K = \pi\log 2 + 2J.$$
So $J = -\pi \log 2$. $\square$

**Lemma (Linear factor).** For each $z \in \mathbb{C}$, the function $\theta \mapsto \log|e^{i\theta} - z|$ is integrable on $[0, 2\pi]$, and
$$\frac{1}{2\pi}\int_0^{2\pi} \log|e^{i\theta} - z|\, d\theta = \log^+ |z|.$$
So $M(X - z) = \max(1, |z|)$.

*Proof.* First let $|w| = r < 1$ and put $L(w) = -\sum_{k \ge 1} w^k / k$. The power series identity $e^{L(w)} = 1 - w$ for $|w| < 1$ is the series of the logarithm, a standard result of complex analysis. Since $|e^u| = e^{\operatorname{Re} u}$, it gives $\log|1 - w| = \operatorname{Re} L(w) = -\sum_{k \ge 1} \operatorname{Re}(w^k)/k$.

Case $|z| < 1$. Since $|e^{i\theta}| = 1$, $|e^{i\theta} - z| = |1 - z e^{-i\theta}|$. Put $w = z e^{-i\theta}$, so $|w| = |z| < 1$ for all $\theta$. The terms of the series for $\log|1 - w|$ are bounded by $|z|^k / k$, so the series converges uniformly in $\theta$ (the Weierstrass M-test), and it can be integrated term by term. The average of $\operatorname{Re}(z^k e^{-ik\theta})$ is $\operatorname{Re}(z^k \cdot 0) = 0$ for $k \ge 1$. So the average of $\log|e^{i\theta} - z|$ is $0 = \log^+|z|$.

Case $|z| > 1$. Write $|e^{i\theta} - z| = |z|\,|1 - e^{i\theta}/z|$. The case above, with $w = e^{i\theta}/z$ of absolute value $1/|z| < 1$, shows that $\log|1 - e^{i\theta}/z|$ has average $0$. So the average is $\log|z| = \log^+|z|$.

Case $|z| = 1$. Write $z = e^{i\alpha}$. Then $|e^{i\theta} - e^{i\alpha}| = |e^{i(\theta - \alpha)} - 1| = 2|\sin((\theta - \alpha)/2)|$. The function is $2\pi$-periodic, so its average does not depend on $\alpha$. For $\alpha = 0$ and $0 < \theta < 2\pi$, $\sin(\theta/2) > 0$, and the substitution $t = \theta/2$ with the lemma above gives
$$\frac{1}{2\pi}\int_0^{2\pi} \log\bigl(2 \sin(\theta/2)\bigr)\, d\theta = \log 2 + \frac{1}{\pi}\int_0^{\pi} \log \sin t \, dt = \log 2 - \log 2 = 0 = \log^+ 1.$$
The lemma above also gives the integrability. Last, $M(X - z) = e^{\log^+|z|} = \max(1, |z|)$. $\square$

**Theorem (Mahler measure from the roots).** Let $p \in \mathbb{C}[X]$ have leading coefficient $a_n$ and roots $\alpha_1, \dots, \alpha_n$, repeated by multiplicity. Then
$$M(p) = |a_n| \prod_{j=1}^n \max(1, |\alpha_j|).$$

*Proof.* If $p = 0$, the leading coefficient is $0$ and both sides are $0$. Let $p \ne 0$. By the fundamental theorem of algebra, a well known result that Volume 19 proves, $p$ splits over $\mathbb{C}$: $p = a_n (X - \alpha_1) \cdots (X - \alpha_n)$. Then $\log|p(e^{i\theta})| = \log|a_n| + \sum_j \log|e^{i\theta} - \alpha_j|$ is a finite sum of integrable functions by Lemma (Linear factor). So $M(p)$ is defined, and the multiplicativity $M(pq) = M(p) M(q)$ of Section 1 applies $n$ times:
$$M(p) = M(a_n) \prod_{j=1}^n M(X - \alpha_j).$$
For the constant $a_n \ne 0$, $M(a_n) = e^{\log|a_n|} = |a_n|$. Lemma (Linear factor) gives $M(X - \alpha_j) = \max(1, |\alpha_j|)$. $\square$

So the Mahler measure is $|a_n|$ times the product of the $|\alpha_j|$ over the roots outside the closed unit disc. Two consequences follow at once. First, $M(p) \ge |a_n|$. Second, $M(p) \ge |a_0|$, because $|a_0| = |a_n| \prod_j |\alpha_j|$.

::: mathlib
`Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots` · `Mathlib.Analysis.Polynomial.MahlerMeasure`

Mathlib states `p.mahlerMeasure = ‖p.leadingCoeff‖ * (p.roots.map (fun a ↦ max 1 ‖a‖)).prod`, with the roots as a multiset, for every `p : ℂ[X]`. It proves the logarithmic form `Polynomial.logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots` first. The linear case is `Polynomial.logMahlerMeasure_X_sub_C`. It comes from `circleAverage_log_norm_sub_const_eq_posLog`, which computes the average of $\log|w - z|$ over the unit circle with the mean value property of harmonic functions.

<?decl Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots?>
:::

**Theorem (Landau's inequality).** For $p = \sum_k a_k X^k \in \mathbb{C}[X]$,
$$M(p) \le \Bigl(\sum_k |a_k|^2\Bigr)^{1/2}.$$

*Proof.* For $p = 0$ both sides are $0$. Let $p \ne 0$, and put $A = \sum_k |a_k|^2 > 0$. By Parseval's identity, $A$ is the average of $|p(e^{i\theta})|^2$. For $t > 0$, $\log t \le t - 1$ (Chapter 5). The polynomial $p$ has finitely many roots, so $p(e^{i\theta}) \ne 0$ for all but finitely many $\theta \in [0, 2\pi]$. For such $\theta$, apply the inequality to $t = |p(e^{i\theta})|^2 / A$:
$$2 \log|p(e^{i\theta})| - \log A \le \frac{|p(e^{i\theta})|^2}{A} - 1.$$
Both sides are integrable, the left side by the proof of the theorem above and the right side by continuity. A finite set of points does not change an integral. So the averages satisfy $2 m(p) - \log A \le A / A - 1 = 0$. So $m(p) \le \frac{1}{2}\log A$, and $M(p) = e^{m(p)} \le A^{1/2}$. $\square$

The proof is Jensen's inequality for the concave function $\log$, in the form that the average of $\log f$ is at most the log of the average of $f$. The inequality $\log t \le t - 1$ is the tangent line of $\log$ at $t = 1$.

::: mathlib
`Polynomial.mahlerMeasure_le_sqrt_sum_sq_norm_coeff` · `Mathlib.Analysis.Polynomial.MahlerMeasure`

Mathlib states `p.mahlerMeasure ≤ √(∑ i ∈ p.support, ‖p.coeff i‖ ^ 2)`. The proof uses Jensen's inequality twice, for the convex functions $\exp$ and $t \mapsto t^2$, and then `Polynomial.sum_sq_norm_coeff_eq_circleAverage`.

<?decl Polynomial.mahlerMeasure_le_sqrt_sum_sq_norm_coeff?>
:::

**Corollary (Mignotte's bound).** Let $g, h \in \mathbb{C}[X]$ with $M(h) \ge 1$, and let $m = \deg g$. For each $k$, the coefficient $g_k$ of $X^k$ in $g$ satisfies
$$|g_k| \le \binom{m}{k} M(gh).$$

*Proof.* Write $g = b (X - \beta_1) \cdots (X - \beta_m)$. By the formulas of Vieta, $g_k = (-1)^{m-k} b\, e_{m-k}(\beta_1, \dots, \beta_m)$, where $e_{m-k}$ is the sum of the $\binom{m}{m-k} = \binom{m}{k}$ products of $m - k$ distinct roots. For one such product, $\prod_{j \in S} |\beta_j| \le \prod_{j=1}^m \max(1, |\beta_j|)$, because each factor is at most its maximum with $1$, and the new factors are at least $1$. So $|g_k| \le \binom{m}{k} |b| \prod_j \max(1, |\beta_j|) = \binom{m}{k} M(g)$ by the theorem above. Last, $M(g) \le M(g) M(h) = M(gh)$ by multiplicativity. $\square$

The hypothesis $M(h) \ge 1$ holds when $h$ has integer coefficients and $h \ne 0$, because then $M(h) \ge |\text{leading coefficient}| \ge 1$. So for a factor $g$ of an integer polynomial $f$, the coefficients of $g$ are bounded in terms of $f$ alone. With Landau's inequality, $|g_k| \le \binom{m}{k} (\sum_i |f_i|^2)^{1/2}$.

::: mathlib
`Polynomial.norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure` · `Mathlib.Analysis.Polynomial.MahlerMeasure`

Mathlib states `1 ≤ h.mahlerMeasure → ‖g.coeff n‖ ≤ g.natDegree.choose n * (g * h).mahlerMeasure`. The proof combines `Polynomial.norm_coeff_le_choose_mul_mahlerMeasure`, the bound $|g_k| \le \binom{m}{k} M(g)$, with `Polynomial.mahlerMeasure_mul`.

<?decl Polynomial.norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure?>
:::

### Examples

**Example (The golden ratio).** Let $p = X^2 - X - 1$. Its roots are $\varphi = (1 + \sqrt 5)/2 \approx 1.618$ and $-1/\varphi \approx -0.618$. Only $\varphi$ is outside the unit disc, and the leading coefficient is $1$, so $M(p) = \varphi$. Landau's inequality gives $M(p) \le \sqrt{1 + 1 + 1} = \sqrt 3 \approx 1.732$, which is true. The coefficient bound of Mignotte with $h = 1$ gives $|p_1| \le \binom{2}{1}\varphi \approx 3.24$, and indeed $|p_1| = 1$.

**Example (Roots on the circle).** Let $p = X^n - 1$ with $n \ge 1$. All roots are $n$th roots of unity, so $M(p) = 1$. The function $\log|e^{in\theta} - 1|$ has $n$ singularities on $[0, 2\pi)$, and the theorem says that its average is $0$. Parseval's identity is direct here: $|e^{in\theta} - 1|^2 = 2 - 2\cos n\theta$, its average is $2$, and $|a_0|^2 + |a_n|^2 = 1 + 1 = 2$. Landau's inequality gives $1 \le \sqrt 2$.

**Example (The Fourier coefficients of $1 + 2X$).** On the circle, $p^\circ(\theta) = 1 + 2e^{i\theta}$. For $n = -1$, the coefficient is the average of $e^{i\theta} + 2 e^{2i\theta}$, which is $0$. For $n = 0$ it is the average of $1 + 2e^{i\theta}$, which is $1$. For $n = 1$ it is the average of $e^{-i\theta} + 2$, which is $2$. These are $0$, $a_0$ and $a_1$, as the proposition states.

**Example (The binomial in Mignotte's bound is necessary).** Let $g = (X + 1)^m$ and $h = 1$. The only root of $g$ is $-1$, on the circle, so $M(g) = 1$. The coefficient of $X^k$ in $g$ is $\binom{m}{k} = \binom{m}{k} M(gh)$. So the bound is an equality for each $k$, and the factor $\binom{m}{k}$ cannot be removed. The example also shows that the coefficients of a polynomial can be large while its Mahler measure is $1$.

**Example (A factor with a larger coefficient).** The polynomial $X^{105} - 1$ has the coefficients $1$, $0$ and $-1$ only. One of its factors over $\mathbb{Z}$ is the cyclotomic polynomial $\Phi_{105}$, of degree $48$, and a well known computation shows that $\Phi_{105}$ has the coefficient $-2$. So a factor can have larger coefficients than the product. Mignotte's bound with $M(X^{105} - 1) = 1$ limits this growth: each coefficient of a factor of degree $m$ is at most $\binom{m}{k}$ in absolute value.

### The library around it

The module `Mathlib.Analysis.Polynomial.Fourier` gives the bridge to Fourier analysis.

- `Polynomial.toAddCircle`: the algebra map from `ℂ[X]` to `C(AddCircle (2 * π), ℂ)` that evaluates a polynomial at $e^{i\theta}$.
- `Polynomial.fourierCoeff_toAddCircle`: the Fourier coefficient of index $n \in \mathbb{Z}$ is the coefficient of $X^n$ for $n \ge 0$ and $0$ for $n < 0$.
- `Polynomial.fourierCoeff_toAddCircle_natCast`: the Fourier coefficient of index $n \in \mathbb{N}$ is `p.coeff n`. The negative indices have `Polynomial.fourierCoeff_toAddCircle_eq_zero_of_lt_zero`.
- `Polynomial.sum_sq_norm_coeff_eq_circleAverage`: Parseval's identity, the sum of $|a_i|^2$ over the support is the circle average of $|p|^2$.

The module `Mathlib.Analysis.Polynomial.MahlerMeasure` defines `Polynomial.logMahlerMeasure` and `Polynomial.mahlerMeasure`, and Section 1 of this chapter lists the first rules. The formula with the roots has the logarithmic form `Polynomial.logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots`, and the product over a multiset of polynomials is `Polynomial.prod_mahlerMeasure_eq_mahlerMeasure_prod`. The lower bounds are `Polynomial.leadingCoeff_le_mahlerMeasure` and `Polynomial.one_le_mahlerMeasure_of_one_le_norm_leadingCoeff`.

- `Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots`: $M(p) = |a_n| \prod \max(1, |\alpha|)$ over the multiset of roots.
- `Polynomial.mahlerMeasure_le_sqrt_sum_sq_norm_coeff`: Landau's inequality.
- `Polynomial.norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure`: Mignotte's bound for a factor $g$ of $gh$ with $M(h) \ge 1$.

Other upper bounds are `Polynomial.mahlerMeasure_le_sum_norm_coeff`, the sum of the $|a_i|$, and `Polynomial.mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm`. The reverse bounds are `Polynomial.norm_coeff_le_choose_mul_mahlerMeasure` and `Polynomial.supNorm_le_choose_natDegree_div_two_mul_mahlerMeasure`. For a polynomial over another ring, `Polynomial.mapMahlerMeasure p v` maps the coefficients to $\mathbb{C}$ with a ring homomorphism `v` first. With an isometry `v`, a monic polynomial has measure at least $1$ (`Polynomial.Monic.one_le_mapMahlerMeasure`).

### Exercises

1. (A) Compute $M(3X^2 + 10X + 3)$ from its roots, and check Landau's inequality for it.
2. (A) Prove that $M(p) = M(p^*)$, where $p^*(X) = X^n p(1/X)$ is the reciprocal polynomial of a polynomial $p$ of degree $n$ with $p(0) \ne 0$. Use the formula with the roots, and then give a second proof with the integral.
3. (B) Let $n \ge 1$. Prove that $M(p(X^n)) = M(p)$. (The roots of $p(X^n)$ are the $n$th roots of the roots of $p$.)
4. (B) Use Parseval's identity to prove that $|a_k| \le \max_{|z| = 1} |p(z)|$ for each coefficient $a_k$ of $p$. Compare with the Cauchy estimate of complex analysis.
5. (B) Let $p \ne 0$. Prove that $M(p) = |a_n|$ if and only if all roots of $p$ are in the closed unit disc, and that $M(p) = |a_0|$ if and only if no root of $p$ is in the open unit disc.
6. (B) Let $p \ne 0$ have integer coefficients. Prove that $M(p) \ge 1$. Then prove that $M(p) = 1$ for $p = X^n \Phi(X)$, where $\Phi$ is a product of cyclotomic polynomials.
7. (C) Prove the theorem of Kronecker: let $p \in \mathbb{Z}[X]$ be monic with $p(0) \ne 0$ and $M(p) = 1$. Then all roots of $p$ are roots of unity. (Hint: all roots are on the circle. For $k \ge 1$, the polynomial $p_k$ with the roots $\alpha_j^k$ has integer coefficients and $M(p_k) = 1$. Use the bound $|a_i| \le \binom{n}{i} M$ to show that there are only finitely many such polynomials.)

### Notes and history

The Mahler measure has the name of Kurt Mahler. The formula with the roots is the special case for polynomials of Jensen's formula for holomorphic functions. Landau's inequality and Mignotte's bound have the names of Edmund Landau and Maurice Mignotte. Mignotte's bound is a step of the algorithm of Berlekamp and Zassenhaus, which factors integer polynomials: it bounds the coefficients of each factor, so a computation modulo a large prime power determines the factors.

The theorem of Kronecker in Exercise 7 shows that $M(p) = 1$ only for products of $X$ and cyclotomic polynomials. The question of Lehmer asks if there is a constant $c > 1$ with $M(p) \ge c$ for each other integer polynomial. The smallest value above $1$ that is known is $M \approx 1.17628$, for the polynomial $X^{10} + X^9 - X^7 - X^6 - X^5 - X^4 - X^3 + X + 1$ of Lehmer. The question is open.

### Reference

<?reference?>
