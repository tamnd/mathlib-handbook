---
title: The Peano remainder for curves in a normed space
kind: theory
modules:
  - Mathlib.Analysis.Calculus.Taylor
explains:
  E3: [taylor_isLittleO]
  E2: [taylorCoeffWithin, taylorWithin, taylor_tendsto, Real.taylor_tendsto, taylor_mean_remainder]
  E1: auto
lower:
  taylorCoeffWithin: "the coefficient of degree k in taylorWithin, the iterated derivative within the set divided by k factorial"
  taylorWithin: "the Taylor polynomial as an element of PolynomialModule, the object that taylorWithinEval evaluates"
  taylor_tendsto: "the limit form of taylor_isLittleO, obtained by division by the power of x minus the center"
  Real.taylor_tendsto: "the case of real values of taylor_tendsto, with a quotient in place of a scalar multiplication"
  taylor_mean_remainder: "the common source of taylor_mean_remainder_lagrange and taylor_mean_remainder_cauchy, from the Cauchy mean value theorem"
families: []
requires: [V13, V15.C03, V15.C04, V15.C07, V17.C01, V17.C03, V17.C04]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The Peano remainder for curves in a normed space

### Overview

Volume 15, Chapter 4 proved the Peano form of Taylor's theorem for a real function: if $f$ is of class $C^n$ on an interval, then $f(x) - P_n(x) = o\big((x - x_0)^n\big)$. That proof uses the Lagrange remainder, so it needs an intermediate point. For a curve $f : \mathbb{R} \to E$ with values in a normed space there is no intermediate point (Section 1). This section proves the Peano form for such curves with a different method: an induction on $n$ that uses only the mean value inequality of Chapter 3.

The curves are defined on a convex set $s \subseteq \mathbb{R}$, that is, an interval of any kind, and the derivatives are taken within $s$. So the theorem applies at an end point of a closed interval, where only one-sided derivatives exist. This is the form of the Taylor theory in Mathlib, and Section 1 uses it on the segment from $x$ to $x + h$.

Throughout, $E$ is a real normed space, $s \subseteq \mathbb{R}$ and $f : \mathbb{R} \to E$. Write $f^{(k)}_s$ for the iterated derivative of order $k$ within $s$ (Chapter 4), with $f^{(0)}_s = f$ and $f^{(k+1)}_s$ the derivative within $s$ of $f^{(k)}_s$.

### Definitions

**Definition (Taylor coefficient and Taylor polynomial within a set).** Let $x_0 \in \mathbb{R}$ and $n \in \mathbb{N}$. The *Taylor coefficient of degree $k$* of $f$ at $x_0$ within $s$ is the vector
$$c_k = \frac{1}{k!} f^{(k)}_s(x_0) \in E.$$
The *Taylor polynomial of degree $n$* is the polynomial with coefficients in $E$
$$T_n(f; s, x_0)(x) = \sum_{k=0}^{n} c_k\,(x - x_0)^k = \sum_{k=0}^{n} \frac{(x - x_0)^k}{k!} f^{(k)}_s(x_0).$$

The coefficients are vectors and the variable is a real number, so $T_n$ is a polynomial map $\mathbb{R} \to E$. For $E = \mathbb{R}$ and $s$ an open interval it is the polynomial $P_n$ of Volume 15. At the center, $T_n(f; s, x_0)(x_0) = c_0 = f(x_0)$. The definition makes sense for every $f$, because $f^{(k)}_s$ takes the junk value $0$ where the derivative within $s$ does not exist.

::: mathlib
`taylorWithin` · `Mathlib.Analysis.Calculus.Taylor`

`taylorCoeffWithin f k s x₀` is `(k ! : ℝ)⁻¹ • iteratedDerivWithin k f s x₀`. `taylorWithin f n s x₀` is the polynomial as an element of `PolynomialModule ℝ E`, the polynomials with coefficients in the module `E`: the sum over `k ∈ Finset.range (n + 1)` of the monomial `PolynomialModule.single ℝ k (taylorCoeffWithin f k s x₀)` composed with `X - C x₀`. The map $x \mapsto T_n(x)$ is `taylorWithinEval f n s x₀`, defined as `PolynomialModule.eval x (taylorWithin f n s x₀)`. In proofs, `taylor_within_apply` gives the explicit sum, `taylorWithinEval_self` the value $f(x_0)$ at the center, and `taylorWithinEval_succ` the step from $n$ to $n + 1$.

<?decl taylorWithin?>
<?decl taylorCoeffWithin?>
:::

### Theorems and proofs

The proof of the main theorem needs two lemmas. The first computes the derivative of a Taylor polynomial in its variable.

**Lemma (The derivative of a Taylor polynomial).** For each $f$, $s$, $x_0$ and $n$, the map $x \mapsto T_{n+1}(f; s, x_0)(x)$ has at each $x \in \mathbb{R}$ the derivative
$$T_n(f'_s; s, x_0)(x), \qquad \text{where } f'_s = f^{(1)}_s.$$

*Proof.* The term of degree $k$ is $x \mapsto \frac{(x - x_0)^k}{k!} f^{(k)}_s(x_0)$, a real polynomial times a fixed vector. Its derivative is $0$ for $k = 0$ and $\frac{(x - x_0)^{k-1}}{(k-1)!} f^{(k)}_s(x_0)$ for $k \ge 1$. By the definition of the iterated derivative within $s$, $f^{(k)}_s = (f'_s)^{(k-1)}_s$. With $j = k - 1$ the sum of the derivatives is
$$\sum_{j=0}^{n} \frac{(x - x_0)^j}{j!} (f'_s)^{(j)}_s(x_0) = T_n(f'_s; s, x_0)(x). \qquad \square$$

The second lemma turns a little-o bound on a derivative into a little-o bound on the function, with one more power.

**Lemma (Integration of a little-o bound).** Let $s$ be convex, $x_0 \in s$, and let $g : \mathbb{R} \to E$ have a derivative $g'(x)$ within $s$ at each $x \in s$. If $g'(x) = o\big((x - x_0)^n\big)$ as $x \to x_0$ in $s$, then
$$g(x) - g(x_0) = o\big((x - x_0)^{n+1}\big) \quad \text{as } x \to x_0 \text{ in } s.$$

*Proof.* Let $\varepsilon > 0$. There is $\delta > 0$ with $\|g'(t)\| \le \varepsilon |t - x_0|^n$ for each $t \in s$ with $|t - x_0| < \delta$. Let $x \in s$ with $|x - x_0| < \delta$, and let $J$ be the closed interval between $x_0$ and $x$. Since $s$ is convex, $J \subseteq s$, so $g$ has the derivative $g'(t)$ within $J$ at each $t \in J$. For $t \in J$, $|t - x_0| \le |x - x_0|$, so $\|g'(t)\| \le \varepsilon |x - x_0|^n$. The mean value inequality of Chapter 3 on $J$ gives
$$\|g(x) - g(x_0)\| \le \varepsilon |x - x_0|^n \cdot |x - x_0| = \varepsilon |x - x_0|^{n+1}.$$
Since $\varepsilon$ is arbitrary, this is the claim. $\square$

**Theorem (Peano remainder for curves).** Let $s \subseteq \mathbb{R}$ be convex, $x_0 \in s$, and let $f : \mathbb{R} \to E$ be of class $C^n$ on $s$. Then
$$f(x) - T_n(f; s, x_0)(x) = o\big((x - x_0)^n\big) \quad \text{as } x \to x_0 \text{ in } s.$$

::: mathlib
`taylor_isLittleO` · `Mathlib.Analysis.Calculus.Taylor`

`Convex ℝ s → x₀ ∈ s → ContDiffOn ℝ n f s → (fun x ↦ f x - taylorWithinEval f n s x₀ x) =o[𝓝[s] x₀] fun x ↦ (x - x₀) ^ n`. Here `n` is a natural number, cast into the smoothness exponents. For `s = univ` and `ContDiff ℝ n f` the form is `taylor_isLittleO_univ`. The first lemma above is `hasDerivAt_taylorWithinEval_succ`, and the second is `Convex.isLittleO_pow_succ_real`.

<?decl taylor_isLittleO?>
:::

*Proof.* Induction on $n$, for all $f$ at the same time.

For $n = 0$, $T_0(f; s, x_0)(x) = f(x_0)$, and the claim $f(x) - f(x_0) = o(1)$ says that $f(x) \to f(x_0)$ as $x \to x_0$ in $s$. This is the continuity of $f$ within $s$ at $x_0$, which holds since $f$ is of class $C^0$ on $s$.

Assume the theorem for $n$, and let $f$ be of class $C^{n+1}$ on $s$. If $s = \{x_0\}$, the only point of $s$ is $x_0$, where both sides are $0$ because $T_{n+1}(f; s, x_0)(x_0) = f(x_0)$. So the claim holds. Otherwise $s$ is an interval with more than one point. Then $s$ has a nonempty interior, so the derivatives within $s$ are unique at each point of $s$ (Chapter 1, Section 2). Consequently $f'_s$ is of class $C^n$ on $s$ (Chapter 4), and the hypothesis of the induction gives
$$f'_s(x) - T_n(f'_s; s, x_0)(x) = o\big((x - x_0)^n\big) \quad \text{as } x \to x_0 \text{ in } s.$$
Put $g(x) = f(x) - T_{n+1}(f; s, x_0)(x)$. Since $n + 1 \ge 1$, $f$ is differentiable within $s$ at each $x \in s$, with the derivative $f'_s(x)$. By the first lemma, $g$ has the derivative $f'_s(x) - T_n(f'_s; s, x_0)(x)$ within $s$ at each $x \in s$, and this derivative is $o\big((x - x_0)^n\big)$. Also $g(x_0) = 0$. The second lemma gives $g(x) = g(x) - g(x_0) = o\big((x - x_0)^{n+1}\big)$. $\square$

The proof does not use the integral, and it does not use the derivative of order $n + 1$. Compare the theorem on the Peano form in Section 1: there $f$ is defined on a ball of a normed space, and the proof uses the comparison lemma on the segment.

**Corollary (Limit form).** Under the hypotheses of the theorem,
$$\frac{1}{(x - x_0)^n}\big(f(x) - T_n(f; s, x_0)(x)\big) \to 0 \quad \text{as } x \to x_0 \text{ in } s,$$
where the left side is read as $0$ at $x = x_0$. For $E = \mathbb{R}$ this is $\big(f(x) - T_n(x)\big)/(x - x_0)^n \to 0$.

*Proof.* For $x \ne x_0$ the norm of the left side is $\|f(x) - T_n(x)\|/|x - x_0|^n$, which tends to $0$ by the theorem. At $x = x_0$ the value is $0$ by the convention, so the limit along the neighbourhoods of $x_0$ in $s$ is $0$. For real values the scalar multiplication by $1/(x - x_0)^n$ is the quotient. $\square$

::: mathlib
`taylor_tendsto` · `Mathlib.Analysis.Calculus.Taylor`

`taylor_tendsto` has the hypotheses of `taylor_isLittleO` and the conclusion `Filter.Tendsto (fun x ↦ ((x - x₀) ^ n)⁻¹ • (f x - taylorWithinEval f n s x₀ x)) (𝓝[s] x₀) (𝓝 0)`. The convention of the corollary is the Mathlib convention $0^{-1} = 0$. `Real.taylor_tendsto` is the form for `f : ℝ → ℝ` with the quotient `(f x - taylorWithinEval f n s x₀ x) / (x - x₀) ^ n`.

<?decl taylor_tendsto?>
<?decl Real.taylor_tendsto?>
:::

#### The general mean value form for real functions

For a real function, the remainder has a form with an intermediate point and a free auxiliary function. Section 1 and Volume 15 deduce the remainders of Lagrange and Cauchy from it. Let $I$ be the closed interval between $x_0$ and $x$ and $I^\circ$ its interior, and take the derivatives within $I$.

**Proposition (General mean value remainder).** Let $x_0 \ne x$, let $f : \mathbb{R} \to \mathbb{R}$ be of class $C^n$ on $I$ with $f^{(n)}_I$ differentiable on $I^\circ$. Let $g$ be continuous on $I$, with a derivative $g'(t) \ne 0$ at each $t \in I^\circ$. Then there is $\xi \in I^\circ$ with
$$f(x) - T_n(f; I, x_0)(x) = \frac{(x - \xi)^n}{n!}\cdot\frac{g(x) - g(x_0)}{g'(\xi)}\cdot f^{(n+1)}_I(\xi).$$

*Proof.* Let $F(t) = T_n(f; I, t)(x) = \sum_{k \le n} \frac{(x - t)^k}{k!} f^{(k)}_I(t)$, the Taylor polynomial with the center $t$, evaluated at $x$. Then $F(x) = f(x)$ and $F(x_0) = T_n(f; I, x_0)(x)$. The functions $f^{(k)}_I$ for $k \le n$ are continuous on $I$, so $F$ is continuous on $I$. On $I^\circ$ the product rule and the telescoping sum of Section 1 give $F'(t) = \frac{(x - t)^n}{n!} f^{(n+1)}_I(t)$. The Cauchy mean value theorem of Volume 15, Chapter 3 gives $\xi \in I^\circ$ with $\big(F(x) - F(x_0)\big) g'(\xi) = \big(g(x) - g(x_0)\big) F'(\xi)$. Divide by $g'(\xi) \ne 0$. $\square$

::: mathlib
`taylor_mean_remainder` · `Mathlib.Analysis.Calculus.Taylor`

The interval is `Set.uIcc x₀ x` and its interior `Set.uIoo x₀ x`, so $x < x_0$ is allowed. The conclusion is `∃ x' ∈ Set.uIoo x₀ x, f x - taylorWithinEval f n (Set.uIcc x₀ x) x₀ x = ((x - x') ^ n / n ! * (g x - g x₀) / g' x') • iteratedDerivWithin (n + 1) f (Set.uIcc x₀ x) x'`. The proof applies `exists_ratio_hasDerivAt_eq_ratio_slope` to the map $t \mapsto F(t)$, whose derivative is `taylorWithinEval_hasDerivAt_Ioo`.

<?decl taylor_mean_remainder?>
:::

With $g(t) = (x - t)^{n+1}$ this is the Lagrange remainder `taylor_mean_remainder_lagrange`, and with $g(t) = t$ the Cauchy remainder `taylor_mean_remainder_cauchy` (Section 1).

### Examples

**Example (The circle).** Let $f(t) = (\cos t, \sin t)$ in $\mathbb{R}^2$, $s = \mathbb{R}$ and $x_0 = 0$. The derivatives at $0$ are $f(0) = (1, 0)$, $f'(0) = (0, 1)$, $f''(0) = (-1, 0)$. So
$$T_2(f; \mathbb{R}, 0)(t) = \big(1 - \tfrac{t^2}{2},\ t\big), \qquad f(t) - T_2(t) = \big(\cos t - 1 + \tfrac{t^2}{2},\ \sin t - t\big).$$
The two coordinates are bounded by $t^4/24$ and $|t|^3/6$, so the remainder is $o(t^2)$, as the theorem states. By Section 1, no $\xi$ gives the remainder in the form $\frac{t^3}{3!}f'''(\xi)$ for all $t$. The Peano form still holds.

**Example (An end point).** Let $s = [0, \infty)$ and $f(t) = t\sqrt{|t|}$, with values in $\mathbb{R}$. On $s$, $f(t) = t^{3/2}$ and $f'_s(t) = \frac32 t^{1/2}$, continuous on $s$, with $f'_s(0) = 0$. So $f$ is of class $C^1$ on $s$, and the theorem with $n = 1$ gives $f(t) - \big(f(0) + f'_s(0)t\big) = t^{3/2} = o(t)$ as $t \to 0$ in $s$. The derivative $f'_s$ is not differentiable at $0$ within $s$, since $\frac32 t^{1/2}/t \to \infty$. So the theorem with $n = 2$ does not apply, and indeed $t^{3/2}$ is not $o(t^2)$.

**Example (A polynomial curve).** Let $f(t) = (t^2, t^3)$ in $\mathbb{R}^2$ and $x_0 = 0$. Then $T_2(t) = (t^2, 0)$ and $f(t) - T_2(t) = (0, t^3) = o(t^2)$. The curve has the derivative $0$ at $0$ and a cusp there. The Taylor polynomial of degree $2$ already shows the direction $(1, 0)$ in which the curve leaves the origin, while the derivative of order $1$ shows nothing.

**Example (The remainder of Schlömilch).** Take $g(t) = (x - t)^p$ with $p > 0$ in the proposition. Then $g'(\xi) = -p(x - \xi)^{p-1} \ne 0$ on $I^\circ$, and $g(x) - g(x_0) = -(x - x_0)^p$, so
$$f(x) - T_n(x) = \frac{f^{(n+1)}_I(\xi)}{n!\,p}(x - \xi)^{n+1-p}(x - x_0)^p.$$
The case $p = n + 1$ is the remainder of Lagrange and the case $p = 1$ is the remainder of Cauchy.

### The library around it

The file `Mathlib.Analysis.Calculus.Taylor` contains all the results of this section, for curves `f : ℝ → E` in a real normed space. The other forms of the remainder are in Section 1: `taylor_mean_remainder_bound` and `exists_taylor_mean_remainder_bound` bound the remainder with a constant times $(x - a)^{n+1}$, and `taylor_integral_remainder` gives the integral form. `continuousOn_taylorWithinEval` states that $T_n(f; s, t)(x)$ is continuous in the center $t$. The second lemma of the section is `Convex.isLittleO_pow_succ_real` in `Mathlib.Analysis.Calculus.MeanValue`. For the iterated derivative within a set, `iteratedDerivWithin_succ'` gives $f^{(k+1)}_s = (f'_s)^{(k)}_s$.

Common errors of a learner:

- Using the derivatives of $f$ on $\mathbb{R}$ in place of the derivatives within $s$. The two differ at an end point of $s$, and `taylorWithinEval` uses `iteratedDerivWithin`.
- Expecting `taylor_isLittleO` for a set that is not convex. The proof uses the segment from $x_0$ to $x$ inside $s$.
- Forgetting that `n` in `ContDiffOn ℝ n f s` is a cast of a natural number. The case `n = ω` has no Taylor polynomial of degree $\omega$.

### Exercises

1. (A) Compute $T_3(f; \mathbb{R}, 0)$ for $f(t) = (e^t, t e^t)$ in $\mathbb{R}^2$.
2. (A) Let $p(t) = \sum_{k=0}^{n} a_k t^k$ with $a_k \in E$. Show that $T_n(p; \mathbb{R}, 0) = p$.
3. (A) Show that $T_n(f; s, x_0)(x_0) = f(x_0)$ for each $f$, $s$ and $n$.
4. (B) Let $s$ be an interval with more than one point, $x_0 \in s$, and let $P$ be a polynomial of degree at most $n$ with coefficients in $E$ such that $P(x) = o\big((x - x_0)^n\big)$ as $x \to x_0$ in $s$. Show that $P = 0$. Deduce that $T_n(f; s, x_0)$ is the only polynomial of degree at most $n$ with the property of the theorem.
5. (B) Let $f(t) = t^{5/2}$ on $s = [0, 1]$. Find the largest $n$ for which the theorem applies at $x_0 = 0$, and check its conclusion directly.
6. (B) Prove the second lemma for $n = 0$ without the mean value inequality, from the definition of the derivative, in the case where $g'$ is continuous on $s$ and $E = \mathbb{R}$.
7. (C) Let $f$ be of class $C^n$ on a convex set $s$ with $x_0 \in s$, with $f^{(k)}_s(x_0) = 0$ for $k < n$ and $f^{(n)}_s(x_0) \ne 0$. Show that there is $\delta > 0$ with $f(x) \ne f(x_0)$ for each $x \in s$ with $0 < |x - x_0| < \delta$.

### Notes and history

The textbooks call the form $o\big((x - x_0)^n\big)$ of the remainder the Peano form, after Giuseppe Peano. It needs only $n$ derivatives. The method of this section, which integrates a little-o bound with the mean value inequality, is the one of the books on calculus in Banach spaces, for example Dieudonné, *Foundations of Modern Analysis*, Chapter VIII. The general remainder with the free function $g$ is the remainder of Schlömilch and Roche in the textbooks.

### Reference

<?reference?>
