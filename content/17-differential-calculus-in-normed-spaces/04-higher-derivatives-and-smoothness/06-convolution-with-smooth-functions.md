---
title: Convolution with smooth functions
kind: theory
modules:
  - Mathlib.Analysis.Calculus.ContDiff.Convolution
  - Mathlib.Analysis.Calculus.BumpFunction.Convolution
explains:
  E3: [HasCompactSupport.contDiff_convolution_left, ContDiffBump.convolution_tendsto_right]
  E2: []
  E1: auto
families: []
requires: [V16, V17.C02, V17.C03, V18]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Convolution with smooth functions

### Overview

Convolution with a smooth function of compact support turns a locally integrable function into a smooth one. With a family of bumps whose supports shrink to $0$, the convolutions converge back to the function at each point of continuity. These two facts are the basis of the smooth approximation of functions, and Section 5 lists the library around them. This section proves both theorems in the general form of Mathlib: the convolution takes a bilinear map $L$, the derivative passes onto the smooth factor, and the convergence holds also when the function and the point of evaluation vary.

Throughout, $\mathbb{K}$ is $\mathbb{R}$ or $\mathbb{C}$, $G$ is a normed space over $\mathbb{K}$ with an s-finite Borel measure $\mu$ that is invariant under translations and under $t \mapsto -t$, and $E$, $E'$, $F$ are normed spaces over $\mathbb{K}$ with $F$ complete. The measure theory is that of Volume 18.

### Definitions

**Definition (Convolution).** Let $L : E \times E' \to F$ be a continuous bilinear map, $f : G \to E$ and $g : G \to E'$. The *convolution* of $f$ and $g$ with respect to $L$ is
$$(f \star_L g)(x) = \int_G L\big(f(t), g(x - t)\big)\,d\mu(t),$$
where the integral exists, and $0$ elsewhere.

For $E = E' = F = \mathbb{K}$ and $L(a, b) = ab$ this is the classical $\int f(t)g(x - t)\,dt$. For $E = \mathbb{R}$, $E' = F$ and $L(a, b) = ab$, a scalar function is convolved with a vector function. The change of variables $t \mapsto x - t$, which preserves $\mu$, gives the second form
$$(f \star_L g)(x) = \int_G L\big(f(x - t), g(t)\big)\,d\mu(t).$$

::: mathlib
`MeasureTheory.convolution` · `Mathlib.Analysis.Convolution`

`MeasureTheory.convolution f g L μ x = ∫ t, L (f t) (g (x - t)) ∂μ`, written `(f ⋆[L, μ] g) x`. The second form is `MeasureTheory.convolution_eq_swap`, and `MeasureTheory.convolution_flip` exchanges the two factors and replaces $L$ by its flip.

<?decl MeasureTheory.convolution?>
:::

**Definition (Mollifier).** Let $G$ be finite-dimensional and real, and $\mu$ an additive Haar measure. For a smooth bump $\varphi$ at $0$ of Section 3, with inner radius $r_{\mathrm{in}}$ and outer radius $r_{\mathrm{out}}$, the *normed bump* is $\varphi^\sharp = \varphi/\int\varphi\,d\mu$.

The motivation is a weight of total mass $1$ concentrated near $0$, so that $\varphi^\sharp \star g$ is an average of $g$ over a small ball. By Section 3, $\varphi^\sharp$ is smooth, $\varphi^\sharp \ge 0$, $\int \varphi^\sharp\,d\mu = 1$, the support of $\varphi^\sharp$ is the closed ball $\bar B(0, r_{\mathrm{out}})$, and $\varphi^\sharp(-x) = \varphi^\sharp(x)$.

::: mathlib
`ContDiffBump.normed` · `Mathlib.Analysis.Calculus.BumpFunction.Normed`

`φ.normed μ` for `φ : ContDiffBump c`. The properties are `ContDiffBump.nonneg_normed`, `ContDiffBump.integral_normed`, `ContDiffBump.support_normed_eq` and `ContDiffBump.normed_neg`.

<?decl ContDiffBump.normed?>
:::

### Theorems and proofs

**Theorem (Smoothness of a convolution).** Let $n \in \mathbb{N} \cup \{\infty\}$, $f : G \to E$ of class $C^n$ with compact support, and $g : G \to E'$ locally integrable. Then $f \star_L g$ is of class $C^n$.

::: mathlib
`HasCompactSupport.contDiff_convolution_left` · `Mathlib.Analysis.Calculus.ContDiff.Convolution`

For `L : E →L[𝕜] E' →L[𝕜] F` and a measure with `[μ.IsAddLeftInvariant] [μ.IsNegInvariant]`, it states `HasCompactSupport f → ContDiff 𝕜 n f → LocallyIntegrable g μ → ContDiff 𝕜 n (f ⋆[L, μ] g)`. The mirror form `HasCompactSupport.contDiff_convolution_right` has the smooth factor on the right.

<?decl HasCompactSupport.contDiff_convolution_left?>
:::

The proof takes two lemmas. Let $K$ be the compact support of $f$ and $x_0 \in G$. For $\|x - x_0\| \le 1$, the map $t \mapsto f(x - t)$ vanishes outside $x - K \subseteq K_1 = x_0 - K + \bar B(0, 1)$. If $f = 0$ there is nothing to prove. Otherwise $f$ is a nonzero continuous map with compact support, so some open set $\{f \neq 0\}$ has compact closure, and then $G$ is locally compact, so finite-dimensional by the theorem of Riesz, a well-known result of functional analysis. Then closed balls are compact, and $K_1$ is compact. Since $g$ is locally integrable, $\int_{K_1}\|g\|\,d\mu < \infty$.

**Lemma 1 (Continuity).** Under the hypotheses with $n = 0$, $f \star_L g$ is continuous.

*Proof.* A continuous map with compact support is uniformly continuous, so $\omega(\delta) = \sup_{\|u - u'\| \le \delta}\|f(u) - f(u')\|$ tends to $0$ as $\delta \to 0$. By the second form, for $\|x - x_0\| \le 1$,
$$\|(f \star_L g)(x) - (f \star_L g)(x_0)\| \le \int_{K_1}\|L\|\,\|f(x - t) - f(x_0 - t)\|\,\|g(t)\|\,d\mu(t) \le \|L\|\,\omega(\|x - x_0\|)\int_{K_1}\|g\|\,d\mu.$$
The right side tends to $0$ as $x \to x_0$. $\square$

**Lemma 2 (The derivative passes onto $f$).** Let $f$ be of class $C^1$ with compact support. Then $f \star_L g$ is differentiable, and
$$D(f \star_L g)(x) = (Df \star_{L'} g)(x), \qquad L'(A, b)h = L(Ah, b),$$
for $A \in L(G, E)$, $b \in E'$ and $h \in G$. Here $L' : L(G, E) \times E' \to L(G, F)$ is continuous bilinear with $\|L'\| \le \|L\|$.

*Proof.* Use the second form, and put $\Phi(x, t) = L\big(f(x - t), g(t)\big)$. For fixed $t$, the chain rule of Chapter 2 gives the derivative $h \mapsto L\big(Df(x - t)h, g(t)\big) = L'\big(Df(x - t), g(t)\big)h$ of $x \mapsto \Phi(x, t)$. For $\|x - x_0\| < 1$ and all $t$, this derivative has norm at most
$$\|L\|\,\sup_G\|Df\|\,\|g(t)\|\,\mathbf{1}_{K_1}(t),$$
which is an integrable function of $t$ that does not depend on $x$. The value $\Phi(x_0, \cdot)$ is integrable for the same reason. The theorem on the derivative of an integral with a parameter under an integrable bound (Chapter 3, Section 3) gives that $x \mapsto \int \Phi(x, t)\,d\mu(t)$ is differentiable at $x_0$ with the derivative $\int L'\big(Df(x_0 - t), g(t)\big)\,d\mu(t)$. This is $(Df \star_{L'} g)(x_0)$ in the second form. $\square$

*Proof of the theorem.* For $n \in \mathbb{N}$, by induction on $n$, for all spaces $E$, $F$ and all bilinear maps $L$ at the same time. For $n = 0$ this is Lemma 1. Let $f$ be of class $C^{n+1}$ with compact support. Then $Df$ is of class $C^n$, and it vanishes outside the support of $f$, so it has compact support. By Lemma 2, $f \star_L g$ is differentiable with derivative $Df \star_{L'} g$. By the induction hypothesis for $Df$ and $L'$, this derivative is of class $C^n$. By the recursive description of Section 2, $f \star_L g$ is of class $C^{n+1}$. For $n = \infty$, $f$ is $C^m$ for each $m \in \mathbb{N}$, so $f \star_L g$ is $C^m$ for each $m$. $\square$

**Theorem (Convergence of mollifications).** Let $G$ be finite-dimensional and real, $\mu$ an additive Haar measure, and $E'$ a real Banach space. Let $(\varphi_i)$ be bumps at $0$ along a filter $l$, with $r_{\mathrm{out}}(\varphi_i) \to 0$. Let $g_i : G \to E'$ be measurable for $i$ near $l$, let $k_i \in G$ with $k_i \to x_0$, and assume that $g_i(y) \to z_0$ as $i \to l$ and $y \to x_0$ jointly. Then
$$(\varphi_i^\sharp \star g_i)(k_i) \to z_0,$$
where the convolution uses $L(a, b) = ab$ for $a \in \mathbb{R}$ and $b \in E'$.

*Proof.* Let $\varepsilon > 0$. By the joint convergence there are $\delta > 0$ and a set $I$ of the filter $l$ with $\|g_i(y) - z_0\| \le \varepsilon$ for $i \in I$ and $\|y - x_0\| < \delta$. Shrink $I$ so that also $r_{\mathrm{out}}(\varphi_i) < \delta/2$ and $\|k_i - x_0\| < \delta/2$ for $i \in I$. Fix $i \in I$. For $t$ in the support $\bar B(0, r_{\mathrm{out}}(\varphi_i))$ of $\varphi_i^\sharp$, $\|k_i - t - x_0\| < \delta$, so $\|g_i(k_i - t) - z_0\| \le \varepsilon$. In particular $t \mapsto \varphi_i^\sharp(t)g_i(k_i - t)$ is bounded and measurable with compact support, so it is integrable. Since $\int\varphi_i^\sharp = 1$,
$$(\varphi_i^\sharp \star g_i)(k_i) - z_0 = \int \varphi_i^\sharp(t)\big(g_i(k_i - t) - z_0\big)\,d\mu(t),$$
and since $\varphi_i^\sharp \ge 0$, the norm of the right side is at most $\int\varphi_i^\sharp(t)\,\varepsilon\,d\mu(t) = \varepsilon$. So $\|(\varphi_i^\sharp \star g_i)(k_i) - z_0\| \le \varepsilon$ for $i \in I$. $\square$

::: mathlib
`ContDiffBump.convolution_tendsto_right` · `Mathlib.Analysis.Calculus.BumpFunction.Convolution`

For `φ : ι → ContDiffBump 0`, the hypotheses are `Tendsto (fun i ↦ (φ i).rOut) l (𝓝 0)`, `∀ᶠ i in l, AEStronglyMeasurable (g i) μ`, `Tendsto (uncurry g) (l ×ˢ 𝓝 x₀) (𝓝 z₀)` and `Tendsto k l (𝓝 x₀)`. The conclusion is `Tendsto (fun i ↦ ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] g i) (k i)) l (𝓝 z₀)`. The key estimate is `ContDiffBump.dist_normed_convolution_le`, and the case of one continuous $g$ is `ContDiffBump.convolution_tendsto_right_of_continuous`.

<?decl ContDiffBump.convolution_tendsto_right?>
:::

**Corollary (Pointwise and locally uniform approximation).** Let $g : G \to E'$ be continuous and let $\varphi_k$ be bumps at $0$ with $r_{\mathrm{out}}(\varphi_k) \to 0$. Then $\varphi_k^\sharp \star g$ is smooth for each $k$, and $\varphi_k^\sharp \star g \to g$ uniformly on each compact set.

*Proof.* Smoothness is the first theorem, with $f = \varphi_k^\sharp$ and the convolution flipped by `MeasureTheory.convolution_flip`. For the uniform convergence, suppose that it fails on a compact set $C$. Then there are $\varepsilon > 0$, a subsequence and points $x_j \in C$ with $\|(\varphi_{k_j}^\sharp \star g)(x_j) - g(x_j)\| \ge \varepsilon$. By compactness, a further subsequence has $x_j \to x_0 \in C$. The theorem with $g_i = g$, the points $x_j$ and $z_0 = g(x_0)$ gives $(\varphi_{k_j}^\sharp \star g)(x_j) \to g(x_0)$, and $g(x_j) \to g(x_0)$ by continuity, a contradiction. $\square$

Here the theorem with a moving point is used: the version for a fixed point does not give the uniform convergence.

### Examples

**Example (Smoothing a step).** Let $G = \mathbb{R}$ with the Lebesgue measure, $\varphi$ a bump at $0$, and $H = \mathbf{1}_{[0, \infty)}$, which is locally integrable. With the second form,
$$(\varphi^\sharp \star H)(x) = \int \varphi^\sharp(t)H(x - t)\,dt = \int_{-\infty}^{x}\varphi^\sharp(t)\,dt.$$
This is a smooth map from $0$ to $1$, constant equal to $0$ for $x \le -r_{\mathrm{out}}$ and to $1$ for $x \ge r_{\mathrm{out}}$. Lemma 2 gives its derivative $(\varphi^{\sharp\prime} \star H)(x) = \int_{-\infty}^{x}\varphi^{\sharp\prime}(t)\,dt = \varphi^\sharp(x)$, which agrees with the fundamental theorem of calculus.

**Example (Smoothing the absolute value).** Let $g(x) = |x|$ on $\mathbb{R}$. For a bump $\varphi$ at $0$ and $x \ge r_{\mathrm{out}}$, the values $x - t$ with $|t| \le r_{\mathrm{out}}$ are positive, so $(\varphi^\sharp \star g)(x) = \int\varphi^\sharp(t)(x - t)\,dt = x$, by $\int\varphi^\sharp = 1$ and the symmetry $\int t\varphi^\sharp(t)\,dt = 0$. In the same way it equals $-x$ for $x \le -r_{\mathrm{out}}$. So the mollification changes $|x|$ only on $(-r_{\mathrm{out}}, r_{\mathrm{out}})$, where it rounds the corner. It is smooth, and it tends to $|x|$ uniformly on $\mathbb{R}$, with error at most $r_{\mathrm{out}}$.

**Counterexample (A point of discontinuity).** In the step example, take $x_0 = 0$ and bumps $\varphi_k$ with $r_{\mathrm{out}} \to 0$. By the symmetry of $\varphi_k^\sharp$, $(\varphi_k^\sharp \star H)(0) = \int_{-\infty}^{0}\varphi_k^\sharp = \frac12$ for each $k$. The limit $\frac12$ is neither $H(0) = 1$ nor the left limit $0$. The hypothesis of joint convergence fails, because $H(y)$ has no limit as $y \to 0$.

**Counterexample (The compact support is needed).** Let $f = 1$ on $\mathbb{R}$, which is smooth, and $g = \mathbf{1}_{[0, \infty)}$. Then $\int f(t)g(x - t)\,dt = \int_{-\infty}^{x} 1\,dt = \infty$ for each $x$, so the convolution does not exist. The compact support of $f$, or a decay condition, is what makes the integral finite for a merely locally integrable $g$.

### The library around it

The file `Mathlib.Analysis.Calculus.ContDiff.Convolution` proves Lemma 2 as `HasCompactSupport.hasFDerivAt_convolution_left`, with derivative `(fderiv 𝕜 f ⋆[precompL G L, μ] g) x`, and the mirror form `HasCompactSupport.hasFDerivAt_convolution_right` with `ContinuousLinearMap.precompR`. The induction of the text is the proof of `HasCompactSupport.contDiff_convolution_right`, and the left form follows from it by `MeasureTheory.convolution_flip`. The bilinear map $L'$ of Lemma 2 is `ContinuousLinearMap.precompL`.

The file `Mathlib.Analysis.Calculus.BumpFunction.Convolution` contains the estimate `ContDiffBump.dist_normed_convolution_le` and its consequences. For a locally integrable $g$ it also proves the convergence at almost every point, under a bound on $r_{\mathrm{out}}/r_{\mathrm{in}}$, which is a form of the differentiation theorem of Lebesgue.

Common errors of a learner:

- Forgetting the compact support of the smooth factor. Without it the integral can diverge.
- Expecting convergence at a jump. The limit is an average of the two sides for a symmetric bump.
- Using a bump $\varphi$ that is not normed. Then the limit is $z_0\int\varphi$, not $z_0$.

### Exercises

1. (A) Let $\varphi$ be a bump at $0$ on $\mathbb{R}$ and $g(x) = x^2$. Show that $(\varphi^\sharp \star g)(x) = x^2 + c$ with $c = \int t^2\varphi^\sharp(t)\,dt$.
2. (A) Show that $(f \star_L g)(x) = \int L(f(x - t), g(t))\,d\mu(t)$ from the definition and the invariance of $\mu$.
3. (B) Let $f$ be of class $C^n$ with compact support on $\mathbb{R}$ and $g$ locally integrable. Show that $(f \star g)^{(k)} = f^{(k)} \star g$ for $k \le n$.
4. (B) Let $g$ be continuous on $\mathbb{R}$ and constant on $(a, b)$. Show that $\varphi^\sharp \star g$ equals this constant on $(a + r_{\mathrm{out}}, b - r_{\mathrm{out}})$.
5. (B) Let $g$ be uniformly continuous on $G$. Show that $\varphi_k^\sharp \star g \to g$ uniformly on $G$ when $r_{\mathrm{out}}(\varphi_k) \to 0$.
6. (B) Let $g$ be continuous on $\mathbb{R}$ with compact support. Show that each $\varphi_k^\sharp \star g$ is smooth with compact support, and deduce that the smooth functions with compact support are dense in the continuous functions with compact support for the sup norm.
7. (C) Let $g : \mathbb{R} \to \mathbb{R}$ be locally integrable, continuous from the right and from the left at $x_0$, with one-sided limits $g(x_0^-)$ and $g(x_0^+)$. Show that $(\varphi_k^\sharp \star g)(x_0) \to \frac12\big(g(x_0^-) + g(x_0^+)\big)$.
8. (C) Let $g$ be continuous on $\mathbb{R}^n$ and $\int g\psi = 0$ for every smooth $\psi$ with compact support. Use the corollary, with $\psi(t) = \varphi_k^\sharp(x - t)$, to show that $g = 0$.

### Notes and history

The method of smoothing by convolution with a function of small support appears in the work of Friedrichs on differential operators and of Sobolev on generalized functions, and the word "mollifier" comes from Friedrichs. In Mathlib the convolution takes a bilinear map, so that one theorem covers the products of functions, the scalar action on vectors and the application of operators.

### Reference

<?reference?>
