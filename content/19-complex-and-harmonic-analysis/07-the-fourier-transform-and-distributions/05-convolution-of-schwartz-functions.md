---
title: Convolution of Schwartz functions
kind: theory
modules:
  - Mathlib.Analysis.Fourier.Convolution
explains:
  E3: [SchwartzMap.convolution]
  E2: [SchwartzMap.convolution_flip, SchwartzMap.convolution_continuous_left, SchwartzMap.fourier_convolution, SchwartzMap.convolution_apply, SchwartzMap.fourier_convolution_apply, Real.fourier_smul_convolution_eq]
  E1: auto
lower:
  SchwartzMap.fourier_convolution: "the convolution theorem Real.fourier_bilin_convolution_eq for SchwartzMap.convolution, immediate from its definition by the transform"
  SchwartzMap.convolution_apply: "the compatibility of SchwartzMap.convolution with the convolution integral MeasureTheory.convolution"
  Real.fourier_smul_convolution_eq: "the case of Real.fourier_bilin_convolution_eq where B is the scalar multiplication"
families: []
requires: [V16.C06, V18.C05, V18.C06, V18.C07]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Convolution of Schwartz functions

### Overview

Section 1 proved that the transform turns the convolution of two integrable functions into the product of their transforms. Section 2 proved that the Schwartz space is closed under products with functions of temperate growth, and that $\mathcal{F}$ maps it continuously onto itself. Together these facts give a second way to define the convolution of two Schwartz functions: transform both, multiply, and transform back. This section uses that definition, proves that the result is a Schwartz function that depends continuously on each factor, and proves that it agrees with the convolution integral.

As in the other sections, $V$ is a finite-dimensional real inner product space with its Lebesgue measure. The values lie in complex Banach spaces $E_1$, $E_2$, $E_3$, and $B : E_1 \times E_2 \to E_3$ is a continuous bilinear map. The convention is $\mathcal{F}f(\xi) = \int e^{-2\pi i\langle x, \xi\rangle}f(x)\,dx$.

### Definitions

**Definition (Bilinear convolution of functions).** For integrable $f : V \to E_1$ and $g : V \to E_2$, the *convolution* of $f$ and $g$ with respect to $B$ is
$$(f \star_B g)(x) = \int_V B\big(f(y), g(x - y)\big)\,dy,$$
at every $x$ where the integrand is integrable. For $E_1 = E_2 = E_3 = \mathbb{C}$ and $B(u, v) = uv$ it is the convolution $f * g$ of Section 1.

**Definition (Schwartz convolution).** For $f \in \mathcal{S}(V, E_1)$ and $g \in \mathcal{S}(V, E_2)$, the *Schwartz convolution* is
$$C_B(f, g) = \mathcal{F}^{-1}\Big(\xi \mapsto B\big(\mathcal{F}f(\xi), \mathcal{F}g(\xi)\big)\Big).$$

The definition makes sense: $\mathcal{F}f$ and $\mathcal{F}g$ are Schwartz functions (Section 2), so the product $\xi \mapsto B(\mathcal{F}f(\xi), \mathcal{F}g(\xi))$ is a Schwartz function by the theorem on products with functions of temperate growth (Section 2), since a Schwartz function has temperate growth. Then $\mathcal{F}^{-1}$ maps it back into the Schwartz space. The motivation is the convolution theorem of Section 1: $C_B(f, g)$ is the only candidate for $f \star_B g$ whose transform is the product of the transforms. Its first properties: it is bilinear; $C_B(f, g) = C_{B'}(g, f)$ for the flipped map $B'(v, u) = B(u, v)$; and it is continuous in each variable (theorem below).

::: mathlib
`SchwartzMap.convolution` · `Mathlib.Analysis.Fourier.Convolution`

For `B : F₁ →L[𝕜] F₂ →L[𝕜] F₃`, `convolution B : 𝓢(E, F₁) →ₗ[𝕜] 𝓢(E, F₂) →L[𝕜] 𝓢(E, F₃)`. The value at `f` is the composition `fourierInvCLM 𝕜 𝓢(E, F₃) ∘L pairing B (𝓕 f) ∘L fourierCLM 𝕜 𝓢(E, F₂)`, exactly the definition above. The type says that the map is linear in `f` and continuous linear in `g`. The convolution of functions is `MeasureTheory.convolution`, with notation `f ⋆[B] g`.

<?decl SchwartzMap.convolution?>
<?decl MeasureTheory.convolution?>
:::

### Theorems and proofs

**Theorem (Continuity in each variable).** The map $(f, g) \mapsto C_B(f, g)$ is bilinear. For fixed $f$, the map $g \mapsto C_B(f, g)$ is a continuous linear map of $\mathcal{S}(V, E_2)$ into $\mathcal{S}(V, E_3)$, and for fixed $g$, the map $f \mapsto C_B(f, g)$ is a continuous linear map of $\mathcal{S}(V, E_1)$ into $\mathcal{S}(V, E_3)$.

*Proof.* Fix $f$. The map $g \mapsto C_B(f, g)$ is the composition of three maps. The first is $\mathcal{F} : \mathcal{S}(V, E_2) \to \mathcal{S}(V, E_2)$, a continuous linear map by Section 2. The second is $h \mapsto B(\mathcal{F}f(\cdot), h(\cdot))$, which is the product of the theorem of Section 2 with the bilinear map $(v, u) \mapsto B(u, v)$ and the function $\mathcal{F}f$ of temperate growth. It is a continuous linear map of $\mathcal{S}(V, E_2)$ into $\mathcal{S}(V, E_3)$. The third is $\mathcal{F}^{-1}$, a continuous linear map of $\mathcal{S}(V, E_3)$ by Section 2. A composition of continuous linear maps is continuous and linear.

For fixed $g$, the identity $B(\mathcal{F}f(\xi), \mathcal{F}g(\xi)) = B'(\mathcal{F}g(\xi), \mathcal{F}f(\xi))$ gives $C_B(f, g) = C_{B'}(g, f)$. The first part with $B'$ in place of $B$ gives the continuity in $f$. Linearity in $f$ follows from the linearity of $\mathcal{F}$, of $B$ in its first variable, and of $\mathcal{F}^{-1}$. $\square$

The theorem does not state that $C_B$ is continuous as a map of two variables at once. The Schwartz space is not a normed space, and for such spaces the continuity in each variable does not by itself give the joint continuity.

::: mathlib
`SchwartzMap.convolution_flip` · `Mathlib.Analysis.Fourier.Convolution`

`convolution B.flip g f = convolution B f g`, and this holds by definition. Continuity in the left variable is `SchwartzMap.convolution_continuous_left`, proved from the flip. The product step is `SchwartzMap.pairing`, with `pairing_apply_apply`.

<?decl SchwartzMap.convolution_flip?>
<?decl SchwartzMap.convolution_continuous_left?>
<?decl SchwartzMap.pairing_apply_apply?>
:::

**Theorem (Transform of the convolution).** For $f \in \mathcal{S}(V, E_1)$ and $g \in \mathcal{S}(V, E_2)$, $\mathcal{F}C_B(f, g)(\xi) = B(\mathcal{F}f(\xi), \mathcal{F}g(\xi))$ for every $\xi$.

*Proof.* Put $h(\xi) = B(\mathcal{F}f(\xi), \mathcal{F}g(\xi))$, a Schwartz function. By definition $C_B(f, g) = \mathcal{F}^{-1}h$. On the Schwartz space $\mathcal{F}\mathcal{F}^{-1} = \mathrm{id}$, by the inversion theorem of Section 3. So $\mathcal{F}C_B(f, g) = h$. $\square$

::: mathlib
`SchwartzMap.fourier_convolution` · `Mathlib.Analysis.Fourier.Convolution`

`𝓕 (convolution B f g) = pairing B (𝓕 f) (𝓕 g)`, an equality in `𝓢(E, F₃)`. It needs `CompleteSpace F₃` and uses the instance `SchwartzMap.instFourierInvPair`.

<?decl SchwartzMap.fourier_convolution?>
<?decl SchwartzMap.instFourierInvPair?>
:::

**Theorem (Agreement with the convolution integral).** For $f \in \mathcal{S}(V, E_1)$, $g \in \mathcal{S}(V, E_2)$ and every $x \in V$,
$$C_B(f, g)(x) = \int_V B\big(f(y), g(x - y)\big)\,dy.$$

*Proof.* Step 1: the integral. For each $x$, the integrand has norm at most $\|B\|\,\|f(y)\|\,p_{0,0}(g)$, which is integrable in $y$. So $u = f \star_B g$ is defined everywhere. It is continuous: if $x_j \to x$, then $g(x_j - y) \to g(x - y)$ for each $y$, with the same bound, and dominated convergence applies. By Tonelli and the invariance of the measure, $\int\!\!\int\|B\|\,\|f(y)\|\,\|g(x - y)\|\,dx\,dy = \|B\|\,\|f\|_1\|g\|_1$, so $u$ is integrable.

Step 2: its transform. The proof of the convolution theorem of Section 1 holds for a bilinear $B$ word for word: Fubini and the substitution $x = y + z$ give $\mathcal{F}u(\xi) = B(\mathcal{F}f(\xi), \mathcal{F}g(\xi))$.

Step 3: inversion. By Step 2 and the previous theorem, $\mathcal{F}u = \mathcal{F}C_B(f, g)$, a Schwartz function, so $\mathcal{F}u$ is integrable. The function $u$ is continuous and integrable by Step 1. The corollary on inversion for continuous functions of Section 3 gives $u = \mathcal{F}^{-1}\mathcal{F}u$. The function $C_B(f, g)$ is a Schwartz function, so the same corollary gives $C_B(f, g) = \mathcal{F}^{-1}\mathcal{F}C_B(f, g)$. The right sides are equal, so $u = C_B(f, g)$. $\square$

::: mathlib
`SchwartzMap.convolution_apply` · `Mathlib.Analysis.Fourier.Convolution`

For `B : F₁ →L[ℂ] F₂ →L[ℂ] F₃` with complete spaces, `convolution B f g x = (f ⋆[B] g) x`. Step 1 is `BddAbove.continuous_convolution_right_of_integrable` and `MeasureTheory.Integrable.integrable_convolution`. Step 2 is `Real.fourier_bilin_convolution_eq`, and its pointwise form for Schwartz functions is `SchwartzMap.fourier_convolution_apply`. Step 3 is `Continuous.fourierInv_fourier_eq`.

<?decl SchwartzMap.convolution_apply?>
<?decl SchwartzMap.fourier_convolution_apply?>
<?decl BddAbove.continuous_convolution_right_of_integrable?>
<?decl MeasureTheory.Integrable.integrable_convolution?>
:::

**Corollary (A scalar factor).** Let $f_1 : V \to \mathbb{C}$ and $f_2 : V \to E$ be integrable, with $E$ a complex Banach space. Then $\mathcal{F}(f_1 \star f_2)(\xi) = \mathcal{F}f_1(\xi)\,\mathcal{F}f_2(\xi)$ for every $\xi$, where $(f_1 \star f_2)(x) = \int f_1(y)f_2(x - y)\,dy$.

*Proof.* This is the convolution theorem of Section 1 for the bilinear map $B(c, v) = cv$ of $\mathbb{C} \times E$ into $E$. Step 2 of the last proof shows that the proof holds word for word for a bilinear $B$. $\square$

The corollary needs no Schwartz hypothesis. It is the form for a mollifier, as in the third example below.

### Examples

**Example (Two Gaussians).** Let $a, b > 0$ and $\gamma_a(x) = e^{-\pi a x^2}$ on $\mathbb{R}$, with $B$ the multiplication of $\mathbb{C}$. By Section 2, $\mathcal{F}\gamma_a(\xi) = a^{-1/2}e^{-\pi\xi^2/a}$. Put $c = \frac{ab}{a + b}$, so $\frac1c = \frac1a + \frac1b$. Then
$$\mathcal{F}\gamma_a(\xi)\,\mathcal{F}\gamma_b(\xi) = (ab)^{-1/2}e^{-\pi\xi^2/c} = (ab)^{-1/2}c^{1/2}\,\mathcal{F}\gamma_c(\xi) = (a + b)^{-1/2}\,\mathcal{F}\gamma_c(\xi).$$
So $C_B(\gamma_a, \gamma_b) = (a + b)^{-1/2}\gamma_c$. For $a = b = 1$ the integral confirms it: $\int e^{-\pi y^2}e^{-\pi(x - y)^2}\,dy = e^{-\pi x^2/2}\int e^{-2\pi(y - x/2)^2}\,dy = 2^{-1/2}e^{-\pi x^2/2}$.

**Example (The derivative of a convolution).** Let $f, g \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ and $B$ the multiplication. By Section 2, $\mathcal{F}(g')(\xi) = 2\pi i\xi\,\mathcal{F}g(\xi)$. So
$$\mathcal{F}\big(C_B(f, g)'\big)(\xi) = 2\pi i\xi\,\mathcal{F}f(\xi)\mathcal{F}g(\xi) = \mathcal{F}f(\xi)\,\mathcal{F}(g')(\xi) = \mathcal{F}C_B(f, g')(\xi).$$
The transform is injective on Schwartz space, so $(f * g)' = f * g'$, and in the same way $(f * g)' = f' * g$. For $f = g = \gamma_1$, the first example gives $(\gamma_1 * \gamma_1)'(x) = -\pi x\,2^{-1/2}e^{-\pi x^2/2}$.

**Example (A vector-valued convolution).** Let $E_1 = \mathbb{C}$, $E_2 = E_3 = E$ a complex Banach space, and $B(c, v) = cv$. For a scalar Schwartz function $\rho \ge 0$ with $\int\rho = 1$ and $g \in \mathcal{S}(\mathbb{R}, E)$, the function $C_B(\rho, g)(x) = \int\rho(y)g(x - y)\,dy$ is an average of translates of $g$. Its transform is $\mathcal{F}\rho\cdot\mathcal{F}g$, and $\mathcal{F}\rho(0) = 1$.

### The library around it

The module `Mathlib.Analysis.Fourier.Convolution` first proves the convolution theorem for integrable functions with a bilinear map: `Real.integrable_prod_sub` gives the integrability on the product, `Real.fourier_bilin_convolution_eq_integral` is the computation by Fubini, and `Real.fourier_bilin_convolution_eq` is the result of Section 1. The scalar forms are `Real.fourier_smul_convolution_eq` and `Real.fourier_mul_convolution_eq`. The Schwartz convolution is then defined by the transform, and `SchwartzMap.convolution_apply` links the two definitions at the end of the file. The order is the opposite of the one in many texts, where the integral is the definition and the Fourier formula is a theorem. The definition by the transform gives the Schwartz property and the continuity without any estimate of the integral.

Common errors of a learner:

- Expecting `SchwartzMap.convolution B` to be continuous on the product space. The type only gives continuity in `g`, and `convolution_continuous_left` gives it in `f`.
- Forgetting the bilinear map. For scalar functions it is `ContinuousLinearMap.mul ℂ ℂ` or `ContinuousLinearMap.lsmul ℂ ℂ`.

::: mathlib
`Real.fourier_smul_convolution_eq` · `Mathlib.Analysis.Fourier.Convolution`

This is the corollary on a scalar factor, with `B = ContinuousLinearMap.lsmul ℂ ℂ` and integrable `f₁` and `f₂`. The conclusion is `𝓕 (f₁ ⋆[lsmul ℂ ℂ] f₂) ξ = 𝓕 f₁ ξ • 𝓕 f₂ ξ`.

<?decl Real.fourier_smul_convolution_eq?>
<?decl Real.integrable_prod_sub?>
<?decl Real.fourier_bilin_convolution_eq_integral?>
:::

### Exercises

1. (A) Show that $C_B(f, g) = C_B(g, f)$ when $E_1 = E_2 = E_3 = \mathbb{C}$ and $B$ is the multiplication.
2. (A) Use the first example to compute $\gamma_1 * \gamma_1 * \gamma_1$.
3. (A) Show that $\int C_B(f, g) = B\big(\int f, \int g\big)$. Hint: evaluate the transform at $\xi = 0$.
4. (B) Show that the convolution of scalar Schwartz functions is associative, with the transform.
5. (B) Let $\rho_\varepsilon(x) = \varepsilon^{-1}\rho(x/\varepsilon)$ with $\rho$ as in the last example. Show that $\mathcal{F}(\rho_\varepsilon * g)(\xi) \to \mathcal{F}g(\xi)$ for every $\xi$ as $\varepsilon \to 0$.
6. (B) Show that no Schwartz function $u$ satisfies $u * f = f$ for every $f \in \mathcal{S}(\mathbb{R}, \mathbb{C})$.
7. (C) Show that the map $(f, g) \mapsto f * g$ of $\mathcal{S}(\mathbb{R}, \mathbb{C}) \times \mathcal{S}(\mathbb{R}, \mathbb{C})$ into $\mathcal{S}(\mathbb{R}, \mathbb{C})$ is continuous in both variables at once. Hint: bound $p_{k,n}(f * g)$ by a sum of products of seminorms of $f$ and of $g$, with $|x|^k \le 2^k(|y|^k + |x - y|^k)$.

### Notes and history

The definition of the convolution through the transform is the form in which the convolution theorem is used in the study of partial differential equations, where a Fourier multiplier acts as a convolution operator. The convolution of a distribution with a test function is defined in the same way in the theory of Laurent Schwartz.

### Reference

<?reference?>
