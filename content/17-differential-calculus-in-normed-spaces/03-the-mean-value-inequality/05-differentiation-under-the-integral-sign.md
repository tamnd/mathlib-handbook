---
title: Differentiation under the integral sign
kind: theory
modules:
  - Mathlib.Analysis.Calculus.ParametricIntegral
  - Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
explains:
  E3: [hasFDerivAt_integral_of_dominated_of_fderiv_le]
  E2: [hasDerivAt_integral_of_dominated_loc_of_deriv_le, hasDerivAt_integral_of_dominated_loc_of_lip, hasFDerivAt_integral_of_continuousOn_fderiv, ContDiffOn.parametric_integral, integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable, integral_bilinear_fderiv_right_eq_neg_left_of_integrable, integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable]
  E1: auto
lower:
  hasDerivAt_integral_of_dominated_loc_of_deriv_le: "the case of one variable of hasFDerivAt_integral_of_dominated_of_fderiv_le"
  hasDerivAt_integral_of_dominated_loc_of_lip: "the case of one variable of hasFDerivAt_integral_of_dominated_loc_of_lip"
  hasFDerivAt_integral_of_continuousOn_fderiv: "a corollary of hasFDerivAt_integral_of_dominated_of_fderiv_le with a constant bound from compactness"
  ContDiffOn.parametric_integral: "the iteration of hasFDerivAt_integral_of_continuousOn_fderiv by induction on the order"
  integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable: "the form with line derivatives of integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable, from Fubini and the formula on the line"
  integral_bilinear_fderiv_right_eq_neg_left_of_integrable: "integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable written with fderiv"
  integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable: "the case of the scalar action of integral_bilinear_fderiv_right_eq_neg_left_of_integrable"
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable: "the case of the multiplication of integral_bilinear_fderiv_right_eq_neg_left_of_integrable"
families: []
requires: [V17.C01, V17.C02, V18]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Differentiation under the integral sign

### Overview

Many functions of analysis are integrals with a parameter: the Laplace transform $\int_0^\infty e^{-xt} f(t)\,dt$, the Fourier transform, the Gamma function. A rule to differentiate them is
$$\frac{d}{dx} \int F(x, a) \, d\mu(a) = \int \partial_x F(x, a) \, d\mu(a).$$
The rule is not always true. A limit and an integral do not always commute, and the derivative is a limit. This section proves the rule under the standard hypothesis: near the point, the partial derivatives have one integrable bound. The tools are the mean value inequality of Section 1 and the dominated convergence theorem of Volume 18, Chapter 5.

Section 3 lists the forms of the rule in the library. This section proves the main form in full and derives the others: the case of one variable, the case of continuous partial derivatives on a compact set, and the smoothness of integrals with a parameter. The section ends with integration by parts in a finite-dimensional space, the other tool for integrals of derivatives.

Throughout, $\mathbb{K}$ is $\mathbb{R}$ or $\mathbb{C}$, $H$ is a normed space over $\mathbb{K}$, $E$ is a Banach space over $\mathbb{K}$, and $(\alpha, \mu)$ is a measure space. For $F : H \times \alpha \to E$ write
$$I(x) = \int F(x, a) \, d\mu(a)$$
where the integral exists. The space $L(H, E)$ of continuous linear maps is a Banach space with the operator norm, so a function $\alpha \to L(H, E)$ has a Bochner integral.

### Definitions

The section uses the integral of Volume 18 and the derivative of Chapter 1. It needs one convention.

**Definition (Hypotheses outside one null set).** A statement "for almost every $a$, for all $x \in s$, $P(x, a)$" means: there is one null set $N$ such that $P(x, a)$ holds for all $a \notin N$ and all $x \in s$. The null set does not depend on $x$.

The convention is important. For each $x$ separately, a statement can hold outside a null set $N_x$. The union of the sets $N_x$ over uncountably many $x$ need not be a null set. The proofs below use one fixed $a$ and many $x$, so they need the stronger form.

### Theorems and proofs

#### The rule of Leibniz

The proof starts with a lemma that asks only a Lipschitz condition in $x$. The theorem then follows from the mean value inequality.

**Lemma (Integrals with a Lipschitz parameter).** Let $x_0 \in H$ and let $s$ be a neighbourhood of $x_0$. Let $F : H \times \alpha \to E$, $F' : \alpha \to L(H, E)$ and $b : \alpha \to \mathbb{R}$ satisfy:

1. for $x$ near $x_0$, the function $F(x, \cdot)$ is a.e. strongly measurable, and $F(x_0, \cdot)$ is integrable;
2. $F'$ is a.e. strongly measurable, and $b$ is integrable;
3. for almost every $a$, for all $x, y \in s$, $\|F(x, a) - F(y, a)\| \le |b(a)| \, \|x - y\|$;
4. for almost every $a$, the map $F(\cdot, a)$ has the derivative $F'(a)$ at $x_0$.

Then $F'$ is integrable, and $I$ has the derivative $\int F'(a) \, d\mu(a)$ at $x_0$.

*Proof.* Let $N$ be a null set outside which conditions 3 and 4 hold.

Step 1: integrability. For $a \notin N$ and $x \in s$, condition 3 gives $\|F(x, a)\| \le \|F(x_0, a)\| + |b(a)| \, \|x - x_0\|$. The right side is integrable in $a$. So for $x \in s$ near $x_0$, the function $F(x, \cdot)$ is a.e. strongly measurable and bounded by an integrable function, and it is integrable. For $a \notin N$ the map $F(\cdot, a)$ is $|b(a)|$-Lipschitz on the neighbourhood $s$ and differentiable at $x_0$. By the Lipschitz bound on the derivative of Section 1, $\|F'(a)\| \le |b(a)|$. So $F'$ is integrable. Let $L = \int F'(a) \, d\mu(a) \in L(H, E)$.

Step 2: evaluation. For $h \in H$, evaluation at $h$ is a continuous linear map $L(H, E) \to E$. A continuous linear map commutes with the Bochner integral (Volume 18, Chapter 5). So $L h = \int F'(a) h \, d\mu(a)$.

Step 3: the difference quotient. For $x \in s$ near $x_0$ with $x \ne x_0$ let
$$g_x(a) = \frac{F(x, a) - F(x_0, a) - F'(a)(x - x_0)}{\|x - x_0\|}.$$
By Steps 1 and 2 and the linearity of the integral,
$$\frac{I(x) - I(x_0) - L(x - x_0)}{\|x - x_0\|} = \int g_x(a) \, d\mu(a).$$
For $a \notin N$, condition 3 and the bound of Step 1 give $\|g_x(a)\| \le |b(a)| + \|F'(a)\| \le 2|b(a)|$. Condition 4 gives $g_x(a) \to 0$ as $x \to x_0$.

Step 4: dominated convergence. Let $(x_n)$ be a sequence in $s$ with $x_n \to x_0$ and $x_n \ne x_0$. The functions $g_{x_n}$ tend to $0$ outside $N$, and they have the integrable bound $2|b|$. By the dominated convergence theorem, $\int g_{x_n} \, d\mu \to 0$. In a metric space a function has a limit at a point when it has this limit along every sequence (Volume 13). So $\int g_x \, d\mu \to 0$ as $x \to x_0$. By Step 3 this is the claim. $\square$

Step 3 is where the convention on null sets matters. The bound $\|g_x(a)\| \le 2|b(a)|$ must hold outside one null set for all $x$ at the same time, because Step 4 takes a sequence of values of $x$.

**Theorem (Differentiation under the integral sign).** Let $x_0 \in H$ and let $s$ be a neighbourhood of $x_0$. Let $F : H \times \alpha \to E$, $F' : H \times \alpha \to L(H, E)$ and $b : \alpha \to \mathbb{R}$ satisfy:

1. for $x$ near $x_0$, the function $F(x, \cdot)$ is a.e. strongly measurable, and $F(x_0, \cdot)$ is integrable;
2. $F'(x_0, \cdot)$ is a.e. strongly measurable;
3. $b$ is integrable, and for almost every $a$, for all $x \in s$, $\|F'(x, a)\| \le b(a)$;
4. for almost every $a$, for all $x \in s$, the map $F(\cdot, a)$ has the derivative $F'(x, a)$ at $x$.

Then $I$ has the derivative $\int F'(x_0, a) \, d\mu(a)$ at $x_0$.

::: mathlib
`hasFDerivAt_integral_of_dominated_of_fderiv_le` · `Mathlib.Analysis.Calculus.ParametricIntegral`

The theorem, with `s ∈ 𝓝 x₀` and the hypotheses `∀ᵐ a ∂μ, ∀ x ∈ s, ‖F' x a‖ ≤ bound a` and `∀ᵐ a ∂μ, ∀ x ∈ s, HasFDerivAt (F · a) (F' x a) x`, in the form of the convention. The field is `RCLike 𝕜`. Mathlib does not ask `CompleteSpace E`: in an incomplete space every Bochner integral is $0$, and the claim is trivial.

<?decl hasFDerivAt_integral_of_dominated_of_fderiv_le?>
:::

*Proof.* Choose $\varepsilon > 0$ with $B = B(x_0, \varepsilon) \subseteq s$. Let $N$ be a null set outside which conditions 3 and 4 hold. Fix $a \notin N$. The map $F(\cdot, a)$ has a derivative of norm at most $b(a)$ at each point of $B$. A $\mathbb{C}$-linear map is $\mathbb{R}$-linear with the same norm, so this holds over $\mathbb{R}$ too. The ball $B$ is convex, so the mean value inequality of Section 1 gives $\|F(x, a) - F(y, a)\| \le b(a) \|x - y\|$ for $x, y \in B$. Also $b(a) \ge 0$, so $b(a) = |b(a)|$. The map $F(\cdot, a)$ has the derivative $F'(x_0, a)$ at $x_0$. So the lemma applies to the neighbourhood $B$ and to $F'(x_0, \cdot)$, and it gives the claim. $\square$

The lemma also proves that $F'(x_0, \cdot)$ is integrable. So both sides of the rule exist.

In one variable a derivative is a vector, not a linear map. The derivative $c \in E$ corresponds to the linear map $t \mapsto t c$ of $\mathbb{K}$ to $E$, which has the norm $\|c\|$. This gives two corollaries.

**Corollary (The rule in one variable).** Let $F : \mathbb{K} \times \alpha \to E$ and $F' : \mathbb{K} \times \alpha \to E$ satisfy conditions 1 to 4 of the theorem, with $\partial_x F(x, a) = F'(x, a)$ in condition 4. Then $F'(x_0, \cdot)$ is integrable, and $I'(x_0) = \int F'(x_0, a) \, d\mu(a)$.

*Proof.* Apply the theorem to the linear maps $t \mapsto t F'(x, a)$. Their norms are $\|F'(x, a)\|$, so condition 3 holds. Step 1 of the lemma gives the integrability. $\square$

**Corollary (The Lipschitz rule in one variable).** Let $F : \mathbb{K} \times \alpha \to E$ and $F' : \alpha \to E$ satisfy conditions 1 to 4 of the lemma, with $\partial_x F(x_0, a) = F'(a)$ in condition 4. Then $F'$ is integrable, and $I'(x_0) = \int F'(a) \, d\mu(a)$.

*Proof.* Apply the lemma to the linear maps $t \mapsto t F'(a)$. $\square$

::: mathlib
`hasDerivAt_integral_of_dominated_loc_of_deriv_le` · `Mathlib.Analysis.Calculus.ParametricIntegral`

The first corollary, with `HasDerivAt` and the conclusion `Integrable (F' x₀) μ ∧ HasDerivAt (fun n ↦ ∫ a, F n a ∂μ) (∫ a, F' x₀ a ∂μ) x₀`. The second corollary is `hasDerivAt_integral_of_dominated_loc_of_lip`, with `LipschitzOnWith (Real.nnabs (bound a))`. The lemma in several variables is `hasFDerivAt_integral_of_dominated_loc_of_lip` of Section 3.

<?decl hasDerivAt_integral_of_dominated_loc_of_deriv_le?>
<?decl hasDerivAt_integral_of_dominated_loc_of_lip?>
:::

#### Continuous partial derivatives on a compact set

The integrable bound is easy to find when the parameter runs over a compact set. Then a continuous partial derivative is bounded near $x_0$, and a constant is integrable on a set of finite measure.

**Proposition (Compact domain of integration).** Let $\alpha$ be a topological space whose open sets are measurable. Let $u$ be a neighbourhood of $x_0$ in $H$, let $k \subseteq \alpha$ be compact, and let $s \subseteq k$ be measurable with $\mu(s) < \infty$. Let $F$ be continuous on $u \times k$. Assume that $F(\cdot, a)$ is differentiable on $u$ for each $a \in k$, and that $(x, a) \mapsto D_x F(x, a)$ is continuous on $u \times k$. Then
$$D\Big(x \mapsto \int_s F(x, a) \, d\mu(a)\Big)(x_0) = \int_s D_x F(x_0, a) \, d\mu(a).$$

*Proof.* For each $a \in k$, continuity at $(x_0, a)$ gives a ball $U_a$ around $x_0$ and an open $V_a \ni a$ with $\|D_x F(x, c)\| \le \|D_x F(x_0, a)\| + 1$ on $(U_a \times V_a) \cap (u \times k)$. Finitely many $V_a$ cover $k$. The smallest of their balls is a ball $B \subseteq u$ around $x_0$, and on $B \times k$ the norm of $D_x F$ has a bound $C$. On the interior of $u$ the map $F(\cdot, a)$ has the derivative $D_x F(x, a)$ at each point. A function that is continuous on the compact set $k$ is a.e. strongly measurable for $\mu$ restricted to $s$, and it is bounded on $s$. Apply the theorem to $\mu$ restricted to $s$, to a ball inside $B$ and the interior of $u$, and to the constant bound $C$, which is integrable because $\mu(s) < \infty$. $\square$

**Proposition (Integrals with a smooth parameter).** Let $H'$ be a normed space over $\mathbb{K}$ with a measure $\mu$ whose open sets are measurable. Let $u \subseteq H$ be open, $k \subseteq H'$ compact and $s_0 \subseteq k$ with $\mu(s_0) < \infty$. If $f : H \times H' \to E$ is of class $C^n$ on $u \times k$, then $x \mapsto \int_{s_0} f(x, a) \, d\mu(a)$ is of class $C^n$ on $u$, for each $n$ including $n = \infty$.

*Proof idea.* For finite $n$ the proof is an induction on $n$, with the class $C^n$ of Chapter 4. The case $n = 0$ is continuity, by the bound of the last proof and dominated convergence. For the step, the last proposition gives the derivative $\int_{s_0} D_x f(x, a) \, d\mu(a)$ at each $x \in u$, and $D_x f$ is of class $C^{n - 1}$ on $u \times k$. The case $n = \infty$ is the case of all finite $n$. $\square$

The library around these two propositions:

- `hasFDerivAt_integral_of_continuousOn_fderiv`: the first proposition, with the continuity of $F$ on `u ×ˢ k` as a function of two variables, `∀ a ∈ k, DifferentiableOn 𝕜 (fun x ↦ F x a) u` and the continuity of `fun x ↦ fderiv 𝕜 (fun y ↦ F y x.2) x.1`.
- `ContDiffOn.parametric_integral`: the second proposition, from `IsOpen u`, `IsCompact k`, `s₀ ⊆ k`, the smoothness of $f$ on `u ×ˢ k` as a function of two variables and `μ s₀ ≠ ⊤`.

#### Integration by parts

On $\mathbb{R}$ the formula $\int f g' = -\int f' g$ holds without a boundary term when $f g$, $f' g$ and $f g'$ are integrable. Indeed $(fg)' = f'g + fg'$ is integrable, so $fg$ has limits at $\pm\infty$ by the fundamental theorem of calculus of Volume 18, Chapter 8. These limits are $0$, because $fg$ is integrable. The library extends the formula to a direction $v$ in a finite-dimensional space.

**Proposition (Integration by parts along a direction).** Let $E$ be a finite-dimensional real space with an additive Haar measure $\mu$. Let $F$, $G$ and $W$ be real normed spaces, let $B : F \times G \to W$ be continuous bilinear, and let $v \in E$. Let $f : E \to F$ and $g : E \to G$. Assume that $f$ has the line derivative $f'(x)$ in the direction $v$ at each point of the closed support of $g$, and that $g$ has the line derivative $g'(x)$ at each point of the closed support of $f$. If $B(f', g)$, $B(f, g')$ and $B(f, g)$ are integrable, then
$$\int B\big(f(x), g'(x)\big) \, d\mu(x) = -\int B\big(f'(x), g(x)\big) \, d\mu(x).$$

*Proof idea.* For $v = 0$ both sides are $0$. For $v \ne 0$ choose a linear isomorphism $E \cong E' \times \mathbb{R}$ that maps $v$ to $(0, 1)$. The image of $\mu$ is a multiple of a product of Haar measures, by the uniqueness of Haar measure in Volume 18, Chapter 3. By the theorem of Fubini of Volume 18, Chapter 6, each side is an integral over $E'$ of an integral over a line $t \mapsto y + tv$. On almost every line the formula on $\mathbb{R}$ applies. Outside the closed supports both sides of the formula vanish near the point, so the hypotheses on the supports suffice. $\square$

The form with the Fréchet derivative, `integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable`, is in Section 3. It is the case $f'(x) = Df(x)v$ of the proposition.

- `integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable`: the proposition, with `HasLineDerivAt ℝ f (f' x) x v` on `tsupport g`.
- `integral_bilinear_fderiv_right_eq_neg_left_of_integrable`: the case with `fderiv ℝ f x v`, under `DifferentiableAt ℝ f x` on `tsupport g`.
- `integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable`: the case of the scalar action of a normed $\mathbb{R}$-algebra $𝕜$ on $G$, as $\int f \cdot D g(x) v = -\int D f(x) v \cdot g$.
- `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`: the case of the multiplication of $𝕜$, for $f, g : E \to 𝕜$.

### Examples

**Example (The moments of the exponential).** Let $\mu$ be Lebesgue measure on $(0, \infty)$ and $I(x) = \int_0^\infty e^{-xt} \, dt = 1/x$ for $x > 0$. Fix $x_0 > 0$ and let $s = (x_0/2, \infty)$. The partial derivative is $\partial_x e^{-xt} = -t e^{-xt}$. For $x \in s$ and $t > 0$, $|{-t e^{-xt}}| \le b(t) = t e^{-x_0 t/2}$, and $b$ is integrable with $\int_0^\infty b = 4/x_0^2$. The functions are continuous, so they are measurable. The corollary in one variable gives
$$-\frac{1}{x_0^2} = I'(x_0) = -\int_0^\infty t e^{-x_0 t} \, dt.$$
The same argument with the bound $t^{n+1} e^{-x_0 t/2}$ applies to $\int_0^\infty t^n e^{-xt} \, dt$. By induction on $n$, $\int_0^\infty t^n e^{-xt} \, dt = n!/x^{n+1}$. For $x = 1$ this gives $\int_0^\infty t^n e^{-t} \, dt = n!$.

**Example (The Fourier transform of the Gaussian).** Let $I(\xi) = \int_{\mathbb{R}} e^{-t^2} \cos(\xi t) \, dt$. The partial derivative is $-t e^{-t^2} \sin(\xi t)$, with the bound $b(t) = |t| e^{-t^2}$ for all $\xi$, and $b$ is integrable. So
$$I'(\xi) = \int_{\mathbb{R}} f'(t) \sin(\xi t) \, dt, \qquad f(t) = \tfrac12 e^{-t^2}.$$
The functions $f \sin(\xi \cdot)$, $f' \sin(\xi \cdot)$ and $f \cdot \xi\cos(\xi \cdot)$ are integrable. Integration by parts on $\mathbb{R}$ gives $I'(\xi) = -\int f(t) \, \xi \cos(\xi t) \, dt = -\frac{\xi}{2} I(\xi)$. So the derivative of $I(\xi) e^{\xi^2/4}$ is $0$, and $I(\xi) = I(0) e^{-\xi^2/4} = \sqrt{\pi} \, e^{-\xi^2/4}$, with the Gaussian integral $I(0) = \sqrt{\pi}$ of Volume 18, Chapter 6.

**Counterexample (Without a dominating function).** Let $\mu$ be Lebesgue measure on $(0, \infty)$ and $F(x, t) = x^3 e^{-x^2 t}$. For $x \ne 0$, $\int_0^\infty F(x, t) \, dt = x^3/x^2 = x$, and for $x = 0$ the integral is $0$. So $I(x) = x$ and $I'(0) = 1$. For each $t$, $\partial_x F(0, t) = \lim_{x \to 0} x^2 e^{-x^2 t} = 0$, so $\int \partial_x F(0, t) \, dt = 0 \ne 1$. The rule fails. The theorem does not apply: $\partial_x F(x, t) = (3x^2 - 2x^4 t) e^{-x^2 t}$, and for $x^2 = 1/t$ its value is $1/(e t)$. So each bound $b$ on a neighbourhood of $0$ satisfies $b(t) \ge 1/(et)$ for large $t$, and $b$ is not integrable.

### The library around it

`Mathlib.Analysis.Calculus.ParametricIntegral` proves all the forms of this section in the order of the section: first `hasFDerivAt_integral_of_dominated_loc_of_lip'` with the bound $\|F(x, a) - F(x_0, a)\| \le b(a)\|x - x_0\|$ only at $x_0$, then the Lipschitz lemma, then the theorem. The forms for $\int_a^b$ and for circle integrals are in Section 3, for example `intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le`. A user often proves the measurability hypotheses from continuity, with `Continuous.aestronglyMeasurable`.

Common errors of a learner:

- Giving the bound $\|F'(x_0, a)\| \le b(a)$ only at $x_0$. The theorem needs it for all $x \in s$.
- Writing the a.e. condition as `∀ x ∈ s, ∀ᵐ a ∂μ, ...`. This is the weaker form with one null set for each $x$, and it does not give the hypothesis.
- Forgetting that $F'$ in `hasFDerivAt_integral_of_dominated_of_fderiv_le` takes values in `H →L[𝕜] E`. In one variable, use `hasDerivAt_integral_of_dominated_loc_of_deriv_le`.

### Exercises

1. (A) Compute $\int_0^\infty t^2 e^{-xt} \, dt$ for $x > 0$ by two applications of the corollary in one variable. Give the bound $b$ and the set $s$ for each step.
2. (A) Prove that $x \mapsto \int_0^1 \sin(x t^2) \, dt$ is differentiable on $\mathbb{R}$ with the proposition on a compact domain, and compute its derivative.
3. (B) For $x > -1$ let $I(x) = \int_0^1 \frac{t^x - 1}{\log t} \, dt$. Show that $I'(x) = \frac{1}{x + 1}$ and conclude that $I(x) = \log(1 + x)$.
4. (B) In the counterexample, show that $\int_0^\infty \sup_{0 < |x| < \delta} |\partial_x F(x, t)| \, dt = \infty$ for each $\delta > 0$.
5. (B) Let $f, g : \mathbb{R}^n \to \mathbb{R}$ be of class $C^1$, and let $g$ have compact support. Prove $\int f \, \partial_i g = -\int \partial_i f \, g$ from the proposition on integration by parts. Check each hypothesis.
6. (C) Let $f : \mathbb{R} \to \mathbb{C}$ be measurable with $\int (1 + |t|) |f(t)| \, dt < \infty$, and let $\Phi(\xi) = \int f(t) e^{-2\pi i \xi t} \, dt$. Prove with the theorem of this section that $\Phi$ is differentiable, with the derivative $\int (-2\pi i t) f(t) e^{-2\pi i \xi t} \, dt$.

### Notes and history

The rule is the rule of Leibniz, or differentiation under the integral sign. The form with a dominating function is the one in the textbooks of measure theory, such as the books of Folland and of Rudin. The proof through a Lipschitz lemma follows the Mathlib file. The counterexample with $x^3 e^{-x^2 t}$ is a standard one.

### Reference

<?reference?>
