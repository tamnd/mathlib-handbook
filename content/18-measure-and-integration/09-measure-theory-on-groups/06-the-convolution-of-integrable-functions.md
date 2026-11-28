---
title: The convolution of integrable functions
kind: theory
modules:
  - Mathlib.Analysis.Convolution
explains:
  E3: [MeasureTheory.convolution]
  E1: auto
families: []
requires: [V13, V18.C03, V18.C04, V18.C05, V18.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The convolution of integrable functions

### Overview

Let $X$ and $Y$ be independent random variables with densities $f$ and $g$ on $\mathbb{R}$. The sum $X + Y$ has the density
$$(f * g)(x) = \int f(t) \, g(x - t) \, dt.$$
The value at $x$ adds the contributions of all ways to write $x = t + (x - t)$. This operation is the *convolution* of $f$ and $g$. It also appears as a moving average, as the solution operator of the heat equation, and as the product that the Fourier transform turns into a pointwise product.

The integral that defines $f * g$ need not converge at every point. This section proves the basic theorem for integrable functions: the integral converges at almost every point, the convolution is integrable, and its integral is the product of the integrals. The proof is an application of the theorems of Tonelli and Fubini of Chapter 6 together with the translation invariance of Lebesgue measure. Section 4 of this chapter describes the Mathlib API of convolution in full: the conditions for existence, the algebraic rules, regularity and approximate identities.

### Definitions

The section works on $\mathbb{R}^n$ with Lebesgue measure $\lambda$, and with real or complex functions. Lebesgue measure is invariant under each translation $x \mapsto x + a$ and under the reflection $x \mapsto -x$ (Chapter 3, Section 2). So $\int h(x - t) \, dx = \int h(x) \, dx$ and $\int h(x - t) \, dt = \int h(t) \, dt$ for each integrable or nonnegative measurable $h$ and each fixed $t$ or $x$.

**Definition (Convolution).** Let $f, g : \mathbb{R}^n \to \mathbb{C}$ be measurable. The *convolution* of $f$ and $g$ is the function
$$(f * g)(x) = \int_{\mathbb{R}^n} f(t) \, g(x - t) \, d\lambda(t),$$
at each $x$ where $t \mapsto f(t) g(x - t)$ is integrable. The convolution *exists at* $x$ when this holds.

The motivation is the density of a sum of independent variables in the overview, and the smoothing effect: if $g$ is an average over a small ball, then $f * g$ is a local average of $f$. The first properties follow from the definition.

1. *Bilinearity.* If $f_1 * g$ and $f_2 * g$ exist at $x$, then $(a f_1 + b f_2) * g$ exists at $x$ and equals $a (f_1 * g)(x) + b (f_2 * g)(x)$. The same holds in the second argument. This is the linearity of the integral.
2. *Translation.* Let $(\tau_a h)(x) = h(x - a)$. Then $(\tau_a f) * g = \tau_a (f * g) = f * (\tau_a g)$ where they exist. For the second equality, $(f * \tau_a g)(x) = \int f(t) g(x - a - t) \, dt = (f * g)(x - a)$. For the first, substitute $t = s + a$ and use the invariance of $\lambda$ under translation.
3. *Support.* If $f$ vanishes outside $A$ and $g$ vanishes outside $B$, then $f * g$ vanishes outside $A + B = \{a + b : a \in A, b \in B\}$. Indeed $f(t) g(x - t) \ne 0$ forces $t \in A$ and $x - t \in B$, so $x \in A + B$.
4. *Bounded factor.* If $f$ is integrable and $|g| \le M$, then the convolution exists at every $x$ and $|(f * g)(x)| \le M \int |f| \, d\lambda$.

::: mathlib
`MeasureTheory.convolution` · `Mathlib.Analysis.Convolution`

Mathlib defines `convolution f g L μ x` as `∫ t, L (f t) (g (x - t)) ∂μ` for any measure `μ` on a type with subtraction and any continuous bilinear map `L : E →L[𝕜] E' →L[𝕜] F`. For scalar functions, `L` is `ContinuousLinearMap.mul 𝕜 𝕜`, and `MeasureTheory.convolution_mul` gives the formula of the textbook. At a point where the integrand is not integrable, the Bochner integral gives the junk value $0$, so the function is total, and `MeasureTheory.ConvolutionExistsAt f g x L μ` records the integrability.

<?decl MeasureTheory.convolution?>
<?decl MeasureTheory.convolution_mul?>
:::

The bilinear map lets one definition cover the product of scalars, the action of a scalar function on a vector function, `ContinuousLinearMap.lsmul ℝ ℝ`, and the composition of operators. The rules above hold in this generality with $|L(u, v)| \le \|L\| |u| |v|$ in place of $|u v| = |u| |v|$.

### Theorems and proofs

The main theorem treats two integrable functions. The idea is to view $f(t) g(x - t)$ as one function of the pair $(t, x)$ on $\mathbb{R}^n \times \mathbb{R}^n$. Tonelli computes the integral of its absolute value as a product, so it is integrable on the product. Fubini then gives the three conclusions at once.

**Lemma (Measurability of the integrand).** Let $f, g$ be Borel measurable on $\mathbb{R}^n$. Then $H(t, x) = f(t) \, g(x - t)$ is measurable on $\mathbb{R}^n \times \mathbb{R}^n$.

*Proof.* The maps $(t, x) \mapsto t$ and $(t, x) \mapsto x - t$ are continuous, so they are Borel measurable. The Borel σ-algebra of $\mathbb{R}^n \times \mathbb{R}^n$ is the product of the Borel σ-algebras (Chapter 6, Section 1). So $(t, x) \mapsto f(t)$ and $(t, x) \mapsto g(x - t)$ are measurable, as compositions of measurable maps, and their product is measurable (Chapter 1). $\square$

**Theorem (Convolution of integrable functions).** Let $f, g : \mathbb{R}^n \to \mathbb{C}$ be integrable. Then:

1. for almost every $x$, the function $t \mapsto f(t) g(x - t)$ is integrable, so $f * g$ exists almost everywhere;
2. $f * g$ is integrable, and $\int |f * g| \, d\lambda \le \int |f| \, d\lambda \int |g| \, d\lambda$;
3. $\int (f * g) \, d\lambda = \int f \, d\lambda \int g \, d\lambda$.

*Proof.* Changing $f$ or $g$ on a null set does not change the hypotheses or the conclusions. For $g$: if $g = g'$ outside a null set $N$, then for fixed $x$ the functions $g(x - t)$ and $g'(x - t)$ differ only for $t \in x - N$, a null set by the invariance of $\lambda$ under reflection and translation. So the integrals $(f * g)(x)$ and $(f * g')(x)$ exist together and are equal. For $f$ the argument is direct. An integrable function agrees almost everywhere with a Borel function (Chapter 5). So assume that $f$ and $g$ are Borel measurable, and let $H(t, x) = f(t) g(x - t)$, which is measurable by the lemma.

*Step 1: $H$ is integrable on the product.* By the theorem of Tonelli (`MeasureTheory.lintegral_prod`, Chapter 6, Section 2), integrate $|H|$ first in $x$ and then in $t$:
$$\int \Big( \int |H(t, x)| \, d\lambda(x) \Big) d\lambda(t) = \int |f(t)| \Big( \int |g(x - t)| \, d\lambda(x) \Big) d\lambda(t).$$
For fixed $t$, the inner integral is $\int |g| \, d\lambda$ by translation invariance. So the double integral is $\int |f| \, d\lambda \cdot \int |g| \, d\lambda$, which is finite. Hence $H$ is integrable for $\lambda \otimes \lambda$.

*Step 2: the sections.* By the theorem of Fubini (`MeasureTheory.integral_prod`, Chapter 6, Section 2), applied with the roles of $t$ and $x$ exchanged, the section $t \mapsto H(t, x)$ is integrable for almost every $x$. This is part 1. At each such $x$, the integral of the section is $(f * g)(x)$. The theorem of Fubini also says that $x \mapsto \int H(t, x) \, d\lambda(t)$ is integrable. It agrees with $f * g$ almost everywhere, so $f * g$ is integrable.

*Step 3: the bound.* At each $x$ where $f * g$ exists, $|(f * g)(x)| \le \int |H(t, x)| \, d\lambda(t)$. Integrate in $x$ and use Tonelli in the other order:
$$\int |f * g| \, d\lambda \le \int \Big( \int |H(t, x)| \, d\lambda(t) \Big) d\lambda(x) = \int |f| \, d\lambda \int |g| \, d\lambda.$$
This is part 2.

*Step 4: the integral.* The theorem of Fubini allows both orders of integration for the integrable function $H$:
$$\int (f * g) \, d\lambda = \int \Big( \int H(t, x) \, d\lambda(t) \Big) d\lambda(x) = \int f(t) \Big( \int g(x - t) \, d\lambda(x) \Big) d\lambda(t).$$
The inner integral is $\int g \, d\lambda$ for each $t$, by translation invariance. So the right side is $\int f \, d\lambda \int g \, d\lambda$. This is part 3. $\square$

::: mathlib
`MeasureTheory.Integrable.integrable_convolution` · `Mathlib.Analysis.Convolution`

Mathlib proves the three parts on any additive group with an s-finite measure `μ` that satisfies `[μ.IsAddRightInvariant]`, together with `[MeasurableAdd₂ G]` and `[MeasurableNeg G]`. Part 1 is `MeasureTheory.Integrable.ae_convolution_exists` and part 3 is `MeasureTheory.integral_convolution`, which reads $\int (f * g) = L(\int f, \int g)$. In the general lemmas $f$ may be integrable for a second measure `ν`.

<?decl MeasureTheory.Integrable.integrable_convolution?>
<?decl MeasureTheory.Integrable.ae_convolution_exists?>
<?decl MeasureTheory.integral_convolution?>
:::

**Proposition (Commutativity).** Let $f, g$ be measurable on $\mathbb{R}^n$ and $x \in \mathbb{R}^n$. Then $f * g$ exists at $x$ if and only if $g * f$ exists at $x$, and then $(f * g)(x) = (g * f)(x)$.

*Proof.* The map $\sigma(t) = x - t$ is the reflection $t \mapsto -t$ followed by the translation by $x$. Both preserve $\lambda$, so $\sigma$ preserves $\lambda$, and $\sigma$ is its own inverse. For a measurable $h$, the function $h$ is integrable if and only if $h \circ \sigma$ is integrable, and then $\int h \circ \sigma \, d\lambda = \int h \, d\lambda$ (Chapter 4). Apply this to $h(t) = f(t) g(x - t)$. Then $h(\sigma(s)) = f(x - s) g(s) = g(s) f(x - s)$, which is the integrand of $(g * f)(x)$. $\square$

::: mathlib
`MeasureTheory.convolution_mul_swap` · `Mathlib.Analysis.Convolution`

For scalar functions on a commutative group with `[μ.IsAddLeftInvariant]` and `[μ.IsNegInvariant]`, it gives `convolution f g (mul 𝕜 𝕜) μ x = ∫ t, f (x - t) * g t ∂μ`. The form for a general bilinear map is `MeasureTheory.convolution_flip`, which exchanges $f$ and $g$ and flips the arguments of `L`.

<?decl MeasureTheory.convolution_mul_swap?>
<?decl MeasureTheory.convolution_flip?>
:::

### Examples

**Example (Two indicators give a triangle).** Let $f = g = \mathbf{1}_{[0, 1]}$ on $\mathbb{R}$. Then $f(t) g(x - t) = 1$ exactly when $0 \le t \le 1$ and $x - 1 \le t \le x$. So $(f * g)(x) = \lambda([0, 1] \cap [x - 1, x])$. For $0 \le x \le 1$ this is $\lambda([0, x]) = x$. For $1 \le x \le 2$ it is $\lambda([x - 1, 1]) = 2 - x$. Outside $[0, 2]$ it is $0$. So $f * g$ is the triangle function $\max(0, 1 - |x - 1|)$. Its integral is the area of a triangle with base $2$ and height $1$, which is $1 = \int f \int g$, as part 3 says. The support $[0, 2]$ is $[0, 1] + [0, 1]$. The convolution is continuous, although $f$ and $g$ are not: convolution smooths.

**Example (The sum of two exponential variables).** Let $f(t) = e^{-t}$ for $t \ge 0$ and $f(t) = 0$ for $t < 0$. This is the density of an exponential variable. For $x \ge 0$,
$$(f * f)(x) = \int_0^x e^{-t} e^{-(x - t)} \, dt = \int_0^x e^{-x} \, dt = x e^{-x},$$
and $(f * f)(x) = 0$ for $x < 0$, since the integrand vanishes. The integral of $x e^{-x}$ over $[0, \infty)$ is $1$, by an integration by parts. This agrees with $\int f \cdot \int f = 1$. So the sum of two independent exponential variables has the density $x e^{-x}$.

**Counterexample (The convolution can fail at a point).** Let $f(t) = |t|^{-1/2}$ for $0 < |t| \le 1$ and $f(t) = 0$ otherwise. Then $\int f \, d\lambda = 2 \int_0^1 t^{-1/2} \, dt = 4$, so $f$ is integrable. At $x = 0$, the integrand of $(f * f)(0)$ is $f(t) f(-t) = |t|^{-1}$ for $0 < |t| \le 1$, which is not integrable. So $f * f$ does not exist at $0$. The theorem gives existence only almost everywhere, and this example shows that this is the right statement. In Mathlib, the value of `MeasureTheory.convolution` at $0$ is the junk value $0$.

**Counterexample (Integrability is needed).** Let $f = g = 1$ on $\mathbb{R}$. Then $f(t) g(x - t) = 1$ for all $t$, and the convolution exists at no point. If only $g = 1$ and $f$ is integrable, then $f * g$ is the constant $\int f \, d\lambda$ by property 4 of the definition, and it is not integrable unless $\int f = 0$.

### The library around it

Section 4 of this chapter lists the conditions under which the convolution exists, the algebraic rules and the regularity results. The lemma `MeasureTheory.convolution_def` unfolds the definition. The predicate `MeasureTheory.ConvolutionExists f g L μ` says that the convolution exists at each point. The lemma `HasCompactSupport.continuous_convolution_right` gives the continuity of $f * g$ when $g$ is continuous with compact support. The lemma `MeasureTheory.support_convolution_subset` is property 3, and `MeasureTheory.convolution_assoc` is associativity. The convolution of two measures, `MeasureTheory.Measure.conv`, is a separate definition: it is the image of the product measure under addition, and the convolution of two densities is the density of the convolution of the measures.

Common errors of a learner:

- Forgetting the bilinear map. The convolution of two real functions is `convolution f g (ContinuousLinearMap.mul ℝ ℝ) μ`, not `convolution f g μ`.
- Using an equality of values at a point where the convolution does not exist. The junk value $0$ makes such equalities false in general. Prove `MeasureTheory.ConvolutionExistsAt` first, or work almost everywhere.
- Asking for the wrong invariance. The integrability lemmas need `IsAddRightInvariant`, and the lemmas that exchange $f$ and $g$ need `IsAddLeftInvariant` and `IsNegInvariant`. On a commutative group with a Haar measure, all of them hold.

### Exercises

1. (A) Compute $\mathbf{1}_{[0, 1]} * \mathbf{1}_{[0, 2]}$ on $\mathbb{R}$ and check that its integral is $2$.
2. (A) Prove property 4 of the definition: if $f$ is integrable and $|g| \le M$, then $|(f * g)(x)| \le M \int |f| \, d\lambda$ for each $x$.
3. (B) Let $f, g \ge 0$ be integrable. Show that $\int |f * g| \, d\lambda = \int f \, d\lambda \int g \, d\lambda$, so the bound of part 2 is an equality.
4. (B) Let $f_k(t) = t^{k - 1} e^{-t} / (k - 1)!$ for $t \ge 0$ and $f_k(t) = 0$ for $t < 0$. Show that $f_j * f_k = f_{j + k}$. Hint: the Beta integral $\int_0^1 s^{j - 1} (1 - s)^{k - 1} \, ds = \frac{(j - 1)! (k - 1)!}{(j + k - 1)!}$.
5. (B) Show that $f * g$ is uniformly continuous on $\mathbb{R}$ when $f$ is integrable and $g$ is bounded and uniformly continuous.
6. (B) Let $f$ be integrable on $\mathbb{R}$ and $g = \mathbf{1}_{[-1, 1]} / 2$. Show that $(f * g)(x) = \frac{1}{2} \int_{x - 1}^{x + 1} f \, d\lambda$, and that $f * g$ is continuous.
7. (C) Prove associativity for integrable $f, g, h$: $(f * g) * h = f * (g * h)$ almost everywhere. Hint: apply the theorem of Fubini on $\mathbb{R}^n \times \mathbb{R}^n$ to $(s, t) \mapsto f(s) g(t - s) h(x - t)$ for almost every $x$.

### Notes and history

The convolution of integrable functions and the bound of part 2 are in every text on real analysis. The bound is the case $p = q = r = 1$ of the inequality of Young, $\|f * g\|_r \le \|f\|_p \|g\|_q$ for $1 + 1/r = 1/p + 1/q$. The theorem holds on every locally compact group with a Haar measure, with the same proof, and this is the setting of harmonic analysis.

### Reference

<?reference?>
