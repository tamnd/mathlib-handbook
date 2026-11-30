---
title: Curve integrals and torus integrals
kind: theory
modules:
  - Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
  - Mathlib.MeasureTheory.Integral.TorusIntegral
  - Mathlib.MeasureTheory.Integral.CircleIntegral
explains:
  E3: [curveIntegral]
  E2: [curveIntegral_add, curveIntegral_refl, curveIntegral_symm, torusIntegral_dim0, torusIntegral_dim1, torusIntegral_succ, circleIntegral.integral_sub_zpow_of_undef]
  E1: auto
lower:
  curveIntegral_add: "a linearity rule of curveIntegral in the form, with a proof by the linearity of the interval integral"
  curveIntegral_refl: "a rule for the constant path that follows at once from the definition"
  curveIntegral_symm: "a rule for the reversed path that follows from the substitution t to 1 - t"
  torusIntegral_dim0: "a rule for the degenerate dimension 0 that the induction on the dimension needs"
  torusIntegral_dim1: "the statement that the torus integral in dimension 1 is circleIntegral, a check of the definition"
  torusIntegral_succ: "the reduction of a torus integral to circle integrals by Fubini, a tool for the Cauchy formula on a polydisc"
  circleIntegral.integral_sub_zpow_of_undef: "a consequence of the convention that a function that is not integrable has integral 0"
families: []
requires: [V13, V15, V16, V18.C03, V18.C05, V18.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Curve integrals and torus integrals

### Overview

Section 4 of this chapter lists the circle integral, the torus integral and the curve integral of Mathlib. This section gives the definition of the curve integral in full, with its rules for the constant path, the reversed path and a sum of forms, and with the formula for an exact form. It then proves the rules that reduce a torus integral to circle integrals, and it treats the integral of a power $(z - w)^n$ on a circle that passes through the pole $w$.

All three integrals are interval integrals, or integrals on a box, after a change of parameter. The rules of this section come from three tools: the linearity of the integral, the substitution rule of Section 1, and the theorem of Fubini of Chapter 6. The convention of Chapter 5, that a function that is not integrable has integral $0$, gives the value in the degenerate cases.

### Definitions

A path from $a$ to $b$ in a normed space $E$ is a continuous map $\gamma : [0, 1] \to E$ with $\gamma(0) = a$ and $\gamma(1) = b$. Its extension $\bar\gamma : \mathbb{R} \to E$ is $\gamma(0)$ on $(-\infty, 0]$, $\gamma$ on $[0, 1]$ and $\gamma(1)$ on $[1, \infty)$. In Mathlib, a path is `Path a b`, and the extension is `Path.extend`. Three operations make new paths:

- the constant path at $a$, `Path.refl a`, with $\gamma(t) = a$ for all $t$;
- the reversed path, `Path.symm`, with $\gamma^{-}(t) = \gamma(1 - t)$, from $b$ to $a$;
- the concatenation of a path $\gamma_1$ from $a$ to $b$ and a path $\gamma_2$ from $b$ to $c$, `Path.trans`, which is $\gamma_1(2t)$ for $t \le 1/2$ and $\gamma_2(2t - 1)$ for $t \ge 1/2$.

Let $F$ be a second normed space. A 1-form on $E$ with values in $F$ is a function $\omega : E \to (E \to_L F)$. At each point $x$, the value $\omega(x)$ is a continuous linear map that takes a direction $u$ to $\omega(x)(u) \in F$. The field of scalars is $\mathbb{R}$ or $\mathbb{C}$.

**Definition (Curve integral).** Let $\gamma$ be a path from $a$ to $b$ in $E$, and let $\omega$ be a 1-form on $E$ with values in $F$. For $t \in \mathbb{R}$, let $\bar\gamma'(t)$ be the derivative of $\bar\gamma$ at $t$ within $[0, 1]$, and $0$ where this derivative does not exist. The path $\gamma$ is integrable for $\omega$ when the function
$$t \mapsto \omega(\bar\gamma(t))(\bar\gamma'(t))$$
is interval integrable between $0$ and $1$. The curve integral of $\omega$ along $\gamma$ is
$$\int_\gamma \omega = \int_0^1 \omega(\bar\gamma(t))(\bar\gamma'(t)) \, dt.$$

By the convention of Chapter 5, the curve integral is $0$ when $\gamma$ is not integrable for $\omega$. The derivative within $[0, 1]$ has a meaning also at the end points $0$ and $1$. At the other points of $[0, 1]$ it is the usual derivative of $\bar\gamma$, so the end points do not change the integral, and $\int_\gamma \omega = \int_0^1 \omega(\bar\gamma(t))(\bar\gamma'(t)) \, dt$ holds also with the derivative of $\bar\gamma$ on $\mathbb{R}$.

::: mathlib
`curveIntegral` · `Mathlib.MeasureTheory.Integral.CurveIntegral.Basic`

The integral `curveIntegral ω γ` has the notation `∫ᶜ x in γ, ω x`. The form is `ω : E → E →L[𝕜] F` with `𝕜` equal to `ℝ` or `ℂ`, and the path is `γ : Path a b`. The integrand is `curveIntegralFun ω γ`, and `CurveIntegrable ω γ` says that it is interval integrable on $[0, 1]$. The formula with the derivative on $\mathbb{R}$ is `curveIntegral_eq_intervalIntegral_deriv`.

<?decl curveIntegral?>
:::

The definition uses the parameter of the path. Another path with the same image, run at a different speed, can give the same value: this is the substitution rule. A path that runs at speed $2$ on half of the interval, as in a concatenation, gives the same integral as the path at speed $1$. That is the proof of the rule for concatenation in Section 4.

### Theorems and proofs

The first rules are linear rules in the form.

**Proposition (Sum of forms).** Let $\omega_1$ and $\omega_2$ be 1-forms, and let the path $\gamma$ be integrable for $\omega_1$ and for $\omega_2$. Then
$$\int_\gamma (\omega_1 + \omega_2) = \int_\gamma \omega_1 + \int_\gamma \omega_2.$$

*Proof.* At each $t$, the value of $\omega_1(\bar\gamma(t)) + \omega_2(\bar\gamma(t))$ at the vector $\bar\gamma'(t)$ is the sum of the two values. So the integrand for $\omega_1 + \omega_2$ is the sum of the two integrands. Both are interval integrable on $[0, 1]$, and the interval integral is additive for integrable functions. $\square$

The hypothesis of integrability is necessary. Let $\gamma$ be not integrable for $\omega_1$, and integrable for $\omega_2$ with $\int_\gamma \omega_2 \ne 0$. Then $\gamma$ is not integrable for $\omega_1 + \omega_2$, since otherwise it would be integrable for the difference $\omega_1$. So the left side is $0$ by the convention, and the right side is $0 + \int_\gamma \omega_2 \ne 0$. Mathlib states the rule with both hypotheses, and the rules for the difference and the negative, `curveIntegral_sub` and `curveIntegral_neg`, in the same way. The rule for a scalar multiple, `curveIntegral_smul`, needs no hypothesis.

**Proposition (Constant path).** For every 1-form $\omega$ and every $a \in E$, the integral along the constant path at $a$ is $0$.

*Proof.* The extension of the constant path is the constant function $a$ on $\mathbb{R}$. Its derivative within $[0, 1]$ is $0$ at each point. The value of a linear map at $0$ is $0$, so the integrand is $0$, and its integral is $0$. $\square$

**Proposition (Reversed path).** For every 1-form $\omega$ and every path $\gamma$ from $a$ to $b$,
$$\int_{\gamma^-} \omega = -\int_\gamma \omega.$$
No hypothesis of integrability is necessary.

*Proof.* The extension of $\gamma^-$ is $t \mapsto \bar\gamma(1 - t)$ on all of $\mathbb{R}$, because the extension is constant outside $[0, 1]$ on both sides. The interval $[0, 1]$ is symmetric under $t \mapsto 1 - t$. So the chain rule gives the derivative $-\bar\gamma'(1 - t)$ within $[0, 1]$ at each $t$, and both derivatives fail to exist at the same points. The integrand of $\gamma^-$ is therefore $-g(1 - t)$, where $g$ is the integrand of $\gamma$. The map $t \mapsto 1 - t$ preserves Lebesgue measure and sends $[0, 1]$ to itself. So $-g(1 - t)$ is integrable on $[0, 1]$ exactly when $g$ is, and then
$$\int_0^1 -g(1 - t) \, dt = -\int_0^1 g(s) \, ds$$
by the substitution $s = 1 - t$ of Section 1. If $g$ is not integrable, both sides are $0$. $\square$

The rule for a concatenation is in Section 4. Together, the three rules on paths say that the curve integral is additive along paths and changes sign with the direction. The main use of the definition is the formula for an exact form.

**Proposition (Exact forms).** Let $f : E \to F$ be differentiable at each point of an open set $U$, with $f'(x) = \omega(x)$ for $x \in U$, and let $\omega$ be continuous on $U$. Let $\gamma$ be a path from $a$ to $b$ with image in $U$, such that $\bar\gamma$ has a derivative within $[0, 1]$ at each point of $[0, 1]$, and this derivative is continuous on $[0, 1]$. Then
$$\int_\gamma \omega = f(b) - f(a).$$

*Proof.* Put $h(t) = f(\bar\gamma(t))$ for $t \in [0, 1]$. By the chain rule of Volume 15, $h$ has the derivative $f'(\bar\gamma(t))(\bar\gamma'(t)) = \omega(\bar\gamma(t))(\bar\gamma'(t))$ within $[0, 1]$ at each $t$. This is the integrand of the curve integral. It is continuous on $[0, 1]$, because $\omega$ is continuous on $U$, $\bar\gamma$ and $\bar\gamma'$ are continuous on $[0, 1]$, and the evaluation $(L, u) \mapsto L(u)$ is continuous. So it is integrable on $[0, 1]$, and $h$ has it as a right derivative at each point of $(0, 1)$. The fundamental theorem of Section 5 gives
$$\int_0^1 \omega(\bar\gamma(t))(\bar\gamma'(t)) \, dt = h(1) - h(0) = f(b) - f(a). \qquad \square$$

So the integral of an exact form depends only on the end points. Section 4 states the lemma of Poincaré, which gives a primitive $f$ for a closed form on a convex open set.

The torus integral of Section 4 reduces to circle integrals. Write $\oint_{T(c, R)} f$ for the torus integral of $f$ over the torus of center $c \in \mathbb{C}^n$ and radii $R \in \mathbb{R}^n$, and write $c'$ and $R'$ for $c$ and $R$ without their first coordinate. The function $f$ is torus integrable when the integrand of the definition is integrable on the box $[0, 2\pi]^n$.

**Proposition (Dimension zero).** Let $E$ be a complete normed space over $\mathbb{C}$, and let $f : \mathbb{C}^0 \to E$. Then $\oint_{T(c, R)} f = f(c)$.

*Proof.* The space $\mathbb{R}^0$ has one point, and the box $[0, 2\pi]^0$ is this point. Lebesgue measure on $\mathbb{R}^0$ is the product of an empty family of measures, which gives mass $1$ to the point. The product $\prod_j i R_j e^{i\theta_j}$ is empty, so it is $1$, and the torus map takes the value $c$. So the torus integral is the integral of the constant $f(c)$ for a probability measure, which is $f(c)$. $\square$

The hypothesis that $E$ is complete is necessary for the proof as it stands. In a space that is not complete, the integral of Chapter 5 is $0$ by convention.

**Proposition (Dimension one).** For $f : \mathbb{C}^1 \to E$,
$$\oint_{T(c, R)} f = \oint_{C(c_0, R_0)} f(z) \, dz,$$
where $f(z)$ means the value of $f$ at the point with the one coordinate $z$.

*Proof.* The map $\theta \mapsto \theta_0$ from $\mathbb{R}^1$ to $\mathbb{R}$ preserves Lebesgue measure and sends the box $[0, 2\pi]^1$ to $[0, 2\pi]$. Under this map, the factor $i R_0 e^{i\theta_0}$ is the derivative of $\text{circleMap } c_0\, R_0$, and the torus map sends $\theta$ to the point with the coordinate $c_0 + R_0 e^{i\theta_0}$. So the integrand of the torus integral is the integrand of the circle integral. The integral on $[0, 2\pi]$ is the interval integral from $0$ to $2\pi$. $\square$

**Proposition (Reduction to circle integrals).** Let $f : \mathbb{C}^{n+1} \to E$ be torus integrable on $T(c, R)$. Then
$$\oint_{T(c, R)} f = \oint_{C(c_0, R_0)} \Big( \oint_{T(c', R')} f(x, y) \, dy \Big) dx,$$
where $(x, y)$ is the point of $\mathbb{C}^{n+1}$ with first coordinate $x$ and the other coordinates $y$.

*Proof.* The map $\theta \mapsto (\theta_0, \theta')$ from $\mathbb{R}^{n+1}$ to $\mathbb{R} \times \mathbb{R}^n$, where $\theta'$ omits the first coordinate, preserves Lebesgue measure, since Lebesgue measure on $\mathbb{R}^{n+1}$ is a product measure (Chapter 6, Section 1). It sends the box $[0, 2\pi]^{n+1}$ to $[0, 2\pi] \times [0, 2\pi]^n$. Under it, the torus map is $(x(\theta_0), \text{torusMap } c'\, R'\, \theta')$ with $x(\theta_0) = c_0 + R_0 e^{i\theta_0}$, and the factor of the integrand splits as $i R_0 e^{i\theta_0}$ times the factor of the torus $T(c', R')$. The integrand is integrable on the product box by hypothesis. The theorem of Fubini of Chapter 6, Section 2 writes the integral as an iterated integral, first in $\theta'$ and then in $\theta_0$. In the inner integral, the factor $i R_0 e^{i\theta_0}$ is a constant, and it comes out by linearity. What remains inside is the torus integral of $y \mapsto f(x(\theta_0), y)$ on $T(c', R')$. The outer integral is then the circle integral on $C(c_0, R_0)$. $\square$

By induction on $n$, these three rules turn a torus integral of an integrable function into $n$ circle integrals, one inside the other. Section 4 states the same reduction for any coordinate in place of the first one.

The last result treats a pole on the circle. Section 4 computes $\oint_{C(c, R)} (z - w)^n \, dz$ for $n \ne -1$, and for $n = -1$ with $w$ inside the disc.

**Proposition (A pole on the circle).** Let $n$ be a negative integer, and let $|w - c| = |R|$. Then
$$\oint_{C(c, R)} (z - w)^n \, dz = 0.$$

*Proof.* If $R = 0$, the derivative of $\text{circleMap } c\, 0$ is $0$, so the integrand is $0$. Let $R \ne 0$, and choose $\theta_0$ with $w = c + R e^{i\theta_0}$. For $z = c + R e^{i\theta}$,
$$|z - w| = |R| \, |e^{i\theta} - e^{i\theta_0}| = 2 |R| \, \Big|\sin \frac{\theta - \theta_0}{2}\Big| \le |R| \, |\theta - \theta_0|.$$
Since $n \le -1$, for $0 < |\theta - \theta_0| \le 1$ the integrand has the norm
$$|R| \, |z - w|^n \ge |R|^{n+1} |\theta - \theta_0|^n \ge |R|^{n+1} |\theta - \theta_0|^{-1}.$$
The function $|\theta - \theta_0|^{-1}$ is not integrable on any interval with end point $\theta_0$, on either side. A point of $[0, 2\pi]$ with the value $\theta_0$ modulo $2\pi$ exists, and the interval $[0, 2\pi]$ contains an interval on one side of it. So the integrand is not integrable on $[0, 2\pi]$, and the integral is $0$ by the convention of Chapter 5. $\square$

For $n = -1$, the principal value of the integral, which removes a small arc around $w$, is $\pi i$. Mathlib does not use principal values: the value is $0$, as for every function that is not integrable.

### Examples

**Example (Two halves of a circle).** On $E = F = \mathbb{C}$, let $\omega(z)(u) = u/z$ for $z \ne 0$ and $\omega(0) = 0$. Let $\gamma_+(t) = e^{i\pi t}$ and $\gamma_-(t) = e^{-i\pi t}$, two paths from $1$ to $-1$. For $\gamma_+$, the integrand is $\omega(e^{i\pi t})(i\pi e^{i\pi t}) = i\pi$, so $\int_{\gamma_+} \omega = i\pi$. For $\gamma_-$, the same computation gives $-i\pi$. The two paths have the same end points but different integrals, so $\omega$ has no primitive on $\mathbb{C} \setminus \{0\}$, by the proposition on exact forms. The concatenation of $\gamma_+$ and the reverse of $\gamma_-$ is a closed path around $0$ with the integral $i\pi - (-i\pi) = 2\pi i$.

**Example (A form on two segments).** On $E = \mathbb{R}^2$ and $F = \mathbb{R}$, let $\omega(x, y)(u, v) = x v - y u$. On the segment from $a$ to $b$, the integral is $\int_0^1 \omega(a + t(b - a))(b - a) \, dt$. From $(0, 0)$ to $(1, 1)$, the integrand is $t - t = 0$, and the integral is $0$. From $(1, 0)$ to $(0, 1)$, the point is $(1 - t, t)$ and the direction is $(-1, 1)$, so the integrand is $(1 - t) + t = 1$, and the integral is $1$.

**Counterexample (A path without a useful derivative).** Let $C$ be the Cantor function on $[0, 1]$, and let $\gamma = C$, a path from $0$ to $1$ in $\mathbb{R}$. Let $\omega(x)(u) = u$, the derivative of $f(x) = x$. The derivative of $\gamma$ is $0$ at almost every point, and the definition puts $0$ where it does not exist. So $\int_\gamma \omega = 0$, but $f(1) - f(0) = 1$. The proposition on exact forms needs a path with a continuous derivative, and the definition gives a useful value only for paths with an absolutely continuous parameter.

**Example (A torus integral).** Let $n = 2$, $c = 0$, $R = (1, 1)$ and $f(z_0, z_1) = z_0^{-1}$, continuous on the torus. By the reduction to circle integrals and dimension one,
$$\oint_{T(0, R)} f = \oint_{C(0, 1)} x^{-1} \Big( \oint_{C(0, 1)} 1 \, dy \Big) dx = 0,$$
because the integral of the power $(y - 0)^0$ on a circle is $0$. A torus integral is $(2\pi i)^n$ times a coefficient of a Laurent series, here the coefficient of $z_0^{-1} z_1^{-1}$, which is $0$ for this $f$.

### The library around it

The file `Mathlib.MeasureTheory.Integral.CurveIntegral.Basic` has the definition and the rules for paths and forms:

- `curveIntegral_add`: for `CurveIntegrable ω₁ γ` and `CurveIntegrable ω₂ γ`, the integral of `ω₁ + ω₂` along `γ` is the sum of the two integrals, the proposition on sums of forms.
- `curveIntegral_refl`: the integral along `Path.refl a` is `0` for every form, the proposition on the constant path.
- `curveIntegral_symm`: the integral along `γ.symm` is the negative of the integral along `γ`, with no hypothesis, the proposition on the reversed path.

The integral on a segment is `curveIntegral_segment`, and the rule for concatenation is `curveIntegral_trans` of Section 4.

The file `Mathlib.MeasureTheory.Integral.TorusIntegral` defines `torusMap c R` and the predicate `TorusIntegrable f c R`, and proves the rules of this section:

- `torusIntegral_dim0`: in a complete space, the torus integral over `Fin 0 → ℂ` is `f c`.
- `torusIntegral_dim1`: over `Fin 1 → ℂ`, the torus integral is the circle integral on `C(c 0, R 0)` of `f` at the point with the one coordinate `z`.
- `torusIntegral_succ`: for `TorusIntegrable f c R`, the torus integral is the circle integral on `C(c 0, R 0)` of the torus integral on `T(c ∘ Fin.succ, R ∘ Fin.succ)` of `f (Fin.cons x y)`.

The form `torusIntegral_succAbove` takes out the coordinate `i` in place of the first one. The file `Mathlib.MeasureTheory.Integral.CircleIntegral` has the last proposition:

- `circleIntegral.integral_sub_zpow_of_undef`: for `n < 0` and `w ∈ Metric.sphere c |R|`, the circle integral of `(z - w) ^ n` is `0`.

Common errors of a learner:

- Taking a vector field as the argument of `curveIntegral`. The argument is a form $E \to (E \to_L F)$, and a field $v$ on an inner product space gives the form $x \mapsto \langle v(x), \cdot \rangle$.
- Expecting $\int_\gamma \omega = f(b) - f(a)$ for every continuous path. The Cantor function above shows that the path must have a derivative that is integrable and determines the path.
- Reading `circleIntegral.integral_sub_zpow_of_undef` as a principal value. The value $0$ comes from the convention for functions that are not integrable.

### Exercises

1. (A) Compute the curve integral of $\omega(x, y)(u, v) = x v - y u$ along the path $t \mapsto (\cos 2\pi t, \sin 2\pi t)$ in $\mathbb{R}^2$.
2. (A) Use the propositions on the constant path and the reversed path to show that the integral along the concatenation of $\gamma$ and $\gamma^-$ is $0$, when $\gamma$ is integrable for $\omega$.
3. (B) Let $\omega$ be a constant form, $\omega(x) = L$ for all $x$. Show that $\int_\gamma \omega = L(b - a)$ for every path $\gamma$ from $a$ to $b$ with a continuous derivative, and find a path for which the equality fails.
4. (B) Show that the torus integral of $z_0^{-1} z_1^{-1}$ on $T(0, (1, 1))$ is $(2\pi i)^2$ with the reduction to circle integrals.
5. (B) Let $n = -2$ and $|w - c| = |R| > 0$. Give the bound of the proof of the proposition on a pole on the circle in this case, and show directly that the integrand is not integrable.
6. (C) Let $\gamma$ be a path with a continuous derivative, and let $\phi : [0, 1] \to [0, 1]$ be an increasing bijection with a continuous derivative. Show that the path $\gamma \circ \phi$ has the same curve integral as $\gamma$ for every continuous form.

### Notes and history

The curve integral is also called the line integral or the path integral. The definition of this section integrates along a parameter on $[0, 1]$, so it needs no theory of rectifiable curves. The price is the counterexample of the Cantor function: the value has a meaning only for paths with a regular parameter. Torus integrals are the tool for the Cauchy integral formula on a polydisc in several complex variables. The principal value that the last proposition does not use is the value of Cauchy for singular integrals.

### Reference

<?reference?>
