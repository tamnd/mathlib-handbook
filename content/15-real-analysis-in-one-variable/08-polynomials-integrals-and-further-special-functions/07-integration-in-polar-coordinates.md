---
title: Integration in polar coordinates
kind: theory
modules:
  - Mathlib.Analysis.SpecialFunctions.PolarCoord
explains:
  E3: [integral_comp_polarCoord_symm]
  E2: []
  E1: auto
families: []
requires: [V13, V15.C02, V15.C03, V15.C05, V15.C06]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Integration in polar coordinates

### Overview

A point of the plane other than the origin has a distance $r > 0$ from the origin and an angle $\theta$, and $(x, y) = (r\cos\theta, r\sin\theta)$. An integral over the plane can be computed in the variables $(r, \theta)$, with the extra factor $r$:
$$\int_{\mathbb{R}^2} f(p)\, dp = \int_{(0, \infty) \times (-\pi, \pi)} r\, f(r\cos\theta, r\sin\theta)\, d(r, \theta).$$
This is `integral_comp_polarCoord_symm`. Section 3 of this chapter states it as part of the survey of the module `Mathlib.Analysis.SpecialFunctions.PolarCoord`. This section proves it from the change of variables formula, and computes the Gaussian integral and the area of a disc with it. The measure, the Lebesgue integral, Fubini's theorem and the change of variables formula are the subject of Volume 18, and this section cites them as results outside the subject of this volume. The parts that belong to this volume are the trigonometric facts of Chapter 6 and the derivative of the map $(r, \theta) \mapsto (r\cos\theta, r\sin\theta)$.

### Definitions

**Definition (Polar coordinates).** Let $T = (0, \infty) \times (-\pi, \pi)$, and let $S$ be the plane without the closed half-line $\{(x, 0) : x \le 0\}$. The map $P : T \to S$, $P(r, \theta) = (r\cos\theta, r\sin\theta)$, is a bijection, and its inverse sends $(x, y)$ to $(\sqrt{x^2 + y^2}, \theta)$, where $r = \sqrt{x^2 + y^2}$ and $\theta \in (-\pi, \pi)$ is the angle with $\cos\theta = x/r$ and $\sin\theta = y/r$. The inverse map is the map of polar coordinates on $S$.

::: mathlib
`polarCoord` · `Mathlib.Analysis.SpecialFunctions.PolarCoord`

An open partial homeomorphism of `ℝ × ℝ`, with `polarCoord.source` $= S$ (`polarCoord_source`) and `polarCoord.target` $= T$ (`polarCoord_target`). The inverse `polarCoord.symm` is given by `polarCoord_symm_apply`, and the forward map by `polarCoord_apply` with the complex argument `Complex.arg`.

<?decl polarCoord?>
:::

The lemma below proves that $P$ is a bijection from $T$ onto $S$. Outside $S$ the forward map `polarCoord` still has values, as every function in Lean does, but they are not polar coordinates in the sense above.

**Example.** The point $(0, 1)$ is in $S$, at distance $1$ from the origin, with $\cos\theta = 0$ and $\sin\theta = 1$. So its polar coordinates are $(1, \frac{\pi}{2})$. The point $(1, 1)$ has the polar coordinates $(\sqrt 2, \frac{\pi}{4})$, because $\cos\frac{\pi}{4} = \sin\frac{\pi}{4} = \frac{\sqrt 2}{2}$ (Chapter 6, Section 1). The point $(1, -1)$ has the polar coordinates $(\sqrt 2, -\frac{\pi}{4})$.

**Counterexample.** The point $(-1, 0)$ is not in $S$. Its angle would be $\pi$, which is not in the open interval $(-\pi, \pi)$, and the angle $-\pi$ is excluded too. The origin is not in $S$ either: for $r = 0$ every $\theta$ gives the same point, so no choice of the angle is natural. So $P$ is not a bijection onto the whole plane. The theorem below uses that the missing half-line has area $0$.

### Theorems and proofs

**Lemma (Bijection).** The map $P$ is injective on $T$, and $P(T) = S$.

*Proof.* Injective. Let $P(r, \theta) = P(r', \theta')$ with $(r, \theta), (r', \theta') \in T$. Then $r^2 = r^2(\cos^2\theta + \sin^2\theta) = r'^2$, so $r = r'$ since both are positive. Then $\cos\theta = \cos\theta'$ and $\sin\theta = \sin\theta'$. By the addition formulas, $\cos(\theta - \theta') = \cos\theta\cos\theta' + \sin\theta\sin\theta' = 1$, so $\theta - \theta' = 2n\pi$ for some $n \in \mathbb{Z}$ (Chapter 6, Section 1). Since $|\theta - \theta'| < 2\pi$, $n = 0$. Image in $S$. If $P(r, \theta) = (x, 0)$ with $x \le 0$, then $\sin\theta = 0$, so $\theta = 0$ in $(-\pi, \pi)$, and $x = r > 0$. This is false, so $P(T) \subseteq S$. Image onto $S$. Let $(x, y) \in S$ and $r = \sqrt{x^2 + y^2}$. Then $r > 0$, since the origin is not in $S$. Put $a = x/r$ and $b = y/r$, so $a^2 + b^2 = 1$ and $a \in [-1, 1]$. Let $\theta = \arccos a$ if $b \ge 0$ and $\theta = -\arccos a$ if $b < 0$, with $\arccos$ of Chapter 6, Section 2. Then $\cos\theta = a$, and $\sin\theta = \pm\sqrt{1 - a^2} = \pm|b| = b$, so $P(r, \theta) = (x, y)$. Finally $\theta \in (-\pi, \pi)$. Indeed $|\theta| = \arccos a \le \pi$, with equality only for $a = -1$. Then $b = 0$ and $x = -r < 0$, and $(x, y) = (x, 0)$ is not in $S$. $\square$

**Lemma (Jacobian).** At each $(r, \theta)$, $P$ is differentiable with the determinant of its derivative equal to $r$.

*Proof.* The partial derivatives of $r\cos\theta$ and $r\sin\theta$ are continuous, so $P$ is differentiable. This criterion is a result of Volume 17 and is outside the subject of this volume. The derivative is the matrix with the rows $(\cos\theta, -r\sin\theta)$ and $(\sin\theta, r\cos\theta)$ (Chapter 6, Section 1, for $\sin' = \cos$ and $\cos' = -\sin$). The determinant is $r\cos^2\theta + r\sin^2\theta = r$. $\square$

In Mathlib the derivative is `hasFDerivAt_polarCoord_symm`, and the determinant is `det_fderivPolarCoordSymm`, which Section 3 of this chapter proves with the same computation.

**Theorem (Integration in polar coordinates).** Let $f : \mathbb{R}^2 \to E$, with $E$ a real normed space. Then
$$\int_T r\, f(r\cos\theta, r\sin\theta)\, d(r, \theta) = \int_{\mathbb{R}^2} f(p)\, dp.$$

::: mathlib
`integral_comp_polarCoord_symm` · `Mathlib.Analysis.SpecialFunctions.PolarCoord`

The statement has no hypothesis of integrability. If $f$ is not integrable, then $r f(P(r, \theta))$ is not integrable on $T$ either, and both sides are the junk value $0$ of the Bochner integral. The form `lintegral_comp_polarCoord_symm` is for functions with values in $[0, \infty]$.

<?decl integral_comp_polarCoord_symm?>
:::

*Proof.* The proof has three steps.

Step 1. The complement of $S$ is the half-line $\{(x, 0) : x \le 0\}$. It lies in a line, and a line in the plane has Lebesgue measure $0$, a fact from Volume 18 that is outside the subject of this volume. So the integral over $\mathbb{R}^2$ is the integral over $S$: $\int_{\mathbb{R}^2} f = \int_S f$. In Mathlib this is `polarCoord_source_ae_eq_univ`.

Step 2. The set $T$ is open, so it is measurable. By the bijection lemma, $P$ is injective on $T$ with $P(T) = S$, and by the Jacobian lemma it has at each point of $T$ a derivative with the determinant $r$. The change of variables formula, Theorem 1 of Volume 18, Chapter 8, Section 2 (`MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul`), is outside the subject of this volume. With the map $P$ and the set $T$ it gives
$$\int_{P(T)} f(p)\, dp = \int_T |r|\, f(P(r, \theta))\, d(r, \theta).$$
This formula holds for every $f$, also when $f$ is not integrable, because the same theorem transfers integrability between the two sides.

Step 3. On $T$, $r > 0$, so $|r| = r$. With $P(T) = S$ and step 1, the left side of step 2 is $\int_{\mathbb{R}^2} f$. $\square$

### Examples

**Example (The area of a disc).** Let $R > 0$, and let $f$ be $1$ on the disc $\{p : |p| < R\}$ and $0$ outside. Then $f(r\cos\theta, r\sin\theta) = 1$ exactly for $r < R$. By the theorem and Fubini's theorem (Volume 18), the area of the disc is
$$\int_{-\pi}^{\pi} \int_0^R r\, dr\, d\theta = 2\pi \cdot \frac{R^2}{2} = \pi R^2.$$

**Example (The Gaussian integral).** Let $f(x, y) = e^{-(x^2 + y^2)}$. Then $f(r\cos\theta, r\sin\theta) = e^{-r^2}$, and the function $r \mapsto -\frac12 e^{-r^2}$ is an antiderivative of $r e^{-r^2}$ by the chain rule of Chapter 3. So
$$\int_{\mathbb{R}^2} e^{-(x^2 + y^2)}\, d(x, y) = \int_{-\pi}^{\pi} \int_0^\infty r e^{-r^2}\, dr\, d\theta = 2\pi \cdot \frac12 = \pi.$$
By Fubini's theorem the left side is $\left(\int_{\mathbb{R}} e^{-x^2}\, dx\right)^2$, and the integral is positive, so $\int_{\mathbb{R}} e^{-x^2}\, dx = \sqrt{\pi}$. In Mathlib this is `integral_gaussian` with $b = 1$.

**Counterexample (The factor $r$).** Without the factor $r$, the computation of the area of the unit disc would give $\int_{-\pi}^{\pi} \int_0^1 dr\, d\theta = 2\pi$, the length of the unit circle, and not the area $\pi$. The factor $r$ is the determinant of the Jacobian lemma: a small rectangle of sides $dr$ and $d\theta$ at $(r, \theta)$ goes to a region of the plane with the area about $r\, dr\, d\theta$.

**Counterexample (A function that is not integrable).** Let $f(p) = |p|^{-2}$ for $0 < |p| < 1$ and $f(p) = 0$ otherwise. In polar coordinates the integrand is $r \cdot r^{-2} = \frac1r$ for $r < 1$, and $\int_0^1 \frac{dr}{r} = \infty$. So $f$ is not integrable on the plane, and both sides of the theorem are the junk value $0$. A computation that ignores this gets the false value $0$ for the area integral of a positive function.

### The library around it

The module `Mathlib.Analysis.SpecialFunctions.PolarCoord` defines `polarCoord` with `polarCoord_source`, `polarCoord_target`, `polarCoord_apply` and `polarCoord_symm_apply`. The derivative of the inverse is `fderivPolarCoordSymm`, with `hasFDerivAt_polarCoord_symm` and `det_fderivPolarCoordSymm`. The null set is `polarCoord_source_ae_eq_univ`. The Mathlib proof of `integral_comp_polarCoord_symm` uses `MeasureTheory.integral_target_eq_integral_abs_det_fderiv_smul`, the form of the change of variables formula for an open partial homeomorphism, which needs no separate proof of injectivity. The complex form `Complex.integral_comp_polarCoord_symm` integrates over `ℂ` with `Complex.polarCoord`, and the forms for products such as `integral_comp_pi_polarCoord_symm` use polar coordinates in each factor.

Common errors of a learner:

- Forgetting the factor `p.1`, the radius, in the integrand on the left.
- Integrating over `polarCoord.target` and expecting the angle in $[0, 2\pi)$. Mathlib uses the interval $(-\pi, \pi)$.
- Concluding from the theorem that an integral exists. The equality holds also when both sides are the junk value $0$.

### Exercises

1. (A) Find the polar coordinates of $(-1, \sqrt 3)$ and of $(-1, -\sqrt 3)$.
2. (A) Compute $\int_{\mathbb{R}^2} e^{-(x^2 + y^2)} (x^2 + y^2)\, d(x, y)$ with the theorem. Hint: $r^3 e^{-r^2}$ has the antiderivative $-\frac12(r^2 + 1)e^{-r^2}$.
3. (B) Let $a > 0$. Use the Gaussian example and the substitution $x = t/\sqrt a$ to show that $\int_{\mathbb{R}} e^{-a x^2}\, dx = \sqrt{\pi/a}$.
4. (B) For which real $s$ is $f(p) = |p|^{-s}$ on $\{p : 0 < |p| < 1\}$, and $0$ outside, integrable on the plane? Compute the integral when it exists.
5. (B) Show that the half-line $\{(x, 0) : x \le 0\}$ is the image under $P$ of no point of $T$, and that the closure of $T$ maps onto the whole plane.
6. (C) Use the theorem to show that $\int_{\mathbb{R}^2} \frac{d(x, y)}{(1 + x^2 + y^2)^2} = \pi$, and deduce the value of $\int_0^\infty \int_0^\infty \frac{dx\, dy}{(1 + x^2 + y^2)^2}$ by symmetry.

### Notes and history

The substitution with the factor $r$ is the standard first example of the change of variables formula in two variables, and the Gaussian integral is its standard application. The proof here follows the Mathlib proof: remove a set of measure $0$ so that the map becomes a bijection between open sets, compute the Jacobian determinant, and apply the general change of variables formula.

### Reference

<?reference?>
