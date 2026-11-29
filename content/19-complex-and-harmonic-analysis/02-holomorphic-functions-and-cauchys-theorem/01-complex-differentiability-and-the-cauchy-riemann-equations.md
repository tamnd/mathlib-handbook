---
title: Complex differentiability and the Cauchy-Riemann equations
kind: theory
modules:
  - Mathlib.Analysis.Complex.RealDeriv
  - Mathlib.Analysis.Complex.Conformal
explains:
  E3: [differentiableAt_complex_iff_differentiableAt_real, HasDerivAt.real_of_complex, DifferentiableAt.conformalAt, conformalAt_iff_differentiableAt_or_differentiableAt_comp_conj]
  E2: [isConformalMap_iff_is_complex_or_conj_linear, HasDerivAt.complexToReal_fderiv, HasDerivAt.comp_ofReal, HasDerivAt.ofReal_comp, DifferentiableAt.real_of_complex, Differentiable.real_of_complex, ContDiff.real_of_complex, Complex.differentiable_re, Complex.differentiable_conj, IsConformalMap.is_complex_or_conj_linear, isConformalMap_conj, isConformalMap_complex_linear, isConformalMap_complex_linear_conj, differentiableWithinAt_complex_iff_differentiableWithinAt_real, ContinuousLinearMap.complexOfReal, complexOfReal_hasDerivAt, real_linearMap_map_smul_complex]
  E1: auto
lower:
  isConformalMap_iff_is_complex_or_conj_linear: "the linear algebra step of conformalAt_iff_differentiableAt_or_differentiableAt_comp_conj, applied to the real derivative"
  isConformalMap_complex_linear: "a step of the proof of DifferentiableAt.conformalAt: a nonzero complex linear map is conformal"
  isConformalMap_complex_linear_conj: "the conjugate form of isConformalMap_complex_linear, used for antiholomorphic maps in conformalAt_iff_differentiableAt_or_differentiableAt_comp_conj"
  differentiableWithinAt_complex_iff_differentiableWithinAt_real: "the form of differentiableAt_complex_iff_differentiableAt_real for derivatives within a set with unique derivatives"
families: []
requires: [V19.C01, V17.C01, V17.C02]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Complex differentiability and the Cauchy-Riemann equations

### Overview

A map $f : \mathbb{C} \to \mathbb{C}$ can be differentiated in two ways. As a map of a normed field to itself, it can have a complex derivative $f'(z)$, the limit of difference quotients. As a map of the real plane $\mathbb{R}^2$ to itself, it can have a Fréchet derivative, a real linear map $\mathbb{R}^2 \to \mathbb{R}^2$. This section shows that a complex derivative is a real derivative that is complex linear. In coordinates the condition is the pair of Cauchy-Riemann equations.

Two consequences follow. A complex derivative at a real point gives a real derivative of the real part. A holomorphic map with nonzero derivative preserves angles and orientation. Conversely, a map of the plane that is conformal at a point is holomorphic there, or holomorphic after a conjugation of the variable.

The Fréchet derivative and the chain rule come from Volume 17, Chapters 1 and 2. The classification of isometries of $\mathbb{C}$ comes from Chapter 1, Section 1.

### Definitions

**Definition (Complex derivative).** Let $U \subseteq \mathbb{C}$ be open and $f : U \to \mathbb{C}$. The function $f$ is *complex differentiable* at $z \in U$ if the limit
$$f'(z) = \lim_{h \to 0,\ h \in \mathbb{C}} \frac{f(z + h) - f(z)}{h}$$
exists. It is *holomorphic* on $U$ if it is complex differentiable at every point of $U$. A function holomorphic on all of $\mathbb{C}$ is *entire*.

Equivalently, $f(z + h) = f(z) + f'(z) h + o(|h|)$. This is the Fréchet derivative of Volume 17 over the field $\mathbb{C}$: the derivative is the $\mathbb{C}$-linear map $h \mapsto f'(z) h$.

**Definition (Conformal).** A real linear map $L : \mathbb{C} \to \mathbb{C}$ is *conformal* if $L = c\, T$ for a real $c > 0$ and a real linear isometry $T$. A map $f$ is *conformal at* $z$ if it is real differentiable at $z$ and its derivative there is conformal.

A conformal linear map multiplies lengths by $c$ and preserves angles.

::: mathlib
`DifferentiableAt` · `Mathlib.Analysis.Calculus.FDeriv.Defs`

Mathlib has one notion of derivative, `DifferentiableAt 𝕜 f x`, for a field `𝕜`. Complex differentiability is `DifferentiableAt ℂ f z`, and real differentiability of the same map is `DifferentiableAt ℝ f z`;. The derivative as a number is `deriv f z`, and `HasDerivAt f f' z` states that it equals `f'`. There is no separate word for holomorphic: `DifferentiableOn ℂ f U` on an open `U` plays that role, and `Differentiable ℂ f` means entire.

<?decl DifferentiableAt?>
:::

### Theorems and proofs

**Lemma (Complex linear maps).** A real linear map $L : \mathbb{C} \to \mathbb{C}$ is complex linear if and only if $L(i) = i L(1)$. In that case $L(h) = L(1) h$ for all $h$.

*Proof.* If $L$ is complex linear then $L(i) = L(i \cdot 1) = i L(1)$. Conversely, let $L(i) = iL(1)$ and $h = x + iy$. Real linearity gives $L(h) = x L(1) + y L(i) = (x + iy) L(1) = L(1) h$. The map $h \mapsto L(1) h$ is complex linear. $\square$

**Theorem (Complex and real derivatives).** Let $f : \mathbb{C} \to \mathbb{C}$. Then $f$ is complex differentiable at $z$ if and only if $f$ is real differentiable at $z$ and its real derivative $L = Df(z)$ satisfies $L(i) = i L(1)$. In that case $f'(z) = L(1)$.

*Proof.* Let $f$ be complex differentiable at $z$, and put $L(h) = f'(z) h$. Then $L$ is real linear and
$$|f(z + h) - f(z) - L(h)| = o(|h|),$$
which is the definition of the real derivative. Also $L(i) = i f'(z) = iL(1)$. Conversely, let $f$ be real differentiable at $z$ with $L(i) = iL(1)$. By the lemma, $L(h) = L(1) h$. Then
$$\Big|\frac{f(z + h) - f(z)}{h} - L(1)\Big| = \frac{|f(z + h) - f(z) - L(h)|}{|h|} \to 0,$$
so $f'(z) = L(1)$. $\square$

**Corollary (Cauchy-Riemann equations).** Write $f = u + iv$ with real $u, v$ and $z = x + iy$. Then $f$ is complex differentiable at $z$ if and only if it is real differentiable at $z$ and
$$\frac{\partial u}{\partial x} = \frac{\partial v}{\partial y}, \qquad \frac{\partial u}{\partial y} = -\frac{\partial v}{\partial x}.$$
In that case $f'(z) = u_x + i v_x = v_y - i u_y$.

*Proof.* The real derivative maps $1$ to the partial derivative in $x$ and $i$ to the partial derivative in $y$: $L(1) = u_x + iv_x$ and $L(i) = u_y + i v_y$. The condition $L(i) = iL(1)$ reads $u_y + iv_y = -v_x + i u_x$. Compare real and imaginary parts. $\square$

::: mathlib
`differentiableAt_complex_iff_differentiableAt_real` · `Mathlib.Analysis.Complex.Conformal`

The statement, for `f : ℂ → E` with `E` a complex normed space, is `DifferentiableAt ℂ f x ↔ DifferentiableAt ℝ f x ∧ fderiv ℝ f x I = I • fderiv ℝ f x 1`. This is the coordinate-free form of the theorem. The lemma `real_linearMap_map_smul_complex` is the lemma above, and `ContinuousLinearMap.complexOfReal` turns such an `ℓ : ℂ →L[ℝ] E` into a `ℂ →L[ℂ] E`. One direction alone is `DifferentiableAt.real_of_complex`.

<?decl differentiableAt_complex_iff_differentiableAt_real?>
:::

**Proposition.** Let $s \subseteq \mathbb{C}$ and $x \in s$, and suppose that the real derivative of a map at $x$ within $s$ is unique, for example because $s$ is open or convex with nonempty interior. Then $f$ is complex differentiable at $x$ within $s$ if and only if $f$ is real differentiable at $x$ within $s$ and its real derivative $L$ within $s$ satisfies $L(i) = iL(1)$.

*Proof idea.* The proof of the theorem works with limits within $s$ in place of limits at $x$. A complex derivative within $s$ is a real derivative within $s$, and the uniqueness lets the proof identify it with $L$. $\square$

**Theorem (Restriction to the real line).** Let $e : \mathbb{C} \to \mathbb{C}$ be complex differentiable at a real point $x$, with derivative $e'$. Then the real function $t \mapsto \operatorname{Re} e(t)$ is differentiable at $x$, with derivative $\operatorname{Re} e'$.

*Proof.* The inclusion $\iota : \mathbb{R} \to \mathbb{C}$ is real linear, so its derivative is $\iota$ and $\iota(1) = 1$. By the chain rule (Volume 17, Chapter 2), $t \mapsto e(\iota(t))$ is differentiable at $x$ as a map $\mathbb{R} \to \mathbb{C}$, with derivative $e' \cdot 1 = e'$. The real part $\operatorname{Re} : \mathbb{C} \to \mathbb{R}$ is real linear and continuous, so the chain rule again gives the derivative $\operatorname{Re} e'$ of $t \mapsto \operatorname{Re} e(t)$. $\square$

::: mathlib
`HasDerivAt.real_of_complex` · `Mathlib.Analysis.Complex.RealDeriv`

The statement is `HasDerivAt e e' ↑z → HasDerivAt (fun x : ℝ ↦ (e ↑x).re) e'.re z` for `e : ℂ → ℂ`. Mathlib gets the derivatives of `Real.exp`, `Real.sin` and `Real.cos` this way, since they are real parts of complex functions. The first step of the proof alone is `HasDerivAt.comp_ofReal`. The smooth version is `ContDiff.real_of_complex`. In the other direction, `HasDerivAt.complexToReal_fderiv` says that a complex derivative `f'` gives the real Fréchet derivative `f' • 1`.

<?decl HasDerivAt.real_of_complex?>
:::

**Theorem (Conformal linear maps).** A real linear map $L : \mathbb{C} \to \mathbb{C}$ is conformal if and only if $L \ne 0$ and either $L$ is complex linear or $L$ composed with conjugation is complex linear. That is, $L(h) = ah$ or $L(h) = a\bar h$ with $a \ne 0$.

*Proof.* Let $L = cT$ with $c > 0$ and $T$ an isometry. By Chapter 1, Section 1, $T(h) = bh$ or $T(h) = b \bar h$ with $|b| = 1$. Put $a = cb$; then $a \ne 0$. Conversely, let $L(h) = ah$ with $a \ne 0$. Put $c = |a|$ and $b = a/|a|$. Then $|b| = 1$, so $h \mapsto bh$ is an isometry and $L = cT$. The case $L(h) = a\bar h$ is the same, since conjugation is an isometry. $\square$

**Lemma.** Let $E$ be a complex normed space and $L : \mathbb{C} \to E$ a nonzero complex linear map. Then $L$ is conformal as a real linear map, that is $L = cT$ with $c > 0$ and $T$ a real linear isometry. The map $h \mapsto L(\bar h)$ is conformal too.

*Proof.* Complex linearity gives $L(h) = hL(1)$, and $v = L(1) \ne 0$ since $L \ne 0$. So $\|L(h)\| = |h|\,\|v\|$. Put $c = \|v\|$ and $T = L/c$. Then $T$ is real linear with $\|T(h)\| = |h|$, so $T$ is an isometry. Conjugation is a real linear isometry, so $h \mapsto T(\bar h)$ is an isometry, and $L(\bar h) = cT(\bar h)$. $\square$

**Corollary (Holomorphic maps are conformal).** If $f$ is complex differentiable at $z$ and $f'(z) \ne 0$, then $f$ is conformal at $z$. The derivative preserves orientation: its determinant is $|f'(z)|^2 > 0$.

*Proof.* The real derivative is $h \mapsto f'(z) h$, which is conformal by the theorem. For the determinant, write $f'(z) = p + iq$. Multiplication by $p + iq$ maps $1$ to $p + iq$ and $i$ to $-q + ip$, so its matrix is $\begin{pmatrix} p & -q \\ q & p \end{pmatrix}$, of determinant $p^2 + q^2$. $\square$

::: mathlib
`DifferentiableAt.conformalAt` · `Mathlib.Analysis.Complex.Conformal`

The statement is `DifferentiableAt ℂ f z → deriv f z ≠ 0 → ConformalAt f z`, for `f : ℂ → E`. The predicate `ConformalAt` comes from `Mathlib.Analysis.Calculus.Conformal.NormedSpace`, and the linear notion is `IsConformalMap`. The converse is `conformalAt_iff_differentiableAt_or_differentiableAt_comp_conj`. For linear maps, the theorem above is `isConformalMap_iff_is_complex_or_conj_linear`, and `isConformalMap_conj` covers conjugation.

<?decl DifferentiableAt.conformalAt?>
<?decl ConformalAt?>
:::

The converse of the corollary needs one more case. Conjugation is conformal, and it is not holomorphic. So a conformal map can be the composition of a holomorphic map with conjugation. The next theorem says that there are no other cases.

**Theorem (Conformal maps of the plane).** Let $f : \mathbb{C} \to \mathbb{C}$ and $z \in \mathbb{C}$. Then $f$ is conformal at $z$ if and only if $f$ is real differentiable at $z$ with $Df(z) \ne 0$, and one of these holds: $f$ is complex differentiable at $z$, or the map $g(w) = f(\bar w)$ is complex differentiable at $\bar z$.

*Proof.* Write $\sigma(w) = \bar w$. The map $\sigma$ is real linear, so it is real differentiable everywhere with $D\sigma = \sigma$, and $\sigma \circ \sigma$ is the identity.

Let $f$ be conformal at $z$. Then $f$ is real differentiable at $z$ and $L = Df(z)$ is conformal. By the theorem on conformal linear maps, $L \ne 0$, and $L$ or $L \circ \sigma$ is complex linear. If $L$ is complex linear, then $L(i) = iL(1)$, so $f$ is complex differentiable at $z$ by the theorem on complex and real derivatives. If $L \circ \sigma$ is complex linear, look at $g = f \circ \sigma$. The chain rule (Volume 17, Chapter 2) at the point $\bar z$, with $\sigma(\bar z) = z$, gives that $g$ is real differentiable at $\bar z$ with $Dg(\bar z) = L \circ \sigma$. This map is complex linear, so the same theorem makes $g$ complex differentiable at $\bar z$.

Conversely, let $L = Df(z) \ne 0$. If $f$ is complex differentiable at $z$, then $L(h) = f'(z)h$ is complex linear and nonzero, so it is conformal by the theorem on conformal linear maps. If $g$ is complex differentiable at $\bar z$, then $f = g \circ \sigma$. The chain rule gives $L = Dg(\bar z) \circ \sigma$. Then $L \circ \sigma = Dg(\bar z)$ is complex linear, and $L \ne 0$, so $L$ is conformal by the same theorem. In both cases $f$ is conformal at $z$. $\square$

The two cases exclude each other. If both hold, then $L$ and $L \circ \sigma$ would both be complex linear, so $L(i) = iL(1)$ and $-L(i) = L(\sigma(i)) = iL(1)$, which forces $L(i) = 0$ and then $L(1) = 0$.

::: mathlib
`conformalAt_iff_differentiableAt_or_differentiableAt_comp_conj` · `Mathlib.Analysis.Complex.Conformal`

The statement is `ConformalAt f z ↔ (DifferentiableAt ℂ f z ∨ DifferentiableAt ℂ (f ∘ conj) (conj z)) ∧ fderiv ℝ f z ≠ 0` for `f : ℂ → ℂ`, with conjugation written as `starRingEnd ℂ`. Mathlib puts `fderiv ℝ f z = 0` when `f` is not real differentiable at `z`, so the condition `fderiv ℝ f z ≠ 0` contains the real differentiability. Mathlib calls an antiholomorphic map conformal, although it reverses the orientation.

<?decl conformalAt_iff_differentiableAt_or_differentiableAt_comp_conj?>
:::

### Examples

**Example.** Polynomials are entire, with the usual derivative. The exponential is entire with $\exp' = \exp$. In coordinates, $e^{x+iy} = e^x\cos y + ie^x \sin y$, so $u_x = e^x \cos y = v_y$ and $u_y = -e^x\sin y = -v_x$.

**Example.** Conjugation $f(z) = \bar z$ has $u = x$ and $v = -y$. Then $u_x = 1$ and $v_y = -1$, so $f$ is complex differentiable at no point. It is real linear, hence real differentiable everywhere, and it is conformal: it reverses orientation.

**Example.** Let $f(z) = |z|^2 = x^2 + y^2$, so $u = x^2 + y^2$ and $v = 0$. The equations read $2x = 0$ and $2y = 0$. So $f$ is complex differentiable at $0$ only, with $f'(0) = 0$, and it is holomorphic on no open set.

**Example.** The map $z^2$ doubles angles at $0$, where its derivative vanishes. So the corollary needs $f'(z) \ne 0$.

**Example.** Let $f(z) = e^{\bar z}$. Then $g(w) = f(\bar w) = e^{w}$ is entire with $g'(w) = e^{w} \ne 0$. So $f$ is real differentiable, with $Df(z)(h) = e^{\bar z}\,\bar h \ne 0$, and the theorem on conformal maps of the plane makes $f$ conformal at every point. But $f$ is complex differentiable at no point. In coordinates, $u = e^x \cos y$ and $v = -e^x \sin y$, so $u_x = e^x\cos y$ and $v_y = -e^x \cos y$, and $u_y = -e^x \sin y$ and $-v_x = e^x \sin y$. Both Cauchy-Riemann equations together force $\cos y = \sin y = 0$, which is impossible.

**Counterexample.** Let $f(x + iy) = 2x + iy$. It is real linear, so $Df(z) = f \ne 0$ at every point. Here $f(i) = i$ and $if(1) = 2i$, so $f$ is not complex linear. For $g(w) = f(\bar w)$, $g(i) = f(-i) = -i$ and $ig(1) = 2i$, so $g$ is not complex linear either. The theorem says that $f$ is conformal at no point. Indeed $f$ maps the directions $1$ and $1 + i$, at angle $\pi/4$, to $2$ and $2 + i$, at a smaller angle.

::: mathlib
`Complex.hasDerivAt_exp` · `Mathlib.Analysis.SpecialFunctions.ExpDeriv`

The derivatives of the elementary functions live in the special functions of Volume 15: `Complex.hasDerivAt_exp x : HasDerivAt exp (exp x) x`.

<?decl Complex.hasDerivAt_exp?>
:::

### The library around it

Common errors of a learner:

- Confusing `DifferentiableAt ℝ f z` and `DifferentiableAt ℂ f z` for `f : ℂ → ℂ`. A goal stated over `ℝ` follows from one over `ℂ` by `DifferentiableAt.real_of_complex`, but not conversely.
- Looking for a predicate `Holomorphic`. Use `DifferentiableOn ℂ f U` with `IsOpen U`, or `AnalyticOnNhd ℂ f U`. Section 3 shows that they agree on open sets.
- Expecting `Complex.re` to be complex differentiable. It is only real differentiable (`Complex.differentiable_re`), and so is conjugation (`Complex.differentiable_conj`).

### Exercises

1. (A) Use the Cauchy-Riemann equations to show that $f(x + iy) = x^3 - 3xy^2 + i(3x^2 y - y^3)$ is entire. Identify $f$. Hint: expand $(x + iy)^3$.
2. (A) Find the points where $f(z) = \bar z^2$ is complex differentiable.
3. (B) Let $f = u + iv$ be holomorphic on an open connected $U$ and real valued. Show that $f$ is constant. Hint: $v = 0$ gives $u_x = u_y = 0$; use the mean value inequality of Volume 17, Chapter 3.
4. (B) Let $f$ be holomorphic on $U$ with $|f|$ constant. Show that $f$ is constant on each connected component of $U$. Hint: if $|f|^2 = u^2 + v^2 = c \ne 0$, differentiate and use the equations to get a linear system for $u_x, v_x$ of determinant $u^2 + v^2$.
5. (B) Show that if $f$ is holomorphic, $f = u + iv$, and $u, v$ are $C^2$, then $u_{xx} + u_{yy} = 0$. Hint: differentiate the equations. Chapter 5 studies such harmonic functions.
6. (B) Show that $f(z) = 1/\bar z$ is conformal at every point of $\mathbb{C} \setminus \{0\}$, and that it is complex differentiable at no point. Hint: apply the theorem on conformal maps of the plane with $g(w) = 1/w$.
7. (C) Show that a real linear $L : \mathbb{C} \to \mathbb{C}$ with $L \ne 0$ that preserves the angle between any two nonzero vectors is conformal. Hint: $L$ maps the orthonormal pair $1, i$ to an orthogonal pair; then use $1 + i$ to show that the two images have the same length.

### Notes and history

The equations are named after Cauchy and Riemann. Riemann made them the starting point of the theory in his doctoral thesis of 1851, while Cauchy started from integrals.

### Reference

<?reference?>
