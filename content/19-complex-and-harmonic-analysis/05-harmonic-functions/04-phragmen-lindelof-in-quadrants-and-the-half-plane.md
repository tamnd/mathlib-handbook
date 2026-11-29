---
title: Phragmen-Lindelof in quadrants and the half plane
kind: theory
modules:
  - Mathlib.Analysis.Complex.PhragmenLindelof
explains:
  E3: []
  E2: [PhragmenLindelof.quadrant_I, PhragmenLindelof.quadrant_II, PhragmenLindelof.quadrant_III, PhragmenLindelof.quadrant_IV, PhragmenLindelof.right_half_plane_of_tendsto_zero_on_real, PhragmenLindelof.right_half_plane_of_bounded_on_real, PhragmenLindelof.eqOn_right_half_plane_of_superexponential_decay]
  E1: auto
lower:
  PhragmenLindelof.quadrant_I: "the horizontal strip theorem PhragmenLindelof.horizontal_strip moved to the first quadrant by the exponential map"
  PhragmenLindelof.quadrant_II: "PhragmenLindelof.quadrant_I moved to the second quadrant by the rotation by i"
  PhragmenLindelof.quadrant_III: "PhragmenLindelof.quadrant_I moved to the third quadrant by the map z to -z"
  PhragmenLindelof.quadrant_IV: "PhragmenLindelof.quadrant_II moved to the fourth quadrant by the map z to -z"
  PhragmenLindelof.right_half_plane_of_tendsto_zero_on_real: "a step to PhragmenLindelof.right_half_plane_of_bounded_on_real, from the first and fourth quadrants and the maximum modulus principle"
  PhragmenLindelof.right_half_plane_of_bounded_on_real: "a corollary of the quadrant theorems for the half plane, with a short limit argument"
  PhragmenLindelof.eqOn_right_half_plane_of_superexponential_decay: "a uniqueness corollary of PhragmenLindelof.right_half_plane_of_tendsto_zero_on_real applied to exp(nz) times f - g"
families: []
requires: [V19.C02, V19.C03, V15.C06]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Phragmen-Lindelof in quadrants and the half plane

### Overview

Section 3 proves the Phragmen-Lindelof principle in a strip. This section moves it to a quadrant and to the right half plane. The exponential map $\zeta \mapsto e^{\zeta}$ sends the horizontal strip $0 < \operatorname{Im} \zeta < \pi/2$ onto the open first quadrant. Under this map the growth $\exp(B e^{c|\operatorname{Re} \zeta|})$ of the strip becomes the growth $\exp(B|z|^c)$ in the quadrant, and the limit $c < \pi/(\pi/2) = 2$ stays. Rotations give the other three quadrants. Two quadrants together give the right half plane, but then the positive real axis is inside the domain, and the hypothesis on it changes: a bound on the imaginary axis and a weak condition on the real axis are sufficient. The last result is a uniqueness theorem: a function on the half plane that decays faster than every $e^{-nx}$ along the real axis is $0$.

### Definitions

**Definition (Quadrants).** The four open quadrants are
$$Q_{\mathrm{I}} = \{\operatorname{Re} z > 0, \operatorname{Im} z > 0\}, \quad Q_{\mathrm{II}} = \{\operatorname{Re} z < 0, \operatorname{Im} z > 0\},$$
$$Q_{\mathrm{III}} = \{\operatorname{Re} z < 0, \operatorname{Im} z < 0\}, \quad Q_{\mathrm{IV}} = \{\operatorname{Re} z > 0, \operatorname{Im} z < 0\}.$$
The boundary of each quadrant is the union of two closed half axes. For $Q_{\mathrm{I}}$ these are $\{x : x \ge 0\}$ and $\{iy : y \ge 0\}$. The open right half plane is $P = \{\operatorname{Re} z > 0\}$, and its boundary is the imaginary axis.

**Definition (Growth of order less than 2).** A function $f$ on an unbounded set $U$ has *growth of order less than 2* on $U$ when there are $c < 2$, $A$ and $B$ with $|f(z)| \le A \exp(B|z|^c)$ for all $z \in U$ with $|z|$ large.

**Definition (Superexponential decay).** A function $h$ on $[0, \infty)$ has *superexponential decay* when $e^{nx}|h(x)| \to 0$ as $x \to \infty$ for each $n \in \mathbb{N}$.

As in Section 3, "holomorphic up to the boundary on $U$" means complex differentiable on $U$ and continuous on the closure $\overline{U}$. A polynomial has growth of order $0$. The function $e^{z}$ has growth of order $1$, since $|e^z| = e^{\operatorname{Re} z} \le e^{|z|}$. The function $e^{z^2}$ has order $2$, so it is not allowed. Each of the hypotheses is a filter statement in Mathlib, as the boxes below show.

### Theorems and proofs

**Proposition (First quadrant).** Let $f$ be holomorphic up to the boundary on $Q_{\mathrm{I}}$, with values in a complex normed space, and with growth of order less than 2 on $Q_{\mathrm{I}}$. If $|f(x)| \le C$ and $|f(ix)| \le C$ for all $x \ge 0$, then $|f(z)| \le C$ for all $z$ with $\operatorname{Re} z \ge 0$ and $\operatorname{Im} z \ge 0$.

*Proof.* The point $z = 0$ is on the axes. For $z \ne 0$ in the closed quadrant, $z = e^{\zeta}$ with $\zeta = \log z$ and $0 \le \operatorname{Im} \zeta \le \pi/2$. The function $g(\zeta) = f(e^{\zeta})$ is holomorphic up to the boundary on the horizontal strip $H(0, \pi/2)$, and its boundary lines go to the two half axes, so $|g| \le C$ there. As $\operatorname{Re} \zeta \to +\infty$, $|g(\zeta)| \le A \exp(B e^{c \operatorname{Re} \zeta})$ with $c < 2 = \pi/(\pi/2)$, and as $\operatorname{Re} \zeta \to -\infty$, $e^{\zeta} \to 0$ and $g$ is bounded because $f$ is continuous at $0$. The horizontal strip theorem of Section 3 then gives $|f(z)| = |g(\zeta)| \le C$. $\square$

::: mathlib
`PhragmenLindelof.quadrant_I` · `Mathlib.Analysis.Complex.PhragmenLindelof`

The quadrant is `Ioi 0 ×ℂ Ioi 0`, the set of `z` with `0 < z.re` and `0 < z.im`. The growth hypothesis is `∃ c < 2, ∃ B, f =O[cobounded ℂ ⊓ 𝓟 (Ioi 0 ×ℂ Ioi 0)] fun z => expR (B * ‖z‖ ^ c)`, where the filter `cobounded ℂ` says "for $|z|$ large". The boundary bounds are `∀ x : ℝ, 0 ≤ x → ‖f x‖ ≤ C` and the same for `f (x * I)`.

<?decl PhragmenLindelof.quadrant_I?>
:::

**Proposition (The other quadrants).** The proposition holds for $Q_{\mathrm{II}}$, $Q_{\mathrm{III}}$ and $Q_{\mathrm{IV}}$, with the bound $|f| \le C$ on the two half axes of the boundary of each quadrant.

*Proof.* The map $w \mapsto iw$ sends $Q_{\mathrm{I}}$ onto $Q_{\mathrm{II}}$, and $w \mapsto -w$ sends $Q_{\mathrm{I}}$ onto $Q_{\mathrm{III}}$ and $Q_{\mathrm{II}}$ onto $Q_{\mathrm{IV}}$. These maps keep $|w|$, so the growth condition stays, and they send half axes to half axes. Apply the first quadrant proposition to $w \mapsto f(iw)$, to $w \mapsto f(-w)$, and the result for $Q_{\mathrm{II}}$ to $w \mapsto f(-w)$. $\square$

In Mathlib the three results are `PhragmenLindelof.quadrant_II`, `PhragmenLindelof.quadrant_III` and `PhragmenLindelof.quadrant_IV`. Their proofs are the substitutions above.

**Proposition (Half plane, decay on the real axis).** Let $f$ be holomorphic up to the boundary on $P$, with growth of order less than 2 on $P$. Suppose $|f(iy)| \le C$ for all real $y$ and $f(x) \to 0$ as $x \to +\infty$ in $\mathbb{R}$. Then $|f(z)| \le C$ for $\operatorname{Re} z \ge 0$.

*Proof.* Let $C'$ be a bound for $|f|$ on $[0, \infty)$. The quadrant results for $Q_{\mathrm{I}}$ and $Q_{\mathrm{IV}}$, with the bound $\max(C, C')$ on their axes, give $|f| \le \max(C, C')$ on the closed half plane. Since $f$ is continuous on $[0, \infty)$ and tends to $0$, $|f|$ has a maximum on $[0, \infty)$ at a point $x_0$, so $C' = |f(x_0)|$ is allowed. If $|f(x_0)| \le C$, the claim follows. If $|f(x_0)| > C$, then $x_0 > 0$, and $|f|$ has its maximum on the open half plane at the interior point $x_0$, so the maximum modulus principle of Chapter 3 on the disc of radius $x_0$ about $x_0$ gives $|f(0)| = |f(x_0)| > C$, which contradicts $|f(0)| \le C$. $\square$

**Proposition (Half plane, bounded on the real axis).** In the last proposition, replace "$f(x) \to 0$" by "$|f(x)|$ is bounded for large real $x$". Then $|f(z)| \le C$ for $\operatorname{Re} z \ge 0$.

*Proof.* For $\varepsilon < 0$ let $g_{\varepsilon}(z) = e^{\varepsilon z} f(z)$. Then $|g_{\varepsilon}(z)| = e^{\varepsilon \operatorname{Re} z}|f(z)| \le |f(z)|$ on $P$, so $g_{\varepsilon}$ has the same growth, and $|g_{\varepsilon}(iy)| = |f(iy)| \le C$. On the real axis $e^{\varepsilon x} \to 0$ and $f(x)$ is bounded, so $g_{\varepsilon}(x) \to 0$. The last proposition gives $e^{\varepsilon \operatorname{Re} z}|f(z)| \le C$, and the limit $\varepsilon \to 0$ gives $|f(z)| \le C$. $\square$

::: mathlib
`PhragmenLindelof.right_half_plane_of_bounded_on_real` · `Mathlib.Analysis.Complex.PhragmenLindelof`

The domain is `{z | 0 < z.re}`. The hypothesis on the real axis is `IsBoundedUnder (· ≤ ·) atTop fun x : ℝ => ‖f x‖`, a bound for large `x` only, and the hypothesis on the imaginary axis is `∀ x : ℝ, ‖f (x * I)‖ ≤ C`. The version with `Tendsto (fun x : ℝ => f x) atTop (𝓝 0)` is `PhragmenLindelof.right_half_plane_of_tendsto_zero_on_real`, the first step of the proof.

<?decl PhragmenLindelof.right_half_plane_of_bounded_on_real?>
:::

**Corollary (Uniqueness on the half plane).** Let $f$ and $g$ be holomorphic up to the boundary on $P$, both with growth of order less than 2 on $P$ and both bounded on the imaginary axis. If $x \mapsto f(x) - g(x)$ has superexponential decay, then $f = g$ on $\operatorname{Re} z \ge 0$.

*Proof.* Let $h = f - g$. It has growth of order less than 2 with the larger of the two constants, and it is bounded by some $C$ on the imaginary axis. For $n \in \mathbb{N}$ the function $e^{nz}h(z)$ has growth of order less than 2, it tends to $0$ on the real axis by the decay, and $|e^{iny}h(iy)| = |h(iy)| \le C$. The proposition with decay gives $e^{n \operatorname{Re} z}|h(z)| \le C$ for all $n$. For $\operatorname{Re} z > 0$ this forces $h(z) = 0$, and continuity gives $h = 0$ on the imaginary axis too. $\square$

::: mathlib
`PhragmenLindelof.eqOn_right_half_plane_of_superexponential_decay` · `Mathlib.Analysis.Complex.PhragmenLindelof`

The decay hypothesis is `SuperpolynomialDecay atTop expR fun x => ‖f x - g x‖`: the product of `‖f x - g x‖` with each power of `expR x` tends to `0`. The bounds on the imaginary axis are `∃ C, ∀ x : ℝ, ‖f (x * I)‖ ≤ C` and the same for `g`. The conclusion is `EqOn f g {z : ℂ | 0 ≤ z.re}`.

<?decl PhragmenLindelof.eqOn_right_half_plane_of_superexponential_decay?>
:::

### Examples

**Example (The limit 2 is sharp).** Let $f(z) = e^{-iz^2}$ on $Q_{\mathrm{I}}$. For $z = x + iy$, $-iz^2 = 2xy - i(x^2 - y^2)$, so $|f(z)| = e^{2xy}$. On both half axes $xy = 0$, so $|f| = 1$. On the diagonal $z = t(1 + i)$, $|f(z)| = e^{2t^2} = e^{|z|^2}$, which is unbounded. The growth is $\exp(|z|^2)$, of order exactly $2$. So the condition $c < 2$ in the first quadrant proposition cannot be relaxed to $c \le 2$.

**Example (A bounded function on the half plane).** Let $f(z) = 1/(1 + z)$ on $P$. It is holomorphic on $\operatorname{Re} z > -1$, so holomorphic up to the boundary on $P$, and it is bounded by $1$ there because $|1 + z| \ge 1 + \operatorname{Re} z \ge 1$. On the imaginary axis $|f(iy)| = 1/\sqrt{1 + y^2} \le 1$, and $f(x) \to 0$. The proposition with decay gives $|f| \le 1$ on the closed half plane, which is the direct bound.

**Example (The half plane needs a condition on the real axis).** Let $f(z) = e^{z}$ on $P$. Then $|f(iy)| = 1$ for all $y$, and $f$ has growth of order $1$. But $f(x) = e^{x}$ is unbounded on the real axis. So neither half plane proposition applies, and the conclusion $|f| \le 1$ is false. The function $e^{-z}$ has $|e^{-z}| = e^{-\operatorname{Re} z} \le 1$ on $P$, as the propositions say.

**Example (Exponential decay is not sufficient).** Let $h(z) = e^{-z}$ on $P$. It has growth of order $1$, and $|h(iy)| = 1$. On the real axis $e^{x}|h(x)| = 1$ does not tend to $0$, and $e^{2x}|h(x)| = e^{x} \to \infty$. So $h$ does not have superexponential decay, and $h \ne 0$. The uniqueness corollary needs the decay for each $n$.

**Example (Uniqueness fails without the growth condition).** Let $h(z) = \exp(-e^{z})$. For $z = x + iy$, $|h(z)| = \exp(-e^{x}\cos y)$. On the imaginary axis $|h(iy)| = e^{-\cos y} \le e$, and on the real axis $e^{nx}|h(x)| = \exp(nx - e^{x}) \to 0$ for each $n$. But $h \ne 0$. On the line $y = \pi$ in $P$, $|h(x + i\pi)| = \exp(e^{x})$, so $h$ does not have growth of order less than 2, and the corollary does not apply.

### The library around it

The names of this section, with what Mathlib states:

- `PhragmenLindelof.quadrant_I`: under growth of order less than 2 in `Ioi 0 ×ℂ Ioi 0` and the bound `C` on both closed half axes, `‖f z‖ ≤ C` for `0 ≤ z.re` and `0 ≤ z.im`.
- `PhragmenLindelof.quadrant_II`: the same for `Iio 0 ×ℂ Ioi 0`, with the bound on `x ≤ 0` of the real axis and on `0 ≤ x` of the imaginary axis.
- `PhragmenLindelof.quadrant_III`: the same for `Iio 0 ×ℂ Iio 0`, with both half axes on the side `x ≤ 0`.
- `PhragmenLindelof.quadrant_IV`: the same for `Ioi 0 ×ℂ Iio 0`, with the bound on `0 ≤ x` of the real axis and on `x ≤ 0` of the imaginary axis.
- `PhragmenLindelof.right_half_plane_of_tendsto_zero_on_real`: under growth of order less than 2 on `{z | 0 < z.re}`, `f x → 0` along the real axis and `‖f (x * I)‖ ≤ C`, it gives `‖f z‖ ≤ C` for `0 ≤ z.re`.
- `PhragmenLindelof.right_half_plane_of_bounded_on_real`: the same conclusion when `‖f x‖` is only bounded for large real `x`.
- `PhragmenLindelof.eqOn_right_half_plane_of_superexponential_decay`: two functions with growth of order less than 2 on the half plane, bounded on the imaginary axis, whose difference has superexponential decay on the real axis, are equal on `0 ≤ z.re`.

Each quadrant also has a form with $C = 0$ and a uniqueness form, for example `PhragmenLindelof.eqOn_quadrant_I`, which states $f = g$ on the closed quadrant if $f = g$ on both half axes. The growth of a difference is `PhragmenLindelof.isBigO_sub_exp_rpow`.

Common errors of a learner:

- Writing the growth condition with $|\operatorname{Im} z|$ as for a strip. In a quadrant both coordinates go to infinity, so the condition is in terms of $|z|$.
- Forgetting that the half plane results need a condition on the real axis, as the example $e^{z}$ shows.

### Exercises

1. (A) Check that the maps $w \mapsto iw$ and $w \mapsto -w$ send $Q_{\mathrm{I}}$ onto $Q_{\mathrm{II}}$ and $Q_{\mathrm{III}}$, and the two half axes of $Q_{\mathrm{I}}$ onto the half axes of the image.
2. (A) Let $f(z) = e^{iz}$. Show that $|f| \le 1$ on both half axes of $Q_{\mathrm{I}}$ and that $f$ has growth of order less than 2. Compare the bound of the first quadrant proposition with the formula $|e^{i(x + iy)}| = e^{-y}$.
3. (A) Show that $e^{z}$ has growth of order less than 2 on $P$ and that $e^{z^2}$ does not.
4. (B) Let $f$ be holomorphic up to the boundary on the sector $0 < \arg z < \pi/4$, with $|f| \le 1$ on its two boundary rays and growth $\exp(B|z|^c)$ with $c < 4$. Show that $|f| \le 1$ on the sector. Hint: use $z \mapsto z^2$ to reduce to $Q_{\mathrm{I}}$.
5. (B) Let $f$ and $g$ be holomorphic up to the boundary on $Q_{\mathrm{I}}$, both with growth of order less than 2, and let $f = g$ on both half axes. Show that $f = g$ on the closed quadrant.
6. (B) Let $f$ be holomorphic up to the boundary and bounded on $P$, with $|f(iy)| \le 1$ for all $y$. Show that $|f| \le 1$ on $P$.
7. (C) Let $f$ be holomorphic up to the boundary and bounded on $P$, and suppose $f(x) = O(e^{-nx})$ as $x \to \infty$ for each $n$. Show that $f = 0$. Show by an example that the conclusion fails if only $f(x) = O(e^{-x})$.
8. (C) Let $f$ be holomorphic up to the boundary on $P$, with growth of order less than 2, bounded on the imaginary axis, and with $|f(x)| \le e^{-x^2}$ for $x \ge 0$. Show that $f = 0$. The function $e^{-z^2}$ satisfies the bound on the real axis. Find the hypotheses that it does not satisfy.

### Notes and history

The method of the exponential map is the classical proof of the principle for a sector from the principle for a strip. The uniqueness corollary is the step that shows that a function is determined by its values on the real axis under a growth condition.

### Reference

<?reference?>
