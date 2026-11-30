---
title: The divergence theorem on a box
kind: theory
modules:
  - Mathlib.MeasureTheory.Integral.DivergenceTheorem
explains:
  E3: [MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable]
  E1: auto
families: []
requires: [V13, V16, V17, V18.C02, V18.C03, V18.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The divergence theorem on a box

### Overview

Let $f = (f_0, \dots, f_n)$ be a vector field on a box in $\mathbb{R}^{n+1}$. The divergence theorem says that the integral of $\sum_i \partial_i f_i$ over the box is the flux of $f$ through the boundary: for each coordinate $i$, the integral of $f_i$ over the face where $x_i$ is largest, minus the integral over the face where $x_i$ is smallest. In dimension $1$ it is the fundamental theorem of calculus, $\int_a^b f' = f(b) - f(a)$.

The form in Mathlib asks little of $f$. The field must be continuous on the closed box and differentiable at the interior points off a countable set, and the divergence must be integrable. The partial derivatives need not be continuous. The countable exceptional set is the form that complex analysis needs, for a function that is holomorphic off a countable set.

This section proves the theorem in full. The proof uses the integral `GP` of Section 2, a Henstock integral in which the boxes may not be long and thin. For it the divergence theorem needs no integrability. The Bochner integral then agrees with the box integral, and smaller boxes remove the boundary.

### Definitions

Points of $\mathbb{R}^{n+1}$ have the coordinates $x_0, \dots, x_n$, and $\mathbb{R}^{n+1}$ carries the sup norm, as in Section 1. Let $e_0, \dots, e_n$ be the standard basis. Let $E$ be a real Banach space. A vector field is a map $f : \mathbb{R}^{n+1} \to E^{n+1}$ with components $f_i$. For $a \le b$ in $\mathbb{R}^{n+1}$, the closed box is $[a, b] = \prod_i [a_i, b_i]$.

For a coordinate $i$, a number $t$ and a point $y \in \mathbb{R}^n$, let $\iota_i(t, y) \in \mathbb{R}^{n+1}$ be the point with coordinate $t$ at the place $i$ and the coordinates of $y$, in order, at the other places. Let $a^{(i)} \in \mathbb{R}^n$ be $a$ with the coordinate $i$ removed. The map $y \mapsto \iota_i(b_i, y)$ sends the box $[a^{(i)}, b^{(i)}]$ of $\mathbb{R}^n$ onto the upper face of $[a, b]$ normal to $e_i$, and $y \mapsto \iota_i(a_i, y)$ sends it onto the lower face.

**Definition (Flux through the boundary of a box).** Let $f$ be continuous on $[a, b]$. The *flux* of $f$ through the boundary of $[a, b]$ is
$$\Phi_f([a, b]) = \sum_{i = 0}^n \left( \int_{[a^{(i)}, b^{(i)}]} f_i(\iota_i(b_i, y)) \, dy - \int_{[a^{(i)}, b^{(i)}]} f_i(\iota_i(a_i, y)) \, dy \right),$$
with Lebesgue measure on $\mathbb{R}^n$. For $n = 0$ the space $\mathbb{R}^0$ is a point, and $\Phi_f([a, b]) = f(b) - f(a)$.

The integrands are continuous on compact boxes, so the integrals exist. For a box $J$ of Section 1, $\Phi_f(J)$ is the flux through the boundary of $[J]$.

**Definition (Divergence).** Let $f'(x) : \mathbb{R}^{n+1} \to E^{n+1}$ be a continuous linear map. Its *divergence* is
$$\operatorname{div} f'(x) = \sum_{i = 0}^n f'(x)(e_i)_i \in E,$$
the sum of the components $i$ of the images of the vectors $e_i$. When $f'(x)$ is the derivative of $f$ at $x$, this is $\sum_i \partial_i f_i(x)$.

The theorem takes $f'$ on all of $\mathbb{R}^{n+1}$, and its values on the exceptional set are arbitrary.

Recall the integral with the parameters `GP` of Section 2. Let $I$ be a box, $g$ a function on $[I]$ with values in $E$, and $y \in E$. Then $g$ has the *`GP` integral* $y$ on $I$ if for each $\varepsilon > 0$ and each $c \ge 1$ there is a gauge $\delta : [I] \to (0, \infty)$ with the following property. Let $\pi$ be a partition of $I$ into boxes $J$ with tags $t_J$ such that $t_J \in [J]$, $[J]$ lies in the closed ball of radius $\delta(t_J)$ about $t_J$, and the distortion $\sigma(J)$ is at most $c$. Then
$$\Big\| \sum_{J \in \pi} \operatorname{vol}(J) \, g(t_J) - y \Big\| \le \varepsilon.$$
The distortion $\sigma(J)$ of Section 3 is the ratio of the longest edge of $J$ to its shortest edge. Section 1 gives, for each gauge, a partition of this kind whose boxes are homothetic to $I$, so with $\sigma(J) = \sigma(I)$. So for $c \ge \sigma(I)$ the set of admissible partitions is not empty, and the `GP` integral is unique when it exists.

### Theorems and proofs

#### Three lemmas on the flux

The flux $\Phi_f$ is linear in $f$: $\Phi_{f + g} = \Phi_f + \Phi_g$ and $\Phi_{\lambda f} = \lambda \Phi_f$, since each face integral is linear.

**Lemma (Flux of an affine field).** Let $x \in \mathbb{R}^{n+1}$, $v \in E^{n+1}$ and $L : \mathbb{R}^{n+1} \to E^{n+1}$ continuous linear, and let $A(y) = v + L(y - x)$. For each closed box $J$,
$$\Phi_A(J) = \operatorname{vol}(J) \operatorname{div} L.$$

*Proof.* Let $J = [c, d]$. Fix $i$. For $y \in \mathbb{R}^n$, the points $\iota_i(d_i, y)$ and $\iota_i(c_i, y)$ differ by $(d_i - c_i) e_i$. So
$$A_i(\iota_i(d_i, y)) - A_i(\iota_i(c_i, y)) = L\big((d_i - c_i) e_i\big)_i = (d_i - c_i) \, L(e_i)_i,$$
which does not depend on $y$. Its integral over $[c^{(i)}, d^{(i)}]$ is $(d_i - c_i) \prod_{j \ne i} (d_j - c_j) \, L(e_i)_i = \operatorname{vol}(J) \, L(e_i)_i$. The sum over $i$ is $\operatorname{vol}(J) \operatorname{div} L$. $\square$

**Lemma (Additivity of the flux).** Let $f$ be continuous on $[I]$ and let $\pi$ be a partition of $I$. Then $\Phi_f(I) = \sum_{J \in \pi} \Phi_f(J)$.

*Proof.* First consider one cut. Let $J = [c, d] \subseteq [I]$, let $c_k < t < d_k$, and let $J'$ and $J''$ be the parts of $J$ where $x_k \le t$ and where $x_k \ge t$. The terms with $i = k$: the faces of $J'$ normal to $e_k$ are at $x_k = c_k$ and $x_k = t$, and those of $J''$ are at $x_k = t$ and $x_k = d_k$. The two integrals at $x_k = t$ have the same face box and opposite signs, so they cancel, and what remains is the term $k$ of $\Phi_f(J)$. The terms with $i \ne k$: the boxes $J'$ and $J''$ have the same bounds as $J$ in the coordinate $i$, and the face box $[c^{(i)}, d^{(i)}]$ is the union of the face boxes of $J'$ and $J''$, which meet in a null set. So the face integrals add. Hence $\Phi_f(J) = \Phi_f(J') + \Phi_f(J'')$.

Now let $H$ be the finite set of hyperplanes $x_k = t$, where $t$ is the lower or upper bound in the coordinate $k$ of a box of $\pi$. These hyperplanes cut $[I]$ into a grid of closed cells with interior points. Let $C$ be a cell and $p$ an interior point of $C$. Then $p \in J$ for one $J = \prod_k (c_k, d_k] \in \pi$. In each coordinate $k$, the open interval of $C$ contains $p_k \in (c_k, d_k]$ and neither $c_k$ nor $d_k$, so it lies in $(c_k, d_k)$. Hence $C \subseteq [J]$, and $J$ is the only box of $\pi$ with this property, because the boxes of $\pi$ are disjoint. Cutting $[J]$ by the hyperplanes of $H$ that cross its interior, one at a time, the rule for one cut gives $\Phi_f(J) = \sum_{C \subseteq [J]} \Phi_f(C)$. The same holds for $I$. Summing over $J \in \pi$ gives the claim. $\square$

**Lemma (Few boxes share a tag).** Let $\pi$ be a partition of $I$ and $x \in [I]$. At most $2^{n+1}$ boxes $J \in \pi$ satisfy $x \in [J]$.

*Proof.* Let $J = \prod_i (c_i, d_i]$ with $x \in [J]$. For each $i$ put $s_i = 0$ if $c_i < x_i$ and $s_i = 1$ if $c_i = x_i$. For $0 < h < \min_i (d_i - c_i)$, the point $p(h)$ with coordinates $x_i + s_i h$ lies in $J$: if $s_i = 0$ then $c_i < x_i \le d_i$, and if $s_i = 1$ then $c_i < x_i + h < d_i$. If two boxes of $\pi$ had the same vector $s$, then $p(h)$ would lie in both for small $h$, against their disjointness. There are $2^{n+1}$ vectors $s$. $\square$

#### The divergence theorem for the integral `GP`

**Theorem (Divergence theorem for the integral `GP`).** Let $I$ be a box in $\mathbb{R}^{n+1}$, let $f$ be continuous on $[I]$, let $S \subseteq [I]$ be countable, and let $f'(x)$ be continuous linear maps. Assume that at each $x \in [I] \setminus S$ the map $f'(x)$ is the derivative of $f$ within $[I]$:
$$\| f(y) - f(x) - f'(x)(y - x) \| = o(\|y - x\|) \quad \text{for } y \in [I], \ y \to x.$$
Then $x \mapsto \operatorname{div} f'(x)$ has the `GP` integral $\Phi_f(I)$ on $I$.

*Proof.* Fix $\varepsilon > 0$ and $c \ge 1$. Write $S = \{x_1, x_2, \dots\}$, a finite or infinite list. Put $\eta = \varepsilon / \big(4 (n + 1) c \operatorname{vol}(I)\big)$. Define the gauge $\delta$ as follows.

At a point $x \in [I] \setminus S$, choose $\delta(x) > 0$ such that $\|f(y) - f(x) - f'(x)(y - x)\| \le \eta \|y - x\|$ for $y \in [I]$ with $\|y - x\| \le \delta(x)$. Let $J$ be a box with $x \in [J]$, $[J]$ in the closed ball of radius $\delta(x)$ about $x$, and $\sigma(J) \le c$. Let $\ell_0, \dots, \ell_n$ be its edges and $\ell = \max_i \ell_i$. Put $A(y) = f(x) + f'(x)(y - x)$ and $R = f - A$. By linearity and the lemma on affine fields,
$$\Phi_f(J) - \operatorname{vol}(J) \operatorname{div} f'(x) = \Phi_R(J).$$
Two points of $[J]$ are at distance at most $\ell$ in the sup norm, so $\|R(y)\| \le \eta \ell$ on $[J]$, and the same bound holds for each component $R_i$. A face of $J$ normal to $e_i$ has volume $\operatorname{vol}(J) / \ell_i$, and $\ell / \ell_i \le \sigma(J) \le c$. So each of the $2(n + 1)$ face integrals in $\Phi_R(J)$ has norm at most $\eta c \operatorname{vol}(J)$, and
$$\big\| \Phi_f(J) - \operatorname{vol}(J) \operatorname{div} f'(x) \big\| \le 2 (n + 1) c \eta \operatorname{vol}(J) = \frac{\varepsilon \operatorname{vol}(J)}{2 \operatorname{vol}(I)}. \tag{1}$$

At a point $x_k$ of $S$, let $\theta_k = \varepsilon \, 2^{-k-n-4} / (n + 1)$. By continuity of $f$ at $x_k$ within $[I]$, choose $\delta(x_k) \in (0, \frac{1}{2}]$ such that $\|f(y) - f(x_k)\| \le \theta_k$ for $y \in [I]$ with $\|y - x_k\| \le \delta(x_k)$, and such that $\|\operatorname{div} f'(x_k)\| (2 \delta(x_k))^{n+1} \le \varepsilon \, 2^{-k-n-3}$. Let $J$ be a box with $x_k \in [J]$ and $[J]$ in the closed ball of radius $\delta(x_k)$ about $x_k$. Each edge of $J$ is at most $2 \delta(x_k) \le 1$, so each face has volume at most $1$ and $\operatorname{vol}(J) \le (2 \delta(x_k))^{n+1}$. In the term $i$ of $\Phi_f(J)$, write the integrand as $\big(f_i(\iota_i(d_i, y)) - f_i(x_k)\big) - \big(f_i(\iota_i(c_i, y)) - f_i(x_k)\big)$, whose norm is at most $2 \theta_k$. So $\|\Phi_f(J)\| \le 2 (n + 1) \theta_k = \varepsilon \, 2^{-k-n-3}$, and
$$\big\| \Phi_f(J) - \operatorname{vol}(J) \operatorname{div} f'(x_k) \big\| \le \varepsilon \, 2^{-k-n-2}. \tag{2}$$

Let $\pi$ be a partition of $I$ with tags $t_J \in [J]$, subordinate to $\delta$, with $\sigma(J) \le c$ for each $J$. By the lemma on additivity,
$$\Phi_f(I) - \sum_{J \in \pi} \operatorname{vol}(J) \operatorname{div} f'(t_J) = \sum_{J \in \pi} \big( \Phi_f(J) - \operatorname{vol}(J) \operatorname{div} f'(t_J) \big).$$
By (1), the boxes with tags off $S$ contribute at most $\frac{\varepsilon}{2 \operatorname{vol}(I)} \sum_J \operatorname{vol}(J) \le \frac{\varepsilon}{2}$. By the lemma on shared tags, at most $2^{n+1}$ boxes have the tag $x_k$, so by (2) the boxes with tags in $S$ contribute at most $\sum_k 2^{n+1} \varepsilon \, 2^{-k-n-2} = \sum_k \varepsilon \, 2^{-k-1} \le \frac{\varepsilon}{2}$. The total is at most $\varepsilon$. $\square$

The divergence need not be bounded or measurable here. The proof uses two features of `GP`: the tags lie in their boxes, for the lemma on shared tags and (2), and the bound $c$ on the distortion controls the face integrals in (1).

#### The divergence theorem for the Bochner integral

**Theorem (Divergence theorem).** Let $E$ be a real Banach space, $a \le b$ in $\mathbb{R}^{n+1}$, $f : \mathbb{R}^{n+1} \to E^{n+1}$ continuous on $[a, b]$, and $S \subseteq \mathbb{R}^{n+1}$ countable. Let $f'(x) : \mathbb{R}^{n+1} \to E^{n+1}$ be continuous linear maps such that $f'(x)$ is the derivative of $f$ at each point $x$ of the open box $U = \prod_i (a_i, b_i)$ off $S$. If $\operatorname{div} f'$ is integrable on $[a, b]$, then
$$\int_{[a, b]} \operatorname{div} f'(x) \, dx = \sum_{i = 0}^n \left( \int_{[a^{(i)}, b^{(i)}]} f_i(\iota_i(b_i, y)) \, dy - \int_{[a^{(i)}, b^{(i)}]} f_i(\iota_i(a_i, y)) \, dy \right).$$

*Proof.* The right side is $\Phi_f([a, b])$. If $a_i = b_i$ for some $i$, both sides are $0$. The box $[a, b]$ is null, so the left side is $0$. For $j \ne i$, the face box $[a^{(j)}, b^{(j)}]$ has a coordinate of length $0$, so it is null in $\mathbb{R}^n$ and its integrals vanish. For $j = i$, the two integrands $f_i(\iota_i(b_i, y))$ and $f_i(\iota_i(a_i, y))$ are equal.

Now let $a_i < b_i$ for each $i$. First take $a', b'$ with $a_i < a'_i < b'_i < b_i$ for each $i$. The closed box $[a', b']$ lies in $U$. At $x \in [a', b'] \setminus S$, the map $f'(x)$ is the derivative of $f$ at $x$, so also within $[a', b']$, and $f$ is continuous on $[a', b']$. The theorem for the integral `GP`, applied to the box $\prod_i (a'_i, b'_i]$ and the countable set $S \cap [a', b']$, shows that $\operatorname{div} f'$ has the `GP` integral $\Phi_f([a', b'])$. The function $\operatorname{div} f'$ is also Bochner integrable on $[a', b']$, and by Section 2 (`MeasureTheory.IntegrableOn.hasBoxIntegral`) a Bochner integrable function has its Bochner integral as its box integral for each choice of parameters with `bRiemann = false`, such as `GP`. The `GP` integral is unique, so
$$\int_{[a', b']} \operatorname{div} f' = \Phi_f([a', b']). \tag{3}$$

For $k \ge 1$ put $a^k = a + \frac{1}{k + 2} (b - a)$ and $b^k = b - \frac{1}{k + 2} (b - a)$. Then $a < a^k < b^k < b$ in each coordinate, and the boxes $[a^k, b^k]$ increase with union $U$. Apply (3) to $[a^k, b^k]$ and let $k \to \infty$.

On the left, $\int_{[a^k, b^k]} \operatorname{div} f' = \int_{[a, b]} 1_{[a^k, b^k]} \operatorname{div} f'$. The integrands tend to $1_U \operatorname{div} f'$ at each point and are dominated by $\|\operatorname{div} f'\|$, which is integrable on $[a, b]$. By dominated convergence (Chapter 5), the integrals tend to $\int_U \operatorname{div} f'$, which is $\int_{[a, b]} \operatorname{div} f'$, since $[a, b] \setminus U$ is a finite union of null faces.

On the right, fix $i$ and write the upper term of $\Phi_f([a^k, b^k])$ as
$$\int_{[a^{(i)}, b^{(i)}]} 1_{[a^{k(i)}, b^{k(i)}]}(y) \, f_i(\iota_i(b^k_i, y)) \, dy.$$
The points $\iota_i(b^k_i, y)$ lie in $[a, b]$, where $f$ is continuous, so they tend to $\iota_i(b_i, y)$ and the integrand tends to $f_i(\iota_i(b_i, y))$ for each $y$ in the open face box, that is off a null set. The compact box $[a, b]$ gives a bound $\|f\| \le M$ on it, and the constant $M$ is integrable on the bounded face box. Dominated convergence gives the limit $\int_{[a^{(i)}, b^{(i)}]} f_i(\iota_i(b_i, y)) \, dy$. The lower terms are the same. So $\Phi_f([a^k, b^k]) \to \Phi_f([a, b])$, and (3) passes to the limit. $\square$

::: mathlib
`MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable` · `Mathlib.MeasureTheory.Integral.DivergenceTheorem`

The arguments are `a b : Fin (n + 1) → ℝ` with `a ≤ b`, the field `f : (Fin (n + 1) → ℝ) → Fin (n + 1) → E`, the maps `f' x : (Fin (n + 1) → ℝ) →L[ℝ] Fin (n + 1) → E`, and `s` with `s.Countable`. The hypotheses are `ContinuousOn f (Set.Icc a b)`, `HasFDerivAt f (f' x) x` for `x` in `(Set.univ.pi fun i ↦ Set.Ioo (a i) (b i)) \ s`, and the integrability of `fun x ↦ ∑ i, f' x (Pi.single i 1) i` on `Set.Icc a b`. The face box is `Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove)` and the map $\iota_i(t, \cdot)$ is `Fin.insertNth i t`. The space `E` need not be complete: Mathlib defines every Bochner integral with values in an incomplete space as $0$, and the proof starts with this case.

<?decl MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable?>
:::

### Examples

**Example (A field on a rectangle).** Let $n = 1$, $E = \mathbb{R}$ and $f(x, y) = (x y^2, x^2 y)$ on $[0, 1] \times [0, 2]$. The divergence is $y^2 + x^2$, and
$$\int_0^2 \int_0^1 (x^2 + y^2) \, dx \, dy = \int_0^2 \Big( \frac{1}{3} + y^2 \Big) dy = \frac{2}{3} + \frac{8}{3} = \frac{10}{3}.$$
The faces normal to $e_0$ give $\int_0^2 (1 \cdot y^2 - 0) \, dy = \frac{8}{3}$, and the faces normal to $e_1$ give $\int_0^1 (2 x^2 - 0) \, dx = \frac{2}{3}$. The flux is $\frac{10}{3}$.

**Example (Cauchy's theorem for a rectangle).** Let $g : \mathbb{C} \to E$, with $E$ a complex Banach space, be continuous on a rectangle $R = [a_0, b_0] \times [a_1, b_1]$ and complex differentiable at the interior points off a countable set. Apply the theorem to the field $f = (i g, -g)$ on $\mathbb{R}^2 = \mathbb{C}$. Off the exceptional set, the equation of Cauchy and Riemann $\partial_y g = i \, \partial_x g$ gives $\operatorname{div} f' = i \, \partial_x g - \partial_y g = 0$; put $f' = 0$ on the exceptional set. The flux is
$$i \int_{a_1}^{b_1} \big( g(b_0 + i y) - g(a_0 + i y) \big) dy - \int_{a_0}^{b_0} \big( g(x + i b_1) - g(x + i a_1) \big) dx,$$
which is the integral of $g(z) \, dz$ along the boundary of $R$, counterclockwise. So this integral is $0$. Mathlib derives it from the divergence theorem as `Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable`.

**Example (An uncountable exceptional set).** Let $n = 0$ and let $f$ be the Cantor function on $[0, 1]$. It is continuous, and its derivative is $0$ off the Cantor set $K$, which is null. So $\operatorname{div} f' = 0$ almost everywhere if $f' = 0$ on $K$, and its integral is $0$, while $f(1) - f(0) = 1$. The theorem fails, since $K$ is not countable.

### The library around it

The variant `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'` takes the components $f_i : \mathbb{R}^{n+1} \to E$ and their derivatives one by one. The variant `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable_of_equiv` transports the theorem along a linear equivalence with $\mathbb{R}^{n+1}$ that preserves the order and the volume. It gives the case $n = 0$ on $\mathbb{R}$, `MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le`, which is the fundamental theorem of calculus with a countable exceptional set, and the case of $\mathbb{R} \times \mathbb{R}$, `MeasureTheory.integral2_divergence_prod_of_hasFDerivAt_off_countable`, which is the theorem of Green on a rectangle with iterated interval integrals. Chapter 8 lists these forms with the other integrals of geometry.

The theorem for the integral `GP` is `BoxIntegral.hasIntegral_GP_divergence_of_forall_hasDerivWithinAt` in `Mathlib.Analysis.BoxIntegral.DivergenceTheorem`, with the form `BoxIntegral.hasIntegral_GP_pderiv` for one partial derivative. Mathlib proves it with the test `BoxIntegral.HasIntegral.of_bRiemann_eq_false_of_forall_isLittleO` of Section 2. The local estimate (1) is `BoxIntegral.norm_volume_sub_integral_face_upper_sub_lower_smul_le`.

### Exercises

1. (A) Let $f(x) = x$ on $\mathbb{R}^3$, so $f_i(x) = x_i$. Check the theorem on $[0, 1]^3$: the divergence is $3$ and each pair of faces gives $1$.
2. (A) Let $n = 0$ and $f = 1_{(0, \infty)}$ on $[-1, 1]$. Show that $f$ has the derivative $0$ off $\{0\}$ and that $f(1) - f(-1) = 1$. Which hypothesis of the theorem fails?
3. (B) Show that the bound $2^{n+1}$ in the lemma on shared tags is attained: give a partition of $(-1, 1]^{n+1}$ with $2^{n+1}$ boxes whose closures contain $0$.
4. (B) Let $u, v : \mathbb{R}^{n+1} \to \mathbb{R}$ be continuously differentiable. Apply the theorem to the field with $f_i = u v$ and $f_j = 0$ for $j \ne i$ to prove the rule of integration by parts on a box: $\int_{[a, b]} u \, \partial_i v = \Phi - \int_{[a, b]} v \, \partial_i u$, where $\Phi$ is the difference of the integrals of $u v$ over the two faces normal to $e_i$.
5. (C) Prove the case $n = 0$ of the theorem for the integral `GP` directly: if $f$ is continuous on $[a, b]$ and has a derivative $f'$ within $[a, b]$ off a countable set, then for each $\varepsilon > 0$ there is a gauge $\delta$ such that every tagged partition subordinate to $\delta$ has Riemann sum of $f'$ within $\varepsilon$ of $f(b) - f(a)$.

### Notes and history

The theorem goes back to Lagrange, Gauss, Green and Ostrogradsky, in the first half of the nineteenth century. The classical proofs need continuous partial derivatives, so that the divergence is Riemann integrable and Fubini's theorem applies. The integral of Henstock and Kurzweil integrates every derivative on an interval, and its versions in several variables give the divergence theorem for fields that are only differentiable, as in the work of Jean Mawhin and of Washek Pfeffer. In Mathlib, the integration parameter `GP` exists for this purpose.

### Reference

<?reference?>
