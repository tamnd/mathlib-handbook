---
title: Homogeneous functions and Euler's identity
kind: theory
modules:
  - Mathlib.Analysis.Calculus.LineDeriv.Basic
explains:
  E3: [HasFDerivAt.apply_self_eq_smul_of_eventuallyEq, HasFDerivAt.apply_self_eq_smul_of_homogeneous, HasFDerivAt.apply_self_eq_nsmul_of_homogeneous]
  E2: []
  E1: auto
families: []
requires: [V07, V13, V15.C03]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Homogeneous functions and Euler's identity

### Overview

A polynomial in which every monomial has degree $k$ satisfies $f(tx) = t^k f(x)$. Euler's identity reads the degree from the derivative: $Df(x)x = k f(x)$. The derivative is taken at $x$ and applied to the vector $x$ itself, which is the derivative of $f$ along the ray through $x$. This section proves the identity in three forms of increasing generality, gives a converse for positively homogeneous functions, and shows that a homogeneous function of degree $1$ that is differentiable at $0$ is linear. The only tools are the definition of the derivative of Section 1 and the derivative of one variable of Volume 15, Chapter 3.

Throughout, $E$ and $F$ are normed spaces over $\mathbb{K}$, where $\mathbb{K}$ is $\mathbb{R}$ or $\mathbb{C}$.

### Definitions

**Definition (Homogeneous function).** Let $k \in \mathbb{N}$. A map $f : E \to F$ is *homogeneous of degree $k$* if $f(ty) = t^k f(y)$ for all $t \in \mathbb{K}$ and $y \in E$. More generally, for a function $w : \mathbb{K} \to \mathbb{K}$, the map $f$ is *homogeneous with factor $w$* if $f(ty) = w(t) f(y)$ for all $t$ and $y$.

A real map $f : E \to F$ is *positively homogeneous of degree $\alpha \in \mathbb{R}$* if $f(ty) = t^\alpha f(y)$ for all $t > 0$ and $y \in E$.

The motivation is the scaling of physical and geometric quantities: an area scales with the square of a length, a volume with the cube, and a norm with the first power. The first properties are these.

- A homogeneous map of degree $k \ge 1$ has $f(0) = 0$: put $t = 0$, so $f(0) = 0^k f(y) = 0$.
- Sums and scalar multiples of maps homogeneous of degree $k$ are homogeneous of degree $k$.
- If $f : E \to \mathbb{K}$ is homogeneous of degree $k$ and $g : E \to F$ of degree $m$, then $y \mapsto f(y)g(y)$ is homogeneous of degree $k + m$.
- A norm is homogeneous with factor $w(t) = |t|$, and it is positively homogeneous of degree $1$.

### Theorems and proofs

**Lemma (The derivative along a ray).** Let $x \in E$, $t_0 \in \mathbb{K}$, and let $f$ be differentiable at $t_0 x$. Then the map $\varphi(t) = f(tx)$ of one variable has the derivative $Df(t_0 x)x$ at $t_0$.

*Proof.* Let $L = Df(t_0 x)$ and $r(h) = f(t_0 x + h) - f(t_0 x) - Lh$, so $r(h) = o(\|h\|)$. For $s \in \mathbb{K}$,
$$\varphi(t_0 + s) = f(t_0 x + sx) = \varphi(t_0) + s\,Lx + r(sx).$$
If $x = 0$, then $r(sx) = r(0) = 0$. If $x \neq 0$ and $s \neq 0$, then $\|r(sx)\|/|s| = \|x\| \cdot \|r(sx)\|/\|sx\|$, and this tends to $0$ as $s \to 0$ because $sx \to 0$. In both cases $\big(\varphi(t_0 + s) - \varphi(t_0)\big)/s \to Lx$. $\square$

**Theorem (Euler's identity, local form).** Let $f : E \to F$ have the derivative $L$ at $x$. Let $w : \mathbb{K} \to \mathbb{K}$ have the derivative $w'$ at $1$, and assume that $f(tx) = w(t) f(x)$ for all $t$ in a neighbourhood of $1$. Then
$$Lx = w' f(x).$$

*Proof.* By the lemma with $t_0 = 1$, the map $\varphi(t) = f(tx)$ has the derivative $Lx$ at $1$. The map $\psi(t) = w(t) f(x)$ has the derivative $w' f(x)$ at $1$, because $\big(\psi(1 + s) - \psi(1)\big)/s = \frac{w(1 + s) - w(1)}{s} f(x)$. By hypothesis $\varphi = \psi$ on a neighbourhood of $1$, so the slopes of $\varphi$ and $\psi$ at $1$ agree for small $s \neq 0$, and $\varphi$ also has the derivative $w' f(x)$ at $1$. The derivative of one variable is unique (Volume 15, Chapter 3), so $Lx = w' f(x)$. $\square$

::: mathlib
`HasFDerivAt.apply_self_eq_smul_of_eventuallyEq` · `Mathlib.Analysis.Calculus.LineDeriv.Basic`

From `hf : HasFDerivAt f L x`, `hw : HasDerivAt w w' 1` and `(fun t ↦ f (t • x)) =ᶠ[𝓝 1] fun t ↦ w t • f x`, it gives `L x = w' • f x`. The proof is the one of the text: `HasFDerivAt.comp_hasDerivAt` gives the derivative along the ray, and `HasDerivAt.congr_of_eventuallyEq` with `HasDerivAt.unique` ends it.

<?decl HasFDerivAt.apply_self_eq_smul_of_eventuallyEq?>
:::

The local hypothesis is what makes the theorem apply to positively homogeneous maps: only the values $t$ near $1$ enter, and they are positive.

**Theorem (Euler's identity with a factor).** Let $f : E \to F$ be homogeneous with factor $w$, let $w$ have the derivative $w'$ at $1$, and let $f$ have the derivative $L$ at $x$. Then $Lx = w' f(x)$.

*Proof.* The hypothesis $f(tx) = w(t) f(x)$ holds for all $t$, so in particular on a neighbourhood of $1$. Apply the local form. $\square$

::: mathlib
`HasFDerivAt.apply_self_eq_smul_of_homogeneous` · `Mathlib.Analysis.Calculus.LineDeriv.Basic`

The hypotheses are `HasFDerivAt f L x`, `HasDerivAt w w' 1` and `∀ t y, f (t • y) = w t • f y`, and the conclusion is `L x = w' • f x`. It is the local form applied to `Filter.Eventually.of_forall`.

<?decl HasFDerivAt.apply_self_eq_smul_of_homogeneous?>
:::

**Theorem (Euler's identity for degree $k$).** Let $f : E \to F$ be homogeneous of degree $k \in \mathbb{N}$, and let $f$ have the derivative $L$ at $x$. Then $Lx = k f(x)$.

*Proof.* Take $w(t) = t^k$. Its derivative at $1$ is $k \cdot 1^{k - 1} = k$ for $k \ge 1$, and $0 = k$ for $k = 0$. Apply the theorem with a factor. $\square$

::: mathlib
`HasFDerivAt.apply_self_eq_nsmul_of_homogeneous` · `Mathlib.Analysis.Calculus.LineDeriv.Basic`

From `HasFDerivAt f L x` and `∀ (t : 𝕜) y, f (t • y) = t ^ k • f y` it gives `L x = k • f x`, with `k : ℕ` acting by scalar multiplication of a natural number. The derivative of `t ^ k` comes from `hasDerivAt_pow`.

<?decl HasFDerivAt.apply_self_eq_nsmul_of_homogeneous?>
:::

**Corollary (Positive homogeneity).** Let $E$, $F$ be real, let $f$ be positively homogeneous of degree $\alpha \in \mathbb{R}$, and let $f$ be differentiable at $x$. Then $Df(x)x = \alpha f(x)$.

*Proof.* Let $w(t) = t^\alpha$ for $t > 0$ and $w(t) = 0$ for $t \le 0$. On the neighbourhood $(0, \infty)$ of $1$, $f(tx) = w(t)f(x)$, and $w$ has the derivative $\alpha$ at $1$ by Volume 15. Apply the local form. $\square$

**Theorem (A converse).** Let $E$, $F$ be real, $\alpha \in \mathbb{R}$, and let $f : E \to F$ be differentiable at each point of $E \setminus \{0\}$ with $Df(y)y = \alpha f(y)$ for all $y \neq 0$. Then $f(ty) = t^\alpha f(y)$ for all $t > 0$ and $y \neq 0$.

*Proof.* Fix $y \neq 0$ and let $g(t) = t^{-\alpha} f(ty)$ for $t > 0$. For $t > 0$ the point $ty$ is not $0$, so the lemma gives the derivative $Df(ty)y$ of $t \mapsto f(ty)$ at $t$. The product rule of one variable gives
$$g'(t) = -\alpha t^{-\alpha - 1} f(ty) + t^{-\alpha} Df(ty)y = t^{-\alpha - 1}\big(Df(ty)(ty) - \alpha f(ty)\big) = 0,$$
where the middle step uses the linearity $t\,Df(ty)y = Df(ty)(ty)$. A map on the interval $(0, \infty)$ with derivative $0$ is constant. For a real $F$ this is the mean value theorem of Volume 15, Chapter 3. For a general $F$ apply it to $\ell \circ g$ for each $\ell \in L(F, \mathbb{R})$, and use the theorem of Hahn-Banach of Volume 16, which separates the points of $F$. So $g(t) = g(1) = f(y)$, which is the claim. $\square$

**Theorem (Degree one and differentiability at $0$).** Let $f : E \to F$ be homogeneous of degree $1$ and differentiable at $0$. Then $f = Df(0)$. In particular $f$ is linear.

*Proof.* By the first property, $f(0) = 0$. Let $L = Df(0)$, $y \in E$, and $s \in \mathbb{K}$ with $s \neq 0$. Then $s f(y) = f(sy) = L(sy) + r(sy)$, so
$$f(y) - Ly = \frac{r(sy)}{s}.$$
The left side does not depend on $s$. As in the proof of the lemma, the right side tends to $0$ as $s \to 0$. So $f(y) = Ly$. $\square$

### Examples

**Example (A cubic polynomial).** Let $f(x, y) = x^2 y + y^3$ on $\mathbb{R}^2$. It is homogeneous of degree $3$. The partial derivatives are $\partial_1 f = 2xy$ and $\partial_2 f = x^2 + 3y^2$, so
$$Df(x, y)(x, y) = 2xy \cdot x + (x^2 + 3y^2)y = 3x^2 y + 3y^3 = 3f(x, y).$$
At $(1, 2)$, Exercise 1 of Section 1 gives $Df(1, 2)(h, k) = 4h + 13k$, and $4 + 26 = 30 = 3 \cdot 10 = 3f(1, 2)$.

**Example (The determinant).** On $M_n(\mathbb{R})$, $\det(tX) = t^n \det X$, so $\det$ is homogeneous of degree $n$. It is a polynomial in the entries, so it is differentiable, and Euler's identity gives $D\!\det(X)X = n\det X$. At $X = I$ this reads $D\!\det(I)I = n$. This agrees with the formula $D\!\det(I)H = \operatorname{tr} H$, because $\operatorname{tr} I = n$.

**Example (The Euclidean norm).** Let $E$ be a real inner product space and $f(x) = \|x\|$. The norm is homogeneous with factor $w(t) = |t|$, and $w$ has the derivative $1$ at $1$. At $x \neq 0$ the norm is differentiable with $Df(x)h = \langle x, h\rangle/\|x\|$ (Chapter 2). Euler's identity gives $Df(x)x = \|x\|$, and indeed $\langle x, x\rangle/\|x\| = \|x\|$. More generally, $x \mapsto \|x\|^\alpha$ is positively homogeneous of degree $\alpha$, so $D(\|\cdot\|^\alpha)(x)x = \alpha\|x\|^\alpha$ at each $x \neq 0$.

**Counterexample (Homogeneous of degree one, not differentiable).** Let $f(x, y) = \frac{x^3}{x^2 + y^2}$ for $(x, y) \neq 0$ and $f(0, 0) = 0$. Then $f(tx, ty) = t f(x, y)$ for all real $t$, so $f$ is homogeneous of degree $1$. It is not linear: $f(1, 0) = 1$, $f(0, 1) = 0$ and $f(1, 1) = \frac12 \neq 1 + 0$. By the last theorem, $f$ is not differentiable at $0$. All directional derivatives exist at $0$, with $\partial_v f(0) = f(v)$, so this is one more map with all directional derivatives and no derivative.

**Counterexample (The local form is needed).** Let $f(x) = x^2$ for $x \ge 0$ and $f(x) = 0$ for $x < 0$, on $\mathbb{R}$. It is differentiable and positively homogeneous of degree $2$. It is not homogeneous with any factor $w$: the equation $f(tx) = w(t) f(x)$ with $t = -1$ gives $0 = f(-1) = w(-1) f(1) = w(-1)$ and $1 = f(1) = w(-1) f(-1) = 0$. So only the local form applies. At $x = 3$ it gives $f'(3) \cdot 3 = 6 \cdot 3 = 18 = 2 f(3)$, as it should.

### The library around it

The three theorems sit in `Mathlib.Analysis.Calculus.LineDeriv.Basic` next to the line derivative of Section 2, because $Df(x)x$ is the line derivative of $f$ at $x$ in the direction $x$: `HasFDerivAt.hasLineDerivAt` turns the hypothesis into `HasLineDerivAt 𝕜 f (L x) x x`. The scalar field `𝕜` is any nontrivially normed field, so the same statements hold over $\mathbb{C}$, where a homogeneous polynomial of degree $k$ in $z_1, \dots, z_n$ satisfies $\sum_j z_j\,\partial_j f = k f$. The converse and the theorem on degree one are not stated in this form in the library. The converse is a short argument with `is_const_of_deriv_eq_zero`, and the degree one theorem follows from the uniqueness of limits.

The factor `w` is a function `𝕜 → 𝕜` with a derivative at $1$, so the theorem also covers the norm, with `w = fun t => ‖t‖` over $\mathbb{R}$, and positively homogeneous maps through the local form with `Filter.EventuallyEq`.

Common errors of a learner:

- Writing $Df(x)$ in place of $Df(x)x$. The identity concerns the value of the derivative on the vector $x$, not the derivative itself.
- Applying the degree $k$ form to a positively homogeneous map, such as a norm or $|x|^{3/2}$. The hypothesis `∀ t y` fails for negative `t`, and the local form is the right one.
- Expecting Euler's identity at $0$ to say something. At $x = 0$ both sides are $0$ for $k \ge 1$.

### Exercises

1. (A) Check Euler's identity for $f(x, y, z) = xyz + x^3 - 2y^2 z$ at the point $(1, 1, 1)$.
2. (A) Let $f$ be homogeneous of degree $k \ge 2$ and differentiable at $0$. Show that $Df(0) = 0$.
3. (B) Let $f(x, y) = \sqrt{x^2 + y^2}\,\big(x^2 - y^2\big)$. Find its degree of positive homogeneity and check the corollary at $(1, 1)$ and at $(3, 4)$.
4. (B) Prove the local form of Euler's identity in the case $f : \mathbb{R} \to \mathbb{R}$ directly: if $f(tx) = t^\alpha f(x)$ for $t$ near $1$ and $f$ is differentiable at $x$, then $x f'(x) = \alpha f(x)$.
5. (B) Let $f : E \to F$ be real, with $f(ty) = |t| f(y)$ for all $t \in \mathbb{R}$ and $y \in E$, and let $f$ be differentiable at $0$. Show that $f = 0$. Deduce that a norm on $E \neq \{0\}$ is not differentiable at $0$.
6. (B) Let $f$ be homogeneous of degree $k$ and differentiable. Show that $\partial_j f$ is homogeneous of degree $k - 1$ for $k \ge 1$. Hint: differentiate $f(tx) = t^k f(x)$ in $x$.
7. (C) Let $f : \mathbb{R}^n \setminus \{0\} \to \mathbb{R}$ be differentiable with $\sum_j x_j\,\partial_j f(x) = 0$ for all $x \neq 0$. Show that $f$ is constant on each open ray from $0$. Show that $f$ need not be constant on $\mathbb{R}^n \setminus \{0\}$.
8. (C) Let $p$ be a real polynomial on $\mathbb{R}^n$ with $\sum_j x_j\,\partial_j p(x) = k\,p(x)$ for all $x$. Show that $p$ is homogeneous of degree $k$. Hint: write $p = \sum_m p_m$ with $p_m$ homogeneous of degree $m$, and apply Euler's identity to each $p_m$.

### Notes and history

The identity carries the name of Leonhard Euler, who used it for homogeneous functions in his work on the calculus. It appears in thermodynamics, where extensive quantities are homogeneous of degree $1$ in the amounts of substance, and in economics, where a production function homogeneous of degree $1$ is paid out exactly by the marginal products. In Mathlib the identity is a consequence of the line derivative along the ray through $x$.

### Reference

<?reference?>
