---
title: The oriented Euclidean plane
kind: theory
modules:
  - Mathlib.Analysis.InnerProductSpace.TwoDim
explains:
  E2: [Orientation.kahler, Orientation.basisRightAngleRotation, Orientation.rightAngleRotation_rightAngleRotation, Complex.areaForm, Complex.rightAngleRotation, Complex.kahler, Orientation.areaForm_map_complex, Orientation.rightAngleRotation_map_complex, Orientation.kahler_map_complex, Orientation.kahler_mul, Orientation.nonneg_inner_and_areaForm_eq_zero_iff_sameRay]
  E1: auto
lower:
  Orientation.kahler: "the pair of Orientation.areaForm and the inner product as one complex number, a packaging of two forms of Section 6"
  Orientation.basisRightAngleRotation: "the basis of a nonzero vector and its rotation, a direct consequence of Orientation.inner_rightAngleRotation_self"
  Orientation.rightAngleRotation_rightAngleRotation: "the identity J squared equals minus one, a two line computation in a positive orthonormal basis"
  Complex.areaForm: "the formula for Orientation.areaForm in the model case of the complex plane"
  Complex.rightAngleRotation: "the formula for Orientation.rightAngleRotation in the model case of the complex plane"
  Complex.kahler: "the formula for Orientation.kahler in the model case of the complex plane"
  Orientation.areaForm_map_complex: "the transport of Complex.areaForm along an isometry to the complex plane"
  Orientation.rightAngleRotation_map_complex: "the transport of Complex.rightAngleRotation along an isometry to the complex plane"
  Orientation.kahler_map_complex: "the transport of Complex.kahler along an isometry to the complex plane"
  Orientation.kahler_mul: "an identity of complex numbers moved to the plane with Orientation.kahler_map_complex"
  Orientation.nonneg_inner_and_areaForm_eq_zero_iff_sameRay: "a criterion for SameRay proved in the complex model with Orientation.kahler_map_complex"
families: []
requires: [V07, V08, V13, V16.C01, V16.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The oriented Euclidean plane

### Overview

Section 6 of this chapter defines three objects on an oriented real inner product space $E$ of dimension $2$: the area form $\omega$, the right angle rotation $J$ and the Kähler form $\kappa$. This section proves their main properties. The method is one idea: each oriented plane is a copy of $\mathbb{C}$.

Choose a positive orthonormal basis $(e_1, e_2)$ of $E$. The map $\varphi(x_1 e_1 + x_2 e_2) = x_1 + x_2 i$ is an isometry onto $\mathbb{C}$, and it sends the orientation of $E$ to the standard orientation of $\mathbb{C}$. Under $\varphi$, the area form becomes $\mathrm{Im}(\bar w z)$, the rotation becomes multiplication by $i$, and the Kähler form becomes $\bar w z$. An identity of complex numbers then gives an identity in $E$. The identity $J^2 = -1$ is $i^2 = -1$, and the product formula for $\kappa$ is $(\bar \xi \alpha)(\bar \alpha \eta) = |\alpha|^2 \bar \xi \eta$.

The last result describes when two vectors point in the same direction: exactly when their inner product is nonnegative and their area form is zero.

### Definitions

In this section, $E$ is a real inner product space of dimension $2$ with an orientation $o$. Section 6 defines the area form $\omega(x, y)$, the volume form of $o$ as a bilinear map, and the rotation $J$, the linear isometry with $\langle J x, y \rangle = \omega(x, y)$ for all $x, y$.

**Definition (Kähler form).** The Kähler form of $o$ is the real bilinear map $\kappa : E \times E \to \mathbb{C}$ with
$$\kappa(x, y) = \langle x, y \rangle + \omega(x, y) \, i.$$

The Kähler form puts the two real forms of the plane into one complex number. Its real part measures the projection of $y$ on $x$, and its imaginary part measures the signed area of the parallelogram on $x$ and $y$. The argument of $\kappa(x, y)$ is the oriented angle from $x$ to $y$, a subject of Volume 22.

::: mathlib
`Orientation.kahler` · `Mathlib.Analysis.InnerProductSpace.TwoDim`

The definition has the type `E →ₗ[ℝ] E →ₗ[ℝ] ℂ` and needs the instance `Fact (Module.finrank ℝ E = 2)`. The formula of the definition is the lemma `Orientation.kahler_apply_apply`.

<?decl Orientation.kahler?>
:::

**Definition (the basis of a vector and its rotation).** For $x \in E$ with $x \ne 0$, the pair $(x, J x)$ is a basis of $E$. The proposition on this basis below proves the claim.

This basis is the natural frame of the plane at $x$. It is orthogonal, and its two vectors have the same length.

::: mathlib
`Orientation.basisRightAngleRotation` · `Mathlib.Analysis.InnerProductSpace.TwoDim`

The definition takes the orientation `o`, the vector `x` and a proof of `x ≠ 0`, and returns a `Module.Basis (Fin 2) ℝ E`. Its value is the pair `![x, o.rightAngleRotation x]`, the lemma `Orientation.coe_basisRightAngleRotation`.

<?decl Orientation.basisRightAngleRotation?>
:::

The model case is $E = \mathbb{C}$ with the standard orientation, the orientation of the basis $(1, i)$. The basis $(1, i)$ is orthonormal for the inner product $\langle w, z \rangle = \mathrm{Re}(\bar w z)$.

### Theorems and proofs

**Lemma (coordinates in a positive orthonormal basis).** Let $(e_1, e_2)$ be a positive orthonormal basis of $E$, and write $x = x_1 e_1 + x_2 e_2$ and $y = y_1 e_1 + y_2 e_2$. Then
$$\omega(x, y) = x_1 y_2 - x_2 y_1, \qquad J x = -x_2 e_1 + x_1 e_2, \qquad \kappa(x, y) = \overline{(x_1 + x_2 i)} \, (y_1 + y_2 i).$$

*Proof.* By Section 6, the volume form is the determinant in a positive orthonormal basis, so $\omega(x, y) = \det \begin{pmatrix} x_1 & y_1 \\ x_2 & y_2 \end{pmatrix} = x_1 y_2 - x_2 y_1$. Let $u = -x_2 e_1 + x_1 e_2$. Then $\langle u, y \rangle = -x_2 y_1 + x_1 y_2 = \omega(x, y)$ for each $y$, so $\langle J x - u, y \rangle = 0$ for each $y$, and $J x = u$. Last, $(x_1 - x_2 i)(y_1 + y_2 i) = (x_1 y_1 + x_2 y_2) + (x_1 y_2 - x_2 y_1) i$, and this is $\langle x, y \rangle + \omega(x, y) i$. $\square$

A positive orthonormal basis exists. Take any orthonormal basis, and if it is negative, replace $e_2$ by $-e_2$. The library does this with `OrthonormalBasis.adjustToOrientation`.

**Proposition (the model plane).** On $\mathbb{C}$ with the standard orientation, for all $w, z \in \mathbb{C}$,
$$\omega(w, z) = \mathrm{Im}(\bar w z), \qquad J z = i z, \qquad \kappa(w, z) = \bar w z.$$

*Proof.* Apply the lemma to the positive orthonormal basis $(1, i)$, with $w = w_1 + w_2 i$ and $z = z_1 + z_2 i$. The lemma gives $\kappa(w, z) = \bar w z$, and $\omega(w, z)$ is its imaginary part. It also gives $J z = -z_2 + z_1 i$, and $i z = i z_1 - z_2$ is the same number. $\square$

::: mathlib
`Complex.kahler` · `Mathlib.Analysis.InnerProductSpace.TwoDim`

The three lemmas `Complex.areaForm`, `Complex.rightAngleRotation` and `Complex.kahler` state the three formulas for `Complex.orientation`. The library writes the Kähler form as `z * conj w`, the same number as $\bar w z$.

<?decl Complex.kahler?>
:::

**Proposition (transport to the complex plane).** Let $f : E \to \mathbb{C}$ be a linear isometric equivalence that sends $o$ to the standard orientation of $\mathbb{C}$. Then for all $x, y \in E$,
$$\omega(x, y) = \mathrm{Im}\big(\overline{f x} \, f y\big), \qquad f(J x) = i \, f x, \qquad \kappa(x, y) = \overline{f x} \, f y.$$

*Proof.* Let $(e_1, e_2)$ be a positive orthonormal basis of $E$. Then $(f e_1, f e_2)$ is a positive orthonormal basis of $\mathbb{C}$, because $f$ preserves the inner product and sends $o$ to the standard orientation. The coordinates of $f x$ in this basis are the coordinates $x_1, x_2$ of $x$ in $(e_1, e_2)$. So the lemma gives the same numbers $\omega(x, y)$ and $\kappa(x, y)$ in $E$ and $\omega(f x, f y)$ and $\kappa(f x, f y)$ in $\mathbb{C}$, and it gives $f(J x) = J(f x)$. The model plane gives the formulas. $\square$

::: mathlib
`Orientation.kahler_map_complex` · `Mathlib.Analysis.InnerProductSpace.TwoDim`

The hypothesis on $f$ is `Orientation.map (Fin 2) f.toLinearEquiv o = Complex.orientation` for `f : E ≃ₗᵢ[ℝ] ℂ`. The companions are `Orientation.areaForm_map_complex` and `Orientation.rightAngleRotation_map_complex`. The proofs of the next results in the library use these three lemmas.

<?decl Orientation.kahler_map_complex?>
:::

**Proposition (the square of the rotation).** For each $x \in E$, $J(J x) = -x$.

*Proof.* Choose a positive orthonormal basis and write $x = x_1 e_1 + x_2 e_2$. By the lemma, $J x = -x_2 e_1 + x_1 e_2$. Apply the lemma again to the coordinates $(-x_2, x_1)$: $J(J x) = -x_1 e_1 - x_2 e_2 = -x$. $\square$

In the model plane, the statement is $i \cdot i z = -z$. The library states it as `Orientation.rightAngleRotation_rightAngleRotation`.

**Proposition (the basis of a vector and its rotation).** Let $x \ne 0$. Then $\langle x, J x \rangle = 0$, $\lVert J x \rVert = \lVert x \rVert$ and $\omega(x, J x) = \lVert x \rVert^2 > 0$. So $(x, J x)$ is an orthogonal basis of $E$, and it is positive.

*Proof.* By the definition of $J$, $\langle J x, x \rangle = \omega(x, x) = 0$, since $\omega$ is alternating. The map $J$ is an isometry, so $\lVert J x \rVert = \lVert x \rVert$. Also $\omega(x, J x) = \langle J x, J x \rangle = \lVert x \rVert^2$. Two nonzero orthogonal vectors are linearly independent, and $E$ has dimension $2$, so they form a basis. Its area form is positive, so it has the orientation $o$. $\square$

**Proposition (product formula for the Kähler form).** For all $a, x, y \in E$,
$$\kappa(x, a) \, \kappa(a, y) = \lVert a \rVert^2 \, \kappa(x, y).$$

*Proof.* Choose $f$ as in the transport proposition, from a positive orthonormal basis. Put $\xi = f x$, $\alpha = f a$ and $\eta = f y$. Then $\kappa(x, a) \kappa(a, y) = (\bar \xi \alpha)(\bar \alpha \eta) = |\alpha|^2 \bar \xi \eta$. Since $f$ is an isometry, $|\alpha| = \lVert a \rVert$, and $\bar \xi \eta = \kappa(x, y)$. $\square$

With $a = x$ and $y = x$, the formula gives $|\kappa(x, a)|^2 = \lVert x \rVert^2 \lVert a \rVert^2$, that is, $\langle x, a \rangle^2 + \omega(x, a)^2 = \lVert x \rVert^2 \lVert a \rVert^2$. This is the identity `Orientation.inner_sq_add_areaForm_sq` of Section 6.

::: mathlib
`Orientation.kahler_mul` · `Mathlib.Analysis.InnerProductSpace.TwoDim`

The statement is `o.kahler x a * o.kahler a y = ‖a‖ ^ 2 * o.kahler x y`, with the real number `‖a‖ ^ 2` cast to `ℂ`.

<?decl Orientation.kahler_mul?>
:::

**Theorem (vectors on the same ray).** For $x, y \in E$, the following are equivalent:

1. $\langle x, y \rangle \ge 0$ and $\omega(x, y) = 0$;
2. $x$ and $y$ are on the same ray: $x = 0$, or $y = 0$, or $r x = s y$ for some reals $r, s > 0$.

*Proof.* Choose $f$ as in the transport proposition, and put $\xi = f x$ and $\eta = f y$. Then condition 1 says that $\bar \xi \eta$ is a real number $c \ge 0$. A linear isomorphism preserves condition 2 in both directions, so it is enough to prove the claim for $\xi$ and $\eta$ in $\mathbb{C}$. If $\xi = 0$ or $\eta = 0$, both conditions hold. Let $\xi \ne 0$ and $\eta \ne 0$. Assume condition 1. Then $c = |\bar \xi \eta| = |\xi| |\eta| > 0$. Multiply $\bar \xi \eta = c$ by $\xi$: $|\xi|^2 \eta = c \, \xi$, which is condition 2 with $r = c$ and $s = |\xi|^2$. Conversely, if $r \xi = s \eta$ with $r, s > 0$, then $\bar \xi \eta = (r / s) |\xi|^2$, a real number $\ge 0$. $\square$

Both parts of condition 1 are needed. The counterexamples below show it.

::: mathlib
`Orientation.nonneg_inner_and_areaForm_eq_zero_iff_sameRay` · `Mathlib.Analysis.InnerProductSpace.TwoDim`

The statement is `0 ≤ ⟪x, y⟫ ∧ ω x y = 0 ↔ SameRay ℝ x y`. The predicate `SameRay ℝ x y` of Volume 7 is condition 2 of the theorem.

<?decl Orientation.nonneg_inner_and_areaForm_eq_zero_iff_sameRay?>
:::

### Examples

**Example.** In $\mathbb{C}$, let $w = 1 + i$ and $z = 2 i$. Then $\bar w z = (1 - i) \, 2 i = 2 + 2 i$. So $\langle w, z \rangle = 2$ and $\omega(w, z) = 2$. A direct check: $\langle w, z \rangle = 1 \cdot 0 + 1 \cdot 2 = 2$, and $\omega(w, z) = 1 \cdot 2 - 1 \cdot 0 = 2$. The rotation gives $J w = i (1 + i) = -1 + i$.

**Example.** In $\mathbb{R}^2$ with the orientation of the standard basis, $J(x_1, x_2) = (-x_2, x_1)$. For $x = (1, 1)$, the basis of the vector and its rotation is $((1, 1), (-1, 1))$. Its area form is $1 \cdot 1 - 1 \cdot (-1) = 2 = \lVert x \rVert^2$.

**Counterexample.** Let $x = (1, 0)$ and $y = (-1, 0)$ in $\mathbb{R}^2$. Then $\omega(x, y) = 0$, but $\langle x, y \rangle = -1 < 0$. The vectors are on opposite rays. So the condition $\omega(x, y) = 0$ alone is not enough.

**Counterexample.** Let $x = (1, 0)$ and $y = (0, 1)$. Then $\langle x, y \rangle = 0 \ge 0$, but $\omega(x, y) = 1 \ne 0$. The vectors are not on the same ray. So the condition on the inner product alone is not enough.

**Example.** For the opposite orientation $-o$, the area form changes sign, so the rotation changes sign too: $J_{-o} = -J_o$, the lemma `Orientation.rightAngleRotation_neg_orientation`. In $\mathbb{C}$ with the opposite orientation, $J z = -i z$.

### The library around it

- `Orientation.kahler`: the bilinear map $\kappa(x, y) = \langle x, y \rangle + \omega(x, y) i$.
- `Orientation.basisRightAngleRotation`: the basis $(x, J x)$ for $x \ne 0$.
- `Orientation.rightAngleRotation_rightAngleRotation`: $J(J x) = -x$.
- `Complex.areaForm`: on $\mathbb{C}$, $\omega(w, z) = \mathrm{Im}(\bar w z)$.
- `Complex.rightAngleRotation`: on $\mathbb{C}$, $J z = i z$.
- `Complex.kahler`: on $\mathbb{C}$, $\kappa(w, z) = \bar w z$.
- `Orientation.areaForm_map_complex`: $\omega(x, y) = \mathrm{Im}(\overline{f x} f y)$ for an oriented isometry $f : E \to \mathbb{C}$.
- `Orientation.rightAngleRotation_map_complex`: $f(J x) = i f x$ for the same $f$.
- `Orientation.kahler_map_complex`: $\kappa(x, y) = \overline{f x} f y$ for the same $f$.
- `Orientation.kahler_mul`: $\kappa(x, a) \kappa(a, y) = \lVert a \rVert^2 \kappa(x, y)$.
- `Orientation.nonneg_inner_and_areaForm_eq_zero_iff_sameRay`: the criterion for vectors on the same ray.
- `Orientation.norm_kahler`: $|\kappa(x, y)| = \lVert x \rVert \lVert y \rVert$.

### Exercises

1. (A) Compute $\kappa(3 + 4 i, 1)$ in $\mathbb{C}$, and read off $\langle 3 + 4 i, 1 \rangle$ and $\omega(3 + 4 i, 1)$.
2. (A) Prove $\omega(J x, J y) = \omega(x, y)$ with the lemma on coordinates.
3. (B) Prove $\kappa(y, x) = \overline{\kappa(x, y)}$, and deduce that $\omega$ is antisymmetric.
4. (B) Prove that $J$ commutes with each rotation of $E$, that is, with each linear isometry of determinant $1$. Hint: in the model plane, such a rotation is $z \mapsto u z$ with $|u| = 1$.
5. (B) Let $x, y \ne 0$. Prove that $x$ and $y$ are on opposite rays exactly when $\langle x, y \rangle \le 0$ and $\omega(x, y) = 0$.
6. (C) Let $a \ne 0$. Prove that $y = \lVert a \rVert^{-2} (\langle a, y \rangle a + \omega(a, y) J a)$ for each $y \in E$, from the product formula for $\kappa$.

### Notes and history

The name Kähler form comes from Kähler geometry: on a complex manifold with a Hermitian metric, the real part of the metric is a Riemannian metric and the imaginary part is a symplectic form. The oriented plane is the simplest case. The library builds the oriented angles of Volume 22 on the Kähler form.

### Reference

<?reference?>
