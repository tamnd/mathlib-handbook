---
title: Projective coordinates
kind: theory
modules:
  - Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Basic
  - Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Formula
  - Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point
explains:
  E3: []
  E2: [WeierstrassCurve.Projective.PointClass, WeierstrassCurve.Projective.Nonsingular, WeierstrassCurve.Projective.NonsingularLift, WeierstrassCurve.Projective.polynomial_relation, WeierstrassCurve.Projective.negY, WeierstrassCurve.Projective.neg, WeierstrassCurve.Projective.negMap, WeierstrassCurve.Projective.nonsingular_neg, WeierstrassCurve.Projective.dblZ, WeierstrassCurve.Projective.dblX, WeierstrassCurve.Projective.negDblY, WeierstrassCurve.Projective.dblY, WeierstrassCurve.Projective.addZ, WeierstrassCurve.Projective.addX, WeierstrassCurve.Projective.negAddY, WeierstrassCurve.Projective.addY, WeierstrassCurve.Projective.add, WeierstrassCurve.Projective.addMap, WeierstrassCurve.Projective.nonsingular_add, WeierstrassCurve.Projective.Point.neg, WeierstrassCurve.Projective.Point.add, WeierstrassCurve.Projective.Point.instAddCommGroup]
  E1: auto
lower:
  WeierstrassCurve.Projective.PointClass: "the quotient of triples by the action of units, a construction step for Projective.Point"
  WeierstrassCurve.Projective.Nonsingular: "the projective form of Affine.Nonsingular, which has E3 in Section 2"
  WeierstrassCurve.Projective.NonsingularLift: "the nonsingular condition on classes, well defined by nonsingular_smul"
  WeierstrassCurve.Projective.polynomial_relation: "the Euler relation for a homogeneous cubic, a check of degrees"
  WeierstrassCurve.Projective.negY: "the projective form of the affine negY, one line of algebra"
  WeierstrassCurve.Projective.neg: "the triple with negY in the middle, a formula step"
  WeierstrassCurve.Projective.negMap: "the negation on classes, well defined by scaling"
  WeierstrassCurve.Projective.nonsingular_neg: "a reduction to the affine nonsingular_neg"
  WeierstrassCurve.Projective.dblZ: "a one-term formula for the Z-coordinate of a double"
  WeierstrassCurve.Projective.dblX: "the doubling form of the affine addX, which has E3 in Section 2"
  WeierstrassCurve.Projective.negDblY: "a formula step for dblY"
  WeierstrassCurve.Projective.dblY: "negY applied to negDblY, a formula step"
  WeierstrassCurve.Projective.addZ: "a formula for the Z-coordinate of a sum, equal to a cube on the curve"
  WeierstrassCurve.Projective.addX: "a polynomial form of the affine addX, which has E3 in Section 2"
  WeierstrassCurve.Projective.negAddY: "a formula step for addY"
  WeierstrassCurve.Projective.addY: "negY applied to negAddY, a formula step"
  WeierstrassCurve.Projective.add: "the case split between dblXYZ and addXYZ"
  WeierstrassCurve.Projective.addMap: "the sum on classes, well defined by scaling"
  WeierstrassCurve.Projective.nonsingular_add: "a reduction to the affine nonsingular_add by the coordinate formulas"
  WeierstrassCurve.Projective.Point.neg: "the negation of points through negMap"
  WeierstrassCurve.Projective.Point.add: "the sum of points through addMap"
  WeierstrassCurve.Projective.Point.instAddCommGroup: "the affine group law Affine.Point.instAddCommGroup, which has E3 in Section 2, carried over by Projective.Point.toAffineAddEquiv"
families: []
requires: [V06.C05, V09.C05, V10.C04, V10.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Projective coordinates

### Overview

The affine formulas of Section 2 for a sum of points divide by $x_1 - x_2$ or by $y_1 - \bar y_1$, and the point at infinity $O$ needs a separate case. In projective coordinates a point is a class $[x : y : z]$ of triples, the curve is a cubic in the projective plane, and $O$ is the class $[0 : 1 : 0]$. The denominators of the affine formulas go into the third coordinate, so negation, doubling and addition are given by polynomials.

This section gives the classes of triples, the nonsingular condition, the polynomial formulas of Mathlib for negation, doubling and addition, and the proof that they give the group law. As in Section 4, each formula, divided by its third coordinate, is the affine formula of Section 2, and the bijection with the affine points carries the group structure across.

### Definitions

Let $R$ be a commutative ring and $W$ a Weierstrass curve over $R$ with coefficients $a_1, a_2, a_3, a_4, a_6$. A unit $u \in R^\times$ acts on $R^3$ by $u \cdot (x, y, z) = (u x, u y, u z)$. All the weights are $1$.

**Definition (Point classes).** A *point class* is an orbit $[x : y : z]$ of $R^3$ under this action of $R^\times$. Two triples $P$ and $Q$ are *equivalent*, $P \sim Q$, when $P = u \cdot Q$ for some unit $u$.

Over a field, the point classes other than $[0 : 0 : 0]$ are the points of the projective plane. Mathlib does not remove the triple $(0, 0, 0)$; the nonsingular condition does that.

**Definition (Projective equation and nonsingular triples).** The *projective Weierstrass polynomial* is
$$W(X, Y, Z) = Y^2 Z + a_1 XYZ + a_3 YZ^2 - (X^3 + a_2 X^2 Z + a_4 X Z^2 + a_6 Z^3).$$
Its partial derivatives are
$$W_X = a_1 YZ - (3X^2 + 2a_2 XZ + a_4 Z^2), \qquad W_Y = 2YZ + a_1 XZ + a_3 Z^2,$$
$$W_Z = Y^2 + a_1 XY + 2a_3 YZ - (a_2 X^2 + 2a_4 XZ + 3a_6 Z^2).$$
A triple $P$ satisfies the *equation* when $W(P) = 0$. It is *nonsingular* when it satisfies the equation and $W_X(P)$, $W_Y(P)$, $W_Z(P)$ are not all $0$. A point class is nonsingular when one of its triples is nonsingular, and then all of them are, by the scaling lemma below.

The polynomial $W(X, Y, 1)$ is the affine polynomial of Section 2, so the affine curve is the part $z \neq 0$ of the projective one.

**Definition (Negation).** For a triple $P = (x, y, z)$ put $\bar y(P) = -y - a_1 x - a_3 z$ and $-P = (x, \bar y(P), z)$. For a class, $-[P] = [-P]$.

At $z = 1$ this is the negation $(x, y) \mapsto (x, \bar y)$ of Section 2. The map $\bar y$ is linear, so $\bar y(u \cdot P) = u\, \bar y(P)$.

**Definition (Doubling).** For a triple $P = (x, y, z)$ put $U = W_X(P)$ and $V = y - \bar y(P) = 2y + a_1 x + a_3 z$. Mathlib defines
$$D_Z = z V^3,$$
and two polynomials $D_X$ and $D_Y'$ of degree $4$ in $x, y, z$, with $D_Y = \bar y(D_X, D_Y', D_Z)$. The *double* of $P$ is $(D_X, D_Y, D_Z)$. The polynomials $D_X$ and $D_Y'$ are long, and the theorem on doubling below gives them in a short form on the curve.

**Definition (Addition).** For triples $P = (x_1, y_1, z_1)$ and $Q = (x_2, y_2, z_2)$, Mathlib defines three polynomials $A_X$, $A_Y'$ and $A_Z$, each of degree $2$ in $P$ and of degree $2$ in $Q$. For example
$$A_Z = -3x_1^2 x_2 z_2 + 3x_1 x_2^2 z_1 + y_1^2 z_2^2 - y_2^2 z_1^2 + a_1 x_1 y_1 z_2^2 - a_1 x_2 y_2 z_1^2 - a_2 x_1^2 z_2^2 + a_2 x_2^2 z_1^2$$
$$\qquad + a_3 y_1 z_1 z_2^2 - a_3 y_2 z_1^2 z_2 - a_4 x_1 z_1 z_2^2 + a_4 x_2 z_1^2 z_2.$$
Put $A_Y = \bar y(A_X, A_Y', A_Z)$. The *sum formula* gives $(A_X, A_Y, A_Z)$.

**Definition (Sum of triples and of points).** The *sum* of $P$ and $Q$ is the double of $P$ if $P \sim Q$, and the result of the sum formula otherwise. A *projective point* is a nonsingular point class. The negation and the sum of classes are the classes of the negation and the sum of triples.

The case split is necessary: the sum formula gives $(0, 0, 0)$ at $Q = P$, since $A_X$, $A_Y'$ and $A_Z$ vanish there. The formulas are homogeneous. For $P \not\sim Q$ the sum formula at $(u \cdot P, v \cdot Q)$ is $(uv)^2$ times the sum formula at $(P, Q)$, and the double of $u \cdot P$ is $u^4$ times the double of $P$. So the sum is well defined on classes.

### Theorems and proofs

**Proposition (Euler relation).** For each triple $P$,
$$3\, W(P) = x\, W_X(P) + y\, W_Y(P) + z\, W_Z(P).$$

*Proof.* Each monomial of $W$ has degree $3$. The operator $X \partial_X + Y \partial_Y + Z \partial_Z$ multiplies a monomial of degree $d$ by $d$. So it multiplies $W$ by $3$. $\square$

On the curve, it shows that the nonsingular condition at $(x, y, 1)$ is the affine one.

**Lemma (Scaling).** For a unit $u$, $W(u \cdot P) = u^3 W(P)$, and $W_X$, $W_Y$, $W_Z$ at $u \cdot P$ are $u^2$ times their values at $P$. So the equation and the nonsingular condition depend only on the class. Also $-(u \cdot P) = u \cdot (-P)$.

*Proof.* The polynomial $W$ is homogeneous of degree $3$, and its partial derivatives are homogeneous of degree $2$. A homogeneous polynomial $f$ of degree $d$ takes the value $u^d f(P)$ at $u \cdot P$. Since $u$ is a unit, $u^d f(P) = 0$ if and only if $f(P) = 0$. The last claim holds because $\bar y$ is linear. $\square$

From here on let $F$ be a field. For a triple $P$ with $z \neq 0$, write $P' = (x/z, y/z)$. Then $P \sim (x/z, y/z, 1)$, by the unit $z^{-1}$. By the proposition on other coordinates in Section 2, $P$ is nonsingular if and only if $P'$ is a nonsingular affine point. If $z = 0$ and $P$ is on the curve, the equation gives $x^3 = 0$, so $x = 0$. Then $W_X = W_Y = 0$ and $W_Z = y^2$, so a nonsingular triple with $z = 0$ has $y \neq 0$ and is equivalent to $(0, 1, 0)$.

**Proposition (Negation).** If $P$ is nonsingular, then $-P$ is nonsingular. For $z \neq 0$, $(-P)' = -P'$. For $z = 0$, $-P \sim (0, 1, 0)$.

*Proof.* If $z \neq 0$, then $\bar y(P)/z = -y/z - a_1 x/z - a_3$ is $\bar y$ of $P'$ in the sense of Section 2. So $(-P)' = -P'$, which is nonsingular by the lemma on negation in Section 2. If $z = 0$, then $P = (0, y, 0)$ with $y \neq 0$, and $-P = (0, -y, 0) = (-y) \cdot (0, 1, 0)$. $\square$

**Theorem (Doubling formula).** Let $P$ be a triple on the curve. Then
$$D_X\, z = \bigl(U^2 - a_1 U z V - a_2 z^2 V^2 - 2 x z V^2\bigr) V,$$
$$D_Y'\, z^2 = -U \bigl(U^2 - a_1 U z V - a_2 z^2 V^2 - 3 x z V^2\bigr) + y z^2 V^3.$$
Let $P$ be nonsingular with $z \neq 0$ and $P' = (x', y')$.

1. If $y' \neq \bar y'$, then $D_Z \neq 0$, and $(D_X/D_Z, D_Y/D_Z) = 2P'$.
2. If $y' = \bar y'$, then $D_Z = 0$, and the double is $c \cdot (0, 1, 0)$ with $c = U^3/z^2 \neq 0$. This is the point at infinity, and $2P' = O$.

*Proof.* The two identities hold modulo $W(P)$: the difference of the two sides of each is a polynomial multiple of $W(P)$. Mathlib checks this by expansion with `linear_combination`.

By the scaling lemma, $U = z^2 W_X(P')$ and $V = z (y' - \bar y')$. In Section 2, $W_Y(P') = y' - \bar y'$, so the tangent slope is $\ell = -W_X(P')/W_Y(P') = -U/(zV)$ in case 1. Divide the first identity by $z D_Z = z^2 V^3$:
$$\frac{D_X}{D_Z} = \frac{U^2}{z^2 V^2} - a_1 \frac{U}{z V} - a_2 - \frac{2x}{z} = \ell^2 + a_1 \ell - a_2 - 2x' = x_3.$$
Divide the second identity by $z^2 D_Z$. This gives $D_Y'/D_Z = \ell (x_3 - x') + y' = y_3'$. The map $\bar y$ is linear, so $D_Y/D_Z = -y_3' - a_1 x_3 - a_3$. This is $2P'$ by the definition of the sum in Section 2.

In case 2, $V = 0$, so $D_Z = 0$, and the identities give $D_X = 0$ and $D_Y' z^2 = -U^3$. Then $D_Y = -D_Y' = U^3/z^2$. Since $W_Y(P') = 0$ and $P'$ is nonsingular, $W_X(P') \neq 0$, so $U \neq 0$. $\square$

**Theorem (Addition formula).** Let $P$ and $Q$ be triples on the curve. Put $M = x_1 z_2 - x_2 z_1$, $N = y_1 z_2 - y_2 z_1$ and
$$E = N^2 z_1 z_2 + a_1 N M z_1 z_2 - a_2 M^2 z_1 z_2 - x_1 z_2 M^2 - x_2 z_1 M^2.$$
Then
$$A_Z\, z_1 z_2 = M^3, \qquad A_X (z_1 z_2)^2 = E M, \qquad A_Y' (z_1 z_2)^2 = N (E - x_1 z_2 M^2) + y_1 z_2 M^3.$$
Let $z_1, z_2 \neq 0$. If $x_1' \neq x_2'$, then $A_Z \neq 0$ and $(A_X/A_Z, A_Y/A_Z) = P' + Q'$. If $x_1' = x_2'$ and $P \not\sim Q$, then the sum formula gives $c \cdot (0, 1, 0)$ with $c = -N^3/(z_1 z_2) \neq 0$, and $P' + Q' = O$.

*Proof.* Each of the three identities holds modulo $W(P)$ and $W(Q)$. For $A_X$ the difference of the two sides is $(2 x_2 z_1 z_2^3 - x_1 z_2^4) W(P) + (x_2 z_1^4 - 2 x_1 z_1^3 z_2) W(Q)$, and Mathlib checks each identity by expansion with `linear_combination`.

Now $M = z_1 z_2 (x_1' - x_2')$ and $N = z_1 z_2 (y_1' - y_2')$. If $x_1' \neq x_2'$, then $M \neq 0$, so $A_Z \neq 0$, and the slope of Section 2 is $\ell = N/M$. Divide the identity for $A_X$ by the one for $A_Z$:
$$\frac{A_X}{A_Z} = \frac{E}{z_1 z_2 M^2} = \ell^2 + a_1 \ell - a_2 - x_1' - x_2' = x_3.$$
In the same way $A_Y'/A_Z = \ell (x_3 - x_1') + y_1' = y_3'$. As in the doubling formula, $A_Y/A_Z = -y_3' - a_1 x_3 - a_3$, and this is $P' + Q'$.

If $x_1' = x_2'$ and $P \not\sim Q$, then $P' \neq Q'$, so $y_2' = \bar y_1'$ and $P' + Q' = O$. Here $M = 0$ and $N \neq 0$. So $A_Z = 0$, $A_X = 0$ and $A_Y' (z_1 z_2)^2 = N^3 z_1 z_2$. Then $A_Y = -A_Y' = c$. $\square$

**Theorem (Group law in projective coordinates).** Let $F$ be a field. The sum and the negation of nonsingular triples are nonsingular. The projective points of $W$ form an abelian group, and the map $[x : y : z] \mapsto (x/z, y/z)$ for $z \neq 0$, $[x : y : 0] \mapsto O$, is an isomorphism onto the group of Section 2.

*Proof.* Let $\varphi$ be the map. It is well defined on classes, since $(ux/(uz), uy/(uz)) = (x/z, y/z)$. It is a bijection, with the inverse $(x, y) \mapsto [x : y : 1]$ and $O \mapsto [0 : 1 : 0]$, by the proposition on other coordinates in Section 2. By the proposition on negation, $\varphi(-P) = -\varphi(P)$ and $-P$ is nonsingular.

Now let $P$ and $Q$ be nonsingular. If $z_1 = 0$, Mathlib shows that the sum formula gives $(y_1^2 z_2) \cdot Q$. When $z_2 \neq 0$, the scalar $y_1^2 z_2$ is a unit, so the sum is equivalent to $Q$. When $z_2 = 0$ too, $P \sim Q$, and the double of $P$ is $y_1^4 \cdot (0, 1, 0)$. The case $z_2 = 0$ is symmetric, with the scalar $-y_2^2 z_1$. If $z_1, z_2 \neq 0$ and $P \sim Q$, use the doubling formula. If $P \not\sim Q$, then $P' \neq Q'$, and the addition formula applies. In each case $\varphi(P + Q) = \varphi(P) + \varphi(Q)$, and $P + Q$ is a unit times a nonsingular triple. So $\varphi$ is a bijection that keeps the sum and the negation, and each group law of Section 2 holds for projective points because $\varphi$ is injective. $\square$

### Examples

In the examples, $W$ is the curve $y^2 = x^3 - x$ of Section 2. So $a_4 = -1$, the other coefficients are $0$, and
$$W(X, Y, Z) = Y^2 Z - X^3 + X Z^2, \qquad W_X = -3X^2 + Z^2, \qquad W_Y = 2YZ, \qquad W_Z = Y^2 + 2XZ.$$
Also $\bar y(P) = -y$ and $V = 2y$. In the formulas $E$, $D_X$ and $D_Y'$ only the terms without $a_1$, $a_2$, $a_3$ remain.

**Example (The Euler relation at a point).** Over $\mathbb{F}_5$, take $P = (2, 1, 1)$. Then $W(P) = 1 - 8 + 2 = -5 = 0$, $W_X(P) = -12 + 1 = 4$, $W_Y(P) = 2$ and $W_Z(P) = 1 + 4 = 0$. So $x W_X + y W_Y + z W_Z = 8 + 2 + 0 = 10 = 0 = 3 W(P)$. For $2 \cdot P = (4, 2, 2)$, $W_X = -48 + 4 = 1 = 2^2 \cdot 4$, as the scaling lemma says.

**Example (A double).** Over $\mathbb{F}_5$, take $P = (2, 1, 1)$. Then $U = 4$ and $V = 2$, so $D_Z = 8 = 3$, and
$$D_X = (U^2 - 2xV^2) V = (16 - 16) \cdot 2 = 0, \qquad D_Y' = -U(U^2 - 3xV^2) + yV^3 = -4(16 - 24) + 8 = 40 = 0.$$
So $D_Y = 0$, and the double is $(0, 0, 3) \sim (0, 0, 1)$. So $2(2, 1) = (0, 0)$, as in Section 2, and no inversion was needed.

**Example (A sum over F₅).** Take $P = (2, 1, 1)$ and $Q = (3, 2, 1)$. Then $M = -1$, $N = -1$, $A_Z = -1$ and $E = 1 - 2 - 3 = -4$. So $A_X = EM = 4$ and
$$A_Y' = N(E - x_1 M^2) + y_1 M^3 = (-1)(-4 - 2) - 1 = 5 = 0.$$
So the sum is $(4, 0, -1) \sim (-4, 0, 1) = (1, 0, 1)$. In affine coordinates, $\ell = (1 - 2)/(2 - 3) = 1$, $x_3 = 1 - 2 - 3 = 1$ and $y_3' = 1 \cdot (1 - 2) + 1 = 0$. So $(2, 1) + (3, 2) = (1, 0)$, and the results agree with Section 4.

### The library around it

::: mathlib
`WeierstrassCurve.Projective.Nonsingular` · `Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Basic`

`WeierstrassCurve.Projective R` is an abbreviation for `WeierstrassCurve R`, reached by `W.toProjective`. A triple is `P : Fin 3 → R`, written `![x, y, z]`. The polynomials are `polynomial`, `polynomialX`, `polynomialY` and `polynomialZ`, and `Nonsingular` is stated with them by `MvPolynomial.eval`. Over a field, `nonsingular_of_Z_ne_zero` compares it with `Affine.Nonsingular`, and `equiv_zero_of_Z_eq_zero` sends a nonsingular triple with $z = 0$ to `![0, 1, 0]`.

<?decl WeierstrassCurve.Projective.Nonsingular?>
:::

- `WeierstrassCurve.Projective.PointClass`: the orbits `MulAction.orbitRel.Quotient Rˣ (Fin 3 → R)`.
- `WeierstrassCurve.Projective.NonsingularLift`: the nonsingular condition on a class, by `nonsingular_of_equiv`, with `nonsingularLift_iff`.
- `WeierstrassCurve.Projective.polynomial_relation`: the Euler relation $3 W(P) = x W_X(P) + y W_Y(P) + z W_Z(P)$ over each commutative ring.
- `WeierstrassCurve.Projective.negY`: the coordinate $\bar y(P) = -y - a_1 x - a_3 z$.
- `WeierstrassCurve.Projective.neg`: the triple `![P x, W.negY P, P z]`.
- `WeierstrassCurve.Projective.negMap`: the negation on classes, with `negMap_eq`.
- `WeierstrassCurve.Projective.nonsingular_neg`: over a field, negation keeps nonsingular triples.
- `WeierstrassCurve.Projective.dblZ`: the coordinate $D_Z = z V^3$, with `dblZ_smul`.
- `WeierstrassCurve.Projective.dblX`: the polynomial $D_X$, with the first identity as `dblX_eq'`.
- `WeierstrassCurve.Projective.negDblY`: the polynomial $D_Y'$, with the second identity as `negDblY_eq'`.
- `WeierstrassCurve.Projective.dblY`: the coordinate $D_Y$, by `negY`.
- `WeierstrassCurve.Projective.addZ`: the polynomial $A_Z$, with the identity `addZ_eq'` and `addZ_self`.
- `WeierstrassCurve.Projective.addX`: the polynomial $A_X$, with the identity `addX_eq'`.
- `WeierstrassCurve.Projective.negAddY`: the polynomial $A_Y'$, with the identity `negAddY_eq'`.
- `WeierstrassCurve.Projective.addY`: the coordinate $A_Y$, by `negY`.
- `WeierstrassCurve.Projective.add`: the sum of triples, `dblXYZ P` if `P ≈ Q` and `addXYZ P Q` otherwise, by `add_of_equiv` and `add_of_not_equiv`.
- `WeierstrassCurve.Projective.addMap`: the sum on classes, with `addMap_eq`.
- `WeierstrassCurve.Projective.nonsingular_add`: over a field, the sum keeps nonsingular triples.
- `WeierstrassCurve.Projective.Point.neg`: negation of points, by `nonsingularLift_negMap`.
- `WeierstrassCurve.Projective.Point.add`: the sum of points, by `nonsingularLift_addMap`.

::: mathlib
`WeierstrassCurve.Projective.Point.instAddCommGroup` · `Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point`

A projective point is a structure with a point class and a proof of `NonsingularLift`. The instance proves each group law by `(toAffineAddEquiv W).injective` from the affine group of Section 2, under `classical`. The map `Point.toAffineAddEquiv` is built from `Point.toAffineLift` and its inverse `Point.fromAffine`, and `Point.toAffineLift_add` is the statement that it keeps sums.

<?decl WeierstrassCurve.Projective.Point.instAddCommGroup?>
:::

Common errors of a learner: the point at infinity is $[0 : 1 : 0]$, not $[1 : 1 : 0]$ as in Jacobian coordinates. The identities `addX_eq'` and `dblX_eq'` need the equation of the curve, while `addX_smul` and `dblZ_smul` hold for all triples.

### Exercises

1. (A) Show that $(0, 1, 0)$ satisfies the projective equation of each Weierstrass curve, and that $W_Z = 1$ there. *Hint:* Put $X = Z = 0$.
2. (A) On $y^2 = x^3 - x$ over $\mathbb{F}_5$, compute the double of $(3, 2, 1)$ and check the result with Section 2. *Hint:* $U = -27 + 1 = 4$ and $V = 4$.
3. (A) Check the Euler relation at the triple $(1, 0, 1)$ on $y^2 = x^3 - x$ over $\mathbb{Q}$.
4. (B) Show that two triples $P$ and $Q$ with $z_1 = z_2 \neq 0$ are equivalent only if they are equal. *Hint:* $u z = z$ forces $u = 1$.
5. (B) Show that the double of a nonsingular triple with $z = 0$ is $y^4 \cdot (0, 1, 0)$. *Hint:* $x = 0$ at such a triple, and $V = 2y$.
6. (B) Show that $A_Z(P, P) = 0$ for each triple $P$. *Hint:* The terms of $A_Z$ cancel in pairs at $x_1 = x_2$, $y_1 = y_2$, $z_1 = z_2$.
7. (B) Show that $A_Z(u \cdot P, v \cdot Q) = (uv)^2 A_Z(P, Q)$ and that the sum is well defined on classes. *Hint:* Each monomial of $A_Z$ has degree $2$ in each of $P$ and $Q$.
8. (C) Verify the identity $A_Z z_1 z_2 = M^3$ modulo the two equations. *Hint:* Expand $M^3$ and use $W(P) = 0$ and $W(Q) = 0$ to remove $x_1^3$ and $x_2^3$.

### Notes and history

Projective coordinates are the homogeneous coordinates of the projective plane, in which the Weierstrass cubic is a smooth plane curve with one point on the line $z = 0$. Silverman, *The Arithmetic of Elliptic Curves*, is the reference of the Mathlib files. The sum formula in Mathlib has degree $2$ in each argument and the double has degree $4$, so that no division is needed.

The Mathlib Author of the files `Projective.Basic`, `Projective.Formula` and `Projective.Point` is David Kurniadi Angdinata.

### Reference

<?reference?>
