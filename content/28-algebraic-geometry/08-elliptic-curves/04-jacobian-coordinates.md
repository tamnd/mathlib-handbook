---
title: Jacobian coordinates
kind: theory
modules:
  - Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
  - Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Formula
  - Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Point
explains:
  E3: []
  E2: [WeierstrassCurve.Jacobian.PointClass, WeierstrassCurve.Jacobian.Nonsingular, WeierstrassCurve.Jacobian.NonsingularLift, WeierstrassCurve.Jacobian.polynomial_relation, WeierstrassCurve.Jacobian.negY, WeierstrassCurve.Jacobian.neg, WeierstrassCurve.Jacobian.negMap, WeierstrassCurve.Jacobian.nonsingular_neg, WeierstrassCurve.Jacobian.dblZ, WeierstrassCurve.Jacobian.dblX, WeierstrassCurve.Jacobian.negDblY, WeierstrassCurve.Jacobian.dblY, WeierstrassCurve.Jacobian.addZ, WeierstrassCurve.Jacobian.addX, WeierstrassCurve.Jacobian.negAddY, WeierstrassCurve.Jacobian.addY, WeierstrassCurve.Jacobian.add, WeierstrassCurve.Jacobian.addMap, WeierstrassCurve.Jacobian.nonsingular_add, WeierstrassCurve.Jacobian.Point.neg, WeierstrassCurve.Jacobian.Point.add, WeierstrassCurve.Jacobian.Point.instAddCommGroup]
  E1: auto
lower:
  WeierstrassCurve.Jacobian.PointClass: "the quotient of triples by the weighted action of units, a construction step"
  WeierstrassCurve.Jacobian.Nonsingular: "the Jacobian form of Affine.Nonsingular, which has E3 in Section 2"
  WeierstrassCurve.Jacobian.NonsingularLift: "the nonsingular condition on classes, well defined by the scaling lemma"
  WeierstrassCurve.Jacobian.polynomial_relation: "the Euler relation, a check of weighted degrees"
  WeierstrassCurve.Jacobian.negY: "the Jacobian form of the negation formula"
  WeierstrassCurve.Jacobian.neg: "the triple with negY in the middle, a formula step"
  WeierstrassCurve.Jacobian.negMap: "the negation on classes, well defined by scaling"
  WeierstrassCurve.Jacobian.nonsingular_neg: "a reduction to the affine nonsingular_neg"
  WeierstrassCurve.Jacobian.dblZ: "a one-term formula for the Z-coordinate of a double"
  WeierstrassCurve.Jacobian.dblX: "the doubling form of the affine addX, which has E3"
  WeierstrassCurve.Jacobian.negDblY: "a formula step for dblY"
  WeierstrassCurve.Jacobian.dblY: "negY applied to negDblY, a formula step"
  WeierstrassCurve.Jacobian.addZ: "a one-term formula for the Z-coordinate of a sum"
  WeierstrassCurve.Jacobian.addX: "a polynomial form of the affine addX, which has E3"
  WeierstrassCurve.Jacobian.negAddY: "a formula step for addY"
  WeierstrassCurve.Jacobian.addY: "negY applied to negAddY, a formula step"
  WeierstrassCurve.Jacobian.add: "the case split between dblXYZ and addXYZ"
  WeierstrassCurve.Jacobian.addMap: "the sum on classes, well defined by scaling"
  WeierstrassCurve.Jacobian.nonsingular_add: "a reduction to the affine nonsingular_add by the coordinate formulas"
  WeierstrassCurve.Jacobian.Point.neg: "the negation of points through negMap"
  WeierstrassCurve.Jacobian.Point.add: "the sum of points through addMap"
  WeierstrassCurve.Jacobian.Point.instAddCommGroup: "the affine group law, which has E3 in Section 2, carried over by Point.toAffineAddEquiv"
families: []
requires: [V06.C05, V09.C05, V10.C04, V10.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Jacobian coordinates

### Overview

The affine formulas of Section 2 for the sum of two points divide by $x_1 - x_2$ or by $y_1 - \bar y_1$. An inversion in a field is slow. In Jacobian coordinates a point is a class $[x : y : z]$ of triples, and the denominators go into the third coordinate. Then the formulas for negation, doubling and addition are polynomials, and a sum costs no inversion.

This section gives the classes of triples, the nonsingular condition, the formulas of Mathlib for negation, doubling and addition, and the proof that they give the group law. The proof shows that the formulas agree with the affine formulas of Section 2, and then it moves the group structure across the bijection with the affine points.

### Definitions

Let $R$ be a commutative ring and $W$ a Weierstrass curve over $R$ with coefficients $a_1, a_2, a_3, a_4, a_6$. A unit $u \in R^\times$ acts on $R^3$ by $u \cdot (x, y, z) = (u^2 x, u^3 y, u z)$. These are the weights $2, 3, 1$.

**Definition (Point classes).** A *point class* is an orbit $[x : y : z]$ of $R^3$ under this action of $R^\times$. Two triples $P$ and $Q$ are *equivalent*, $P \sim Q$, when $P = u \cdot Q$ for some unit $u$.

A point class is a point of the projective plane with weights $2, 3, 1$. Mathlib does not remove the triple $(0, 0, 0)$; the nonsingular condition does that.

**Definition (Jacobian equation and nonsingular triples).** The *Jacobian Weierstrass polynomial* is
$$W(X, Y, Z) = Y^2 + a_1 XYZ + a_3 YZ^3 - (X^3 + a_2 X^2 Z^2 + a_4 X Z^4 + a_6 Z^6).$$
Its partial derivatives are
$$W_X = a_1 YZ - (3X^2 + 2a_2 XZ^2 + a_4 Z^4), \qquad W_Y = 2Y + a_1 XZ + a_3 Z^3,$$
$$W_Z = a_1 XY + 3a_3 YZ^2 - (2a_2 X^2 Z + 4a_4 XZ^3 + 6a_6 Z^5).$$
A triple $P$ satisfies the *equation* when $W(P) = 0$. It is *nonsingular* when it satisfies the equation and $W_X(P)$, $W_Y(P)$, $W_Z(P)$ are not all $0$. A point class is nonsingular when one of its triples is nonsingular, and then all of them are, by the scaling lemma below.

The condition with three partial derivatives is the right one over a field. Over a general ring it is only a first step, and Mathlib uses it over a field.

**Definition (Negation).** For a triple $P = (x, y, z)$ put $\bar y(P) = -y - a_1 xz - a_3 z^3$ and $-P = (x, \bar y(P), z)$. For a class, $-[P] = [-P]$.

At $z = 1$ this is the negation $(x, y) \mapsto (x, \bar y)$ of Section 2.

**Definition (Doubling).** For a triple $P = (x, y, z)$ put $U = W_X(P)$, $V = y - \bar y(P)$, and
$$D_Z = zV, \qquad D_X = U^2 - a_1 U z V - a_2 z^2 V^2 - 2x V^2,$$
$$D_Y' = -U (D_X - x V^2) + y V^3, \qquad D_Y = \bar y(D_X, D_Y', D_Z).$$
The *double* of $P$ is $(D_X, D_Y, D_Z)$.

**Definition (Addition).** For triples $P = (x_1, y_1, z_1)$ and $Q = (x_2, y_2, z_2)$ put $A_Z = x_1 z_2^2 - x_2 z_1^2$ and
$$A_X = x_1 x_2^2 z_1^2 - 2 y_1 y_2 z_1 z_2 + x_1^2 x_2 z_2^2 - a_1 x_1 y_2 z_1^2 z_2 - a_1 y_1 x_2 z_1 z_2^2 + 2a_2 x_1 x_2 z_1^2 z_2^2$$
$$\qquad - a_3 y_2 z_1^4 z_2 - a_3 y_1 z_1 z_2^4 + a_4 x_2 z_1^4 z_2^2 + a_4 x_1 z_1^2 z_2^4 + 2a_6 z_1^4 z_2^4.$$
Mathlib also defines a polynomial $A_Y'$, the $Y$-coordinate of $-(P + Q)$, and $A_Y = \bar y(A_X, A_Y', A_Z)$. The *sum formula* gives $(A_X, A_Y, A_Z)$.

**Definition (Sum of triples and of points).** The *sum* of $P$ and $Q$ is the double of $P$ if $P \sim Q$, and the result of the sum formula otherwise. A *Jacobian point* is a nonsingular point class. The negation and the sum of classes are the classes of the negation and the sum of triples.

The polynomial $A_X$ has weighted degree $8$, and $A_Y'$ has weighted degree $12$. So the sum formula and the double are homogeneous of weighted degree $4$: $(u \cdot P) + (v \cdot Q) = (uv)^2 \cdot (P + Q)$, and the double of $u \cdot P$ is $u^4$ times the double of $P$. So the sum is well defined on classes.

### Theorems and proofs

**Proposition (Euler relation).** For each triple $P$,
$$6\, W(P) = 2x\, W_X(P) + 3y\, W_Y(P) + z\, W_Z(P).$$

*Proof.* Each monomial $X^a Y^b Z^c$ of $W$ has weighted degree $2a + 3b + c = 6$: the monomials are $Y^2$, $XYZ$, $YZ^3$, $X^3$, $X^2 Z^2$, $XZ^4$ and $Z^6$. The operator $2X \partial_X + 3Y \partial_Y + Z \partial_Z$ multiplies $X^a Y^b Z^c$ by $2a + 3b + c$. So it multiplies $W$ by $6$. $\square$

So at a triple on the curve, $W_X = W_Y = 0$ forces $z W_Z = 0$. If $z$ is a unit, this gives $W_Z = 0$, and the nonsingular condition at $(x, y, 1)$ is the affine one.

**Lemma (Scaling).** For a unit $u$, $W(u \cdot P) = u^6 W(P)$, $W_X(u \cdot P) = u^4 W_X(P)$, $W_Y(u \cdot P) = u^3 W_Y(P)$ and $W_Z(u \cdot P) = u^5 W_Z(P)$. So the equation and the nonsingular condition depend only on the class. Also $\bar y(u \cdot P) = u^3 \bar y(P)$, so $-(u \cdot P) = u \cdot (-P)$.

*Proof.* Each polynomial is homogeneous for the weights $2, 3, 1$, of degree $6$, $4$, $3$, $5$ and $3$. A homogeneous polynomial of weighted degree $d$ takes the value $u^d f(P)$ at $u \cdot P$. Since $u$ is a unit, $u^d f(P) = 0$ if and only if $f(P) = 0$. $\square$

From here on let $F$ be a field. For a triple $P$ with $z \neq 0$, write $P' = (x/z^2, y/z^3)$. Then $P \sim (x/z^2, y/z^3, 1)$, by the unit $z^{-1}$. By the proposition on other coordinates in Section 2, $P$ is nonsingular if and only if $P'$ is a nonsingular affine point, and a nonsingular triple with $z = 0$ is equivalent to $(1, 1, 0)$.

**Proposition (Negation).** If $P$ is nonsingular, then $-P$ is nonsingular. For $z \neq 0$, $(-P)' = -P'$. For $z = 0$, $-P \sim (1, 1, 0)$.

*Proof.* If $z \neq 0$, then $\bar y(P)/z^3 = -y/z^3 - a_1 x/z^2 - a_3$ is $\bar y$ of $P'$ in the sense of Section 2. So $(-P)' = -P'$, which is nonsingular by the lemma on negation in Section 2. If $z = 0$, then $P = u \cdot (1, 1, 0)$ for a unit $u$, so $-P = u \cdot (1, -1, 0)$, and $(1, -1, 0) = (-1) \cdot (1, 1, 0)$. $\square$

**Theorem (Doubling formula).** Let $P$ be a nonsingular triple with $z \neq 0$ and $P' = (x', y')$.

1. If $y' \neq \bar y'$, then $D_Z \neq 0$, and $(D_X/D_Z^2, D_Y/D_Z^3) = 2P'$.
2. If $y' = \bar y'$, then $D_Z = 0$ and the double is $U \cdot (1, 1, 0)$ with $U \neq 0$. This is the point at infinity, and $2P' = O$.

*Proof.* By the scaling lemma, $V = y - \bar y(P) = z^3 (y' - \bar y')$ and $U = W_X(P) = z^4 W_X(P')$. In Section 2, $W_Y(P') = 2y' + a_1 x' + a_3 = y' - \bar y'$.

Case 1. Here $D_Z = z^4 (y' - \bar y') \neq 0$. The tangent slope of Section 2 is $\ell = -W_X(P')/W_Y(P') = -U/D_Z$. Divide each term of $D_X$ by $D_Z^2 = z^2 V^2$:
$$\frac{D_X}{D_Z^2} = \ell^2 + a_1 \ell - a_2 - 2x' = x_3,$$
since $U^2/D_Z^2 = \ell^2$, $-a_1 U z V/D_Z^2 = -a_1 U/D_Z = a_1 \ell$, $-a_2 z^2 V^2/D_Z^2 = -a_2$ and $-2xV^2/D_Z^2 = -2x/z^2$. In the same way
$$\frac{D_Y'}{D_Z^3} = -\frac{U}{D_Z}\Bigl(\frac{D_X}{D_Z^2} - \frac{x}{z^2}\Bigr) + \frac{y V^3}{z^3 V^3} = \ell (x_3 - x') + y' = y_3'.$$
The map $\bar y$ is homogeneous of weighted degree $3$, so $D_Y/D_Z^3 = -y_3' - a_1 x_3 - a_3$. This is $2P'$ by the definition of the sum in Section 2.

Case 2. Here $V = 0$, so $D_Z = 0$, $D_X = U^2$, $D_Y' = -U^3$ and $D_Y = U^3$. So the double is $(U^2, U^3, 0) = U \cdot (1, 1, 0)$. Since $W_Y(P') = 0$ and $P'$ is nonsingular, $W_X(P') \neq 0$, so $U \neq 0$. $\square$

**Theorem (Addition formula).** Let $P$ and $Q$ be triples on the curve with $z_1, z_2 \neq 0$. Put $N = y_1 z_2^3 - y_2 z_1^3$. Then
$$A_X (z_1 z_2)^2 = N^2 + a_1 N z_1 z_2 A_Z - a_2 z_1^2 z_2^2 A_Z^2 - x_1 z_2^2 A_Z^2 - x_2 z_1^2 A_Z^2,$$
$$A_Y' (z_1 z_2)^3 = N \bigl(A_X (z_1 z_2)^2 - x_1 z_2^2 A_Z^2\bigr) + y_1 z_2^3 A_Z^3.$$
If $x_1' \neq x_2'$, then $A_Z \neq 0$ and $(A_X/A_Z^2, A_Y/A_Z^3) = P' + Q'$. If $x_1' = x_2'$ and $P \not\sim Q$, then the sum formula gives $c \cdot (1, 1, 0)$ with $c = -N/(z_1 z_2) \neq 0$, and $P' + Q' = O$.

*Proof.* The first identity holds in the polynomial ring modulo the two equations: the difference of its two sides is $-z_2^6 W(P) - z_1^6 W(Q)$. This is a direct expansion, and Mathlib checks it with `linear_combination`. The second identity is an identity of polynomials, by expansion.

Now $A_Z = z_1^2 z_2^2 (x_1' - x_2')$ and $N = z_1^3 z_2^3 (y_1' - y_2')$. If $x_1' \neq x_2'$, then the slope of Section 2 is
$$\ell = \frac{y_1' - y_2'}{x_1' - x_2'} = \frac{N}{z_1 z_2 A_Z}.$$
Divide the first identity by $(z_1 z_2 A_Z)^2$. This gives $A_X/A_Z^2 = \ell^2 + a_1 \ell - a_2 - x_1' - x_2' = x_3$. Divide the second identity by $(z_1 z_2 A_Z)^3$. This gives $A_Y'/A_Z^3 = \ell (x_3 - x_1') + y_1' = y_3'$. As in the doubling formula, $A_Y/A_Z^3 = -y_3' - a_1 x_3 - a_3$, and this is $P' + Q'$.

If $x_1' = x_2'$ and $P \not\sim Q$, then $P' \neq Q'$, so $y_2' = \bar y_1'$ and $P' + Q' = O$. Here $A_Z = 0$ and $N \neq 0$. The first identity gives $A_X = (N/(z_1 z_2))^2 = c^2$, and the second gives $A_Y' = N A_X/(z_1 z_2) = -c^3$. Then $A_Y = c^3$, so the result is $(c^2, c^3, 0) = c \cdot (1, 1, 0)$. $\square$

**Theorem (Group law in Jacobian coordinates).** Let $F$ be a field. The sum and the negation of nonsingular triples are nonsingular. The Jacobian points of $W$ form an abelian group, and the map $[x : y : z] \mapsto (x/z^2, y/z^3)$ for $z \neq 0$, $[x : y : 0] \mapsto O$, is an isomorphism onto the group of Section 2.

*Proof.* Let $\varphi$ be the map. It is well defined on classes, since $(u^2 x/(u z)^2, u^3 y/(u z)^3) = (x/z^2, y/z^3)$. It is a bijection, with the inverse $(x, y) \mapsto [x : y : 1]$ and $O \mapsto [1 : 1 : 0]$, by the proposition on other coordinates in Section 2. By the proposition on negation, $\varphi(-P) = -\varphi(P)$ and $-P$ is nonsingular.

Now let $P$ and $Q$ be nonsingular. If $z_1 = 0$, Mathlib shows that the sum formula gives $(x_1 z_2) \cdot Q$. When $z_2 \neq 0$, the scalar $x_1 z_2$ is a unit, since $x_1 \neq 0$ at a point at infinity, so the sum is equivalent to $Q$. When $z_2 = 0$ too, $P \sim Q$, and the double of $P$ is $x_1^2 \cdot (1, 1, 0)$. The case $z_2 = 0$ is symmetric. If $z_1, z_2 \neq 0$ and $P \sim Q$, use the doubling formula. If $P \not\sim Q$, then $P' \neq Q'$, and the addition formula applies. In each case $\varphi(P + Q) = \varphi(P) + \varphi(Q)$, and $P + Q$ is nonsingular, because it maps to a point of Section 2.

So $\varphi$ is a bijection that keeps the sum and the negation. Each group law of Section 2 then holds for Jacobian points. For associativity, $\varphi((P + Q) + S) = \varphi(P + (Q + S))$, and $\varphi$ is injective. $\square$

### Examples

In the examples, $W$ is the curve $y^2 = x^3 - x$ over $\mathbb{F}_5$ of Section 2. So $a_4 = -1$, the other coefficients are $0$, and
$$W(X, Y, Z) = Y^2 - X^3 + X Z^4, \qquad W_X = -3X^2 + Z^4, \qquad \bar y(P) = -y.$$

**Example (Two triples of one class).** The triples $(2, 1, 1)$ and $(3, 3, 2)$ are equivalent: $2 \cdot (2, 1, 1) = (8, 8, 2) = (3, 3, 2)$ in $\mathbb{F}_5$. Check the equation at the second one: $9 - 27 + 3 \cdot 16 = 30 = 0$. Also $(3, 3, 2)' = (3/4, 3/8) = (3 \cdot 4, 3 \cdot 2) = (2, 1)$, since $4^{-1} = 4$ and $8^{-1} = 3^{-1} = 2$.

**Example (A double).** Take $P = (2, 1, 1)$. Then $U = W_X(P) = -12 + 1 = -11 = 4$ and $V = 1 - (-1) = 2$. So $D_Z = 2$, and
$$D_X = U^2 - 2xV^2 = 16 - 16 = 0, \qquad D_Y' = -4(0 - 2 \cdot 4) + 1 \cdot 8 = 40 = 0, \qquad D_Y = 0.$$
The double is $(0, 0, 2) \sim (0, 0, 1)$. So $2(2, 1) = (0, 0)$, as in Section 2, and no inversion was needed.

**Example (A sum of two points).** Take $P = (2, 1, 1)$ and $Q = (2, 1, 2)$. Then $Q$ is on the curve, since $1 - 8 + 2 \cdot 16 = 25 = 0$, and $Q' = (2/4, 1/8) = (3, 2)$. So $P \not\sim Q$. The formulas give $A_Z = 2 \cdot 4 - 2 \cdot 1 = 6 = 1$ and
$$A_X = 8 - 4 + 32 - 8 - 32 = -4 = 1,$$
from the five terms of $A_X$ with $a_1 = a_2 = a_3 = a_6 = 0$. With $N = 1 \cdot 8 - 1 \cdot 1 = 2$ and $z_1 z_2 = 2$, the second identity gives $8 A_Y' = 2(1 \cdot 4 - 2 \cdot 4 \cdot 1) + 1 \cdot 8 \cdot 1 = 0$, so $A_Y' = 0$ and $A_Y = 0$. So $P + Q = [1 : 0 : 1]$, which is $(1, 0)$. In affine coordinates, $\ell = (1 - 2)/(2 - 3) = 1$, $x_3 = 1 - 2 - 3 = 1$ and $y_3' = 1 \cdot (1 - 2) + 1 = 0$, so $(2, 1) + (3, 2) = (1, 0)$. The results agree.

**Example (A point and its negative).** Take $P = (2, 1, 1)$ and $Q = -P = (2, 4, 1)$. Then $A_Z = 2 - 2 = 0$, $N = 1 - 4 = 2$ and $c = -2 = 3$. The five terms give $A_X = 8 - 8 + 8 - 2 - 2 = 4 = c^2$. The sum is $3 \cdot (1, 1, 0) = (9, 27, 0) = (4, 2, 0)$, a triple of the point at infinity.

### The library around it

::: mathlib
`WeierstrassCurve.Jacobian.Nonsingular` · `Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic`

`WeierstrassCurve.Jacobian R` is an abbreviation for `WeierstrassCurve R`, reached by `W.toJacobian`. A triple is `P : Fin 3 → R`, written `![x, y, z]`. The polynomials are `polynomial`, `polynomialX`, `polynomialY` and `polynomialZ`, and `Nonsingular` is stated with them by `MvPolynomial.eval`.

<?decl WeierstrassCurve.Jacobian.Nonsingular?>
:::

- `WeierstrassCurve.Jacobian.PointClass`: the orbits `MulAction.orbitRel.Quotient Rˣ (Fin 3 → R)`.
- `WeierstrassCurve.Jacobian.NonsingularLift`: the nonsingular condition on a class, by `nonsingular_smul`.
- `WeierstrassCurve.Jacobian.polynomial_relation`: the Euler relation $6 W(P) = 2x W_X(P) + 3y W_Y(P) + z W_Z(P)$ over each commutative ring.
- `WeierstrassCurve.Jacobian.negY`: the coordinate $\bar y(P) = -y - a_1 xz - a_3 z^3$.
- `WeierstrassCurve.Jacobian.neg`: the triple `![P x, W.negY P, P z]`.
- `WeierstrassCurve.Jacobian.negMap`: the negation on classes.
- `WeierstrassCurve.Jacobian.nonsingular_neg`: over a field, negation keeps nonsingular triples.
- `WeierstrassCurve.Jacobian.dblZ`: the coordinate $D_Z$.
- `WeierstrassCurve.Jacobian.dblX`: the coordinate $D_X$, with $U$ as `dblU`.
- `WeierstrassCurve.Jacobian.negDblY`: the coordinate $D_Y'$.
- `WeierstrassCurve.Jacobian.dblY`: the coordinate $D_Y$, by `negY`.
- `WeierstrassCurve.Jacobian.addZ`: the coordinate $A_Z$.
- `WeierstrassCurve.Jacobian.addX`: the polynomial $A_X$, with the first identity as `addX_eq'`.
- `WeierstrassCurve.Jacobian.negAddY`: the polynomial $A_Y'$, with the second identity as `negAddY_eq'`.
- `WeierstrassCurve.Jacobian.addY`: the coordinate $A_Y$, by `negY`.
- `WeierstrassCurve.Jacobian.add`: the sum of triples, `dblXYZ P` if `P ≈ Q` and `addXYZ P Q` otherwise.
- `WeierstrassCurve.Jacobian.addMap`: the sum on classes.
- `WeierstrassCurve.Jacobian.nonsingular_add`: over a field, the sum keeps nonsingular triples.
- `WeierstrassCurve.Jacobian.Point.neg`: negation of points, by `nonsingularLift_negMap`.
- `WeierstrassCurve.Jacobian.Point.add`: the sum of points, by `nonsingularLift_addMap`.

::: mathlib
`WeierstrassCurve.Jacobian.Point.instAddCommGroup` · `Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Point`

A Jacobian point is a structure with a point class and a proof of `NonsingularLift`. The instance proves each group law by `(toAffineAddEquiv W).injective` from the affine group of Section 2, under `classical`. The map `Point.toAffineAddEquiv` is built from `Point.toAffineLift` and its inverse `Point.fromAffine`.

<?decl WeierstrassCurve.Jacobian.Point.instAddCommGroup?>
:::

The cases of the formula theorems are `dblXYZ_of_Z_ne_zero`, `dblXYZ_of_Y_eq`, `addXYZ_of_Z_ne_zero` and `addXYZ_of_X_eq`, with the unit `addU` $= c$.

Common errors of a learner: the point at infinity is $[1 : 1 : 0]$, not $[0 : 1 : 0]$ as in projective coordinates. A triple `P` is not the same term as `![P x, P y, P z]`, and the lemma `fin3_def` converts between them.

### Exercises

1. (A) Show that $(1, 1, 0)$ satisfies the Jacobian equation of each Weierstrass curve, and that $W_X = -3$ and $W_Y = 2$ there. *Hint:* Put $Z = 0$.
2. (A) On $y^2 = x^3 - x$ over $\mathbb{F}_5$, compute the double of $(3, 2, 1)$ and check the result with Section 2. *Hint:* $U = -27 + 1 = 4$ and $V = 4$.
3. (A) Check the Euler relation at the triple $(2, 1, 1)$ on $y^2 = x^3 - x$ over $\mathbb{F}_5$. *Hint:* $W_Z = 4XZ^3$ for this curve.
4. (B) Show that two triples $P$ and $Q$ with $z_1 = z_2 \neq 0$ are equivalent only if they are equal. *Hint:* $u z = z$ forces $u = 1$.
5. (B) Show that the double of a nonsingular triple with $z = 0$ is $x^2 \cdot (1, 1, 0)$. *Hint:* $V = 2y$ and $U = -3x^2$ at $z = 0$, and $y^2 = x^3$.
6. (B) Show that $A_X(u \cdot P, v \cdot Q) = (uv)^4 A_X(P, Q)$ and $A_Z(u \cdot P, v \cdot Q) = (uv)^2 A_Z(P, Q)$. *Hint:* Each monomial of $A_X$ has weighted degree $4$ in each of $P$ and $Q$.
7. (C) Verify the first identity of the addition formula. *Hint:* Expand $N^2$, and use the two equations to remove $y_1^2$ and $y_2^2$.
8. (C) Count the field multiplications in the double of a triple when $a_1 = a_2 = a_3 = 0$, and compare with the affine formula, which needs one inversion. *Hint:* $D_Z = 2yz$ and $D_X = U^2 - 8xy^2$ in this case.

### Notes and history

Coordinates with weights $2, 3, 1$ are called Jacobian coordinates in the literature on elliptic curves. Silverman, *The Arithmetic of Elliptic Curves*, is the reference of the Mathlib files.

The Mathlib Author of the files `Jacobian.Basic`, `Jacobian.Formula` and `Jacobian.Point` is David Kurniadi Angdinata.

### Reference

<?reference?>
