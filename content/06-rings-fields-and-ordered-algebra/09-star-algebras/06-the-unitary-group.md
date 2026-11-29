---
title: The unitary group
kind: theory
modules:
  - Mathlib.Algebra.Star.Unitary
explains:
  E3: [unitary]
  E2: [Unitary.mem_iff, Unitary.star_mem, Unitary.star_eq_inv, Unitary.instGroupSubtypeMemSubmonoidUnitary, IsUnit.mem_unitary_iff_star_mul_self, Unitary.mem_iff_star_mul_self, isStarNormal_of_mem_unitary, Unitary.mem_iff_eq_one_or_eq_neg_one, Unitary.map]
  E1: auto
families: []
requires: [V06.C01, V06.C08]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The unitary group

### Overview

Section 3 describes the library for unitary elements. This section gives their theory in full. An element $u$ of a star monoid is unitary if $u^* u = 1$ and $u u^* = 1$, that is, if $u$ is a unit whose inverse is its star. In $\mathbb{C}$ with conjugation these are the complex numbers of absolute value $1$, and in $M_n(\mathbb{C})$ with the conjugate transpose they are the unitary matrices of linear algebra. The first theorem shows that the unitary elements form a group, closed under the star. The second theorem shows when one of the two equations is enough, and a counterexample shows that in general it is not. The third theorem collects three consequences: unitary elements are normal, star homomorphisms keep them, and with the trivial star in a ring with no zero divisors they are only $1$ and $-1$.

In Mathlib the set of unitary elements is the submonoid `unitary R`.

### Definitions

**Definition (Unitary element).** Let $R$ be a monoid with a star that reverses products, $(x y)^* = y^* x^*$, as in Chapter 8. An element $u \in R$ is unitary if
$$u^* u = 1 \quad \text{and} \quad u u^* = 1.$$
The set of unitary elements of $R$ is written $U(R)$.

The definition asks for both equations, so a unitary element is a unit with $u^{-1} = u^*$. The star of $1$ is $1$, since $1^* = 1^* \cdot 1 = 1^* \cdot (1^*)^* = (1^* \cdot 1)^* = 1$. So $1 \in U(R)$. For a commutative monoid the two equations are the same. In a ring with the trivial star $x^* = x$, an element is unitary if and only if $u^2 = 1$. The notion is the algebraic form of an isometry onto: in $M_n(\mathbb{C})$ the equation $u^* u = 1$ says that the columns of $u$ are orthonormal, and then $u$ keeps the standard inner product.

::: mathlib
`unitary` · `Mathlib.Algebra.Star.Unitary`

The submonoid `unitary R : Submonoid R` for `[Monoid R] [StarMul R]`. Its membership lemma is `Unitary.mem_iff : U ∈ unitary R ↔ star U * U = 1 ∧ U * star U = 1`. The subtype carries a group structure, `Unitary.instGroupSubtypeMemSubmonoidUnitary`, and the other lemmas are in the namespace `Unitary`.

<?decl unitary?>
:::

### Theorems and proofs

**Theorem (The unitary group).** Let $R$ be a star monoid.

1. $U(R)$ is a submonoid of $R$, and it is closed under the star.
2. With the product of $R$, $U(R)$ is a group, and the inverse of $u$ is $u^*$.
3. If $R$ is commutative, the group $U(R)$ is commutative.

*Proof.* (1) The element $1$ is unitary, by the remark after the definition. Let $u, v \in U(R)$. Then
$$(u v)^* (u v) = v^* u^* u v = v^* v = 1, \qquad (u v)(u v)^* = u v v^* u^* = u u^* = 1.$$
So $u v \in U(R)$. Next $(u^*)^* = u$, so the two equations for $u^*$ are $u u^* = 1$ and $u^* u = 1$, which are the equations for $u$ in the other order. So $u^* \in U(R)$.

(2) By (1), $U(R)$ is a monoid with the product of $R$, and $u^*$ is in $U(R)$. The two equations say that $u^*$ is a two-sided inverse of $u$. So each element has an inverse in $U(R)$, and $U(R)$ is a group. The inverse of a unit is unique, so it is $u^*$.

(3) The product of $U(R)$ is the product of $R$. $\square$

::: mathlib
`Unitary.star_eq_inv` · `Mathlib.Algebra.Star.Unitary`

Part (2) gives `Unitary.star_eq_inv : star U = U⁻¹` for `U : unitary R`. The closure under the star is `Unitary.star_mem`. Part (3) is the instance `Unitary.instCommGroupSubtypeMemSubmonoidUnitary` for a `CommMonoid R`.

<?decl Unitary.star_eq_inv?>
:::

**Theorem (When one equation is enough).** Let $R$ be a star monoid and $u \in R$.

1. If $u$ is a unit and $u^* u = 1$, then $u$ is unitary.
2. If $R$ is commutative and $u^* u = 1$, then $u$ is unitary.

*Proof.* (1) Let $v$ be the inverse of $u$. Then $u^* = u^* (u v) = (u^* u) v = v$. So $u u^* = u v = 1$.

(2) In a commutative monoid $u u^* = u^* u = 1$. $\square$

::: mathlib
`IsUnit.mem_unitary_iff_star_mul_self` · `Mathlib.Algebra.Star.Unitary`

Part (1): `IsUnit u → (u ∈ unitary R ↔ star u * u = 1)`. Part (2) is `Unitary.mem_iff_star_mul_self`, and `Unitary.mem_iff_self_mul_star` is the form with $u u^* = 1$.

<?decl IsUnit.mem_unitary_iff_star_mul_self?>
:::

**Theorem (Consequences).** Let $R$ be a star monoid and $u \in U(R)$.

1. $u$ is normal: $u^* u = u u^*$.
2. If $f : R \to S$ is a homomorphism of monoids with $f(x^*) = f(x)^*$, then $f(u) \in U(S)$.
3. Let $R$ be a ring with the trivial star $x^* = x$ and with no zero divisors. Then $U(R) = \{1, -1\}$.

*Proof.* (1) Both sides are $1$.

(2) $f(u)^* f(u) = f(u^*) f(u) = f(u^* u) = f(1) = 1$, and in the same way $f(u) f(u)^* = 1$.

(3) With the trivial star, $u$ is unitary if and only if $u^2 = 1$. Then $(u - 1)(u + 1) = u^2 + u - u - 1 = 0$. Since $R$ has no zero divisors, $u = 1$ or $u = -1$. Conversely $1^2 = (-1)^2 = 1$. $\square$

::: mathlib
`Unitary.mem_iff_eq_one_or_eq_neg_one` · `Mathlib.Algebra.Star.Unitary`

Part (3) for `[Ring R] [StarRing R] [TrivialStar R] [NoZeroDivisors R]`. Part (1) is `isStarNormal_of_mem_unitary`. Part (2) is `Unitary.map`, which restricts a star monoid homomorphism to the unitary elements.

<?decl Unitary.mem_iff_eq_one_or_eq_neg_one?>
:::

### Examples

**Example (The unit circle).** In $\mathbb{C}$ with conjugation, $\bar z z = |z|^2$. So $U(\mathbb{C})$ is the circle $\{z : |z| = 1\}$, a commutative group. The elements $e^{i \theta} = \cos \theta + i \sin \theta$ are all unitary.

**Example (Rotations).** In $M_2(\mathbb{R})$ with the transpose, the matrix
$$\begin{pmatrix} \cos \theta & -\sin \theta \\ \sin \theta & \cos \theta \end{pmatrix}$$
is unitary, since its transpose is the rotation by $-\theta$. The group $U(M_2(\mathbb{R}))$ is the orthogonal group $O(2)$, and it is not commutative: a rotation by a quarter turn and the reflection $\begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$ do not commute. In $M_n(K)$ over a field, $u^* u = 1$ gives $u u^* = 1$, because a square matrix with a left inverse is invertible. So part (1) of the second theorem applies.

**Example (The Gaussian integers).** In $\mathbb{Z}[i]$ with conjugation, $u = a + b i$ is unitary if and only if $a^2 + b^2 = 1$. So $U(\mathbb{Z}[i]) = \{1, -1, i, -i\}$, the group of units of $\mathbb{Z}[i]$. With the trivial star, part (3) of the third theorem gives $\{1, -1\}$ instead, since $i^2 = -1 \neq 1$.

**Example (Quaternions).** In $\mathbb{H}$ with the conjugation of Chapter 8, $q^* q = a^2 + b^2 + c^2 + d^2$ for $q = a + b i + c j + d k$. So the unitary quaternions are the quaternions of norm $1$. They form a group that is not commutative, since $i j = k$ and $j i = -k$.

**Counterexample (One equation is not enough).** Let $R$ be the ring of matrices $(x_{m n})_{m, n \in \mathbb{N}}$ with integer entries that have finitely many nonzero entries in each row and in each column. The product $(x y)_{m n} = \sum_k x_{m k} y_{k n}$ is a finite sum, and $R$ with the transpose as star is a star ring. Let $s$ be the shift, with $s_{m+1, m} = 1$ and the other entries $0$. Then $s^* s = 1$, but $s s^*$ is the identity matrix with the entry at $(0, 0)$ replaced by $0$. So $s$ is not unitary. It is not a unit either, which agrees with the second theorem.

### The library around it

The file `Mathlib.Algebra.Star.Unitary` holds the whole theory. The membership lemmas are `Unitary.mem_iff`, `Unitary.star_mul_self_of_mem` and `Unitary.mul_star_self_of_mem`. The group structure on the subtype has `Unitary.star_eq_inv` and `Unitary.coe_star`, and `Unitary.toUnits` sends a unitary element to the group of units, injectively by `Unitary.toUnits_injective`. For a group with a star, `unitarySubgroup` gives the same set as a subgroup. The unitary elements of a product are computed by `Prod.mem_unitary_iff` and `Pi.mem_unitary_iff`, as the families of unitary elements. Section 3 continues with the inner automorphisms $x \mapsto u x u^*$ and with the unitary $2 p - 1$ of a star projection $p$.

**Common errors of a learner.**

- The set `unitary R` is a `Submonoid`, not a `Subgroup`, because $R$ need not be a group. The group is the subtype.
- In a noncommutative ring `star U * U = 1` alone does not give `U ∈ unitary R`. Use `IsUnit.mem_unitary_iff_star_mul_self` when `U` is known to be a unit.

### Exercises

1. (A) Show that $\frac{3}{5} + \frac{4}{5} i$ is unitary in $\mathbb{C}$, and find its inverse.
2. (A) Find all the unitary elements of $\mathbb{Z} \times \mathbb{Z}$ with the trivial star, and of $\mathbb{Z}/8$ with the trivial star.
3. (B) Let $u$ be unitary and $x$ self-adjoint. Show that $u x u^*$ is self-adjoint and that $u^* x u$ is self-adjoint.
4. (B) Let $R$ be a commutative star ring and $u$ unitary. Show that $(u + u^*)/2$ is self-adjoint when $2$ is a unit, and compute it for $u = e^{i \theta}$ in $\mathbb{C}$.
5. (B) Show that the map $U(R) \to U(R)$, $u \mapsto u^*$, is an isomorphism from $U(R)$ to its opposite group.
6. (C) In the ring of the counterexample, show that $s$ has a left inverse but no right inverse, and that $1 - s s^*$ is a star projection.

### Notes and history

The word unitary comes from the theory of Hilbert spaces, where a unitary operator is a linear map onto that keeps the inner product. The algebraic definition by $u^* u = 1 = u u^*$ is the one of the theory of C*-algebras, and the shift operator of the counterexample is the standard example of an isometry that is not unitary.

### Reference

<?reference?>
