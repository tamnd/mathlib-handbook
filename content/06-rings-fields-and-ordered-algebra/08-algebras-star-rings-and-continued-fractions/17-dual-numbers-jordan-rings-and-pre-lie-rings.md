---
title: Dual numbers, Jordan rings and pre-Lie rings
kind: theory
modules:
  - Mathlib.Algebra.DualNumber
  - Mathlib.Algebra.Jordan.Basic
  - Mathlib.Algebra.NonAssoc.PreLie.Basic
explains:
  E2: [DualNumber, DualNumber.eps, two_nsmul_lie_lmul_lmul_add_add_eq_zero, LeftPreLieRing, RightPreLieRing, LeftPreLieAlgebra, RightPreLieAlgebra]
  E1: auto
lower:
  DualNumber: "the special case of the trivial square-zero extension of Section 6 with M = R"
  DualNumber.eps: "the generator of the dual numbers; each of its properties is a one line computation"
  two_nsmul_lie_lmul_lmul_add_add_eq_zero: "the linearized Jordan identity, a step in the theory of Jordan algebras"
  LeftPreLieRing: "a class of non-associative rings; its main use is the Lie bracket of Section 10"
  RightPreLieRing: "the mirror form of LeftPreLieRing through the opposite ring"
  LeftPreLieAlgebra: "LeftPreLieRing with compatible scalars; the theory is the same"
  RightPreLieAlgebra: "RightPreLieRing with compatible scalars; the theory is the same"
families: []
requires: [V06.C01, V06.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Dual numbers, Jordan rings and pre-Lie rings

### Overview

Section 10 lists the library of dual numbers, Jordan algebras and pre-Lie rings. This section gives the definitions and the proofs behind three facts of that library. The ring of dual numbers $R[\varepsilon]$ adds to a ring $R$ an element $\varepsilon$ with $\varepsilon^2 = 0$. It computes first derivatives: $p(a + \varepsilon) = p(a) + p'(a)\varepsilon$ for a polynomial $p$. A commutative Jordan ring satisfies the Jordan identity $(ab)(aa) = a(b(aa))$, and the second result is the linearized form of this identity, in which $a$ is replaced by three independent elements. A pre-Lie ring has an associator that is symmetric in two of its arguments. The third result says that the opposite ring exchanges the left and the right forms. Section 10 proves that each left pre-Lie ring is Lie-admissible, so its commutator is a Lie bracket.

In this section a ring need not be associative or have a unit, unless the text says so. For elements $x, y, z$ of a ring the associator is
$$\operatorname{assoc}(x, y, z) = (xy)z - x(yz).$$
It is zero for all arguments exactly when the ring is associative. For $a$ in a ring $A$, the map $L_a : A \to A$ is $L_a(x) = ax$. It is additive, and $L_{a+b} = L_a + L_b$. For two additive maps $S, T$ of $A$, the commutator is $[S, T] = ST - TS$.

### Definitions

**Definition (Dual numbers).** Let $R$ be a ring with a unit. The ring of *dual numbers* $R[\varepsilon]$ is the set $R \times R$ with the componentwise sum and the product
$$(a, a')(b, b') = (ab, \ a b' + a' b).$$
The element $\varepsilon = (0, 1)$ is the *dual unit*, and the element $(a, 0)$ is written $a$.

The dual numbers are the trivial square-zero extension $R \oplus M$ of Section 6 with the bimodule $M = R$. So the ring axioms, the unit $(1, 0)$ and the map $a \mapsto (a, 0)$ come from Section 6. The second part $a'$ of $(a, a')$ is the *dual part*. It behaves as a first derivative, as the theorems below show.

::: mathlib
`DualNumber` · `Mathlib.Algebra.DualNumber`

`DualNumber R` is an abbreviation for `TrivSqZeroExt R R`, with the notation `R[ε]` in the scope `DualNumber`. So all the lemmas of Section 6 apply, and the two parts of `x` are `x.fst` and `x.snd`. The product rule for the parts is `DualNumber.snd_mul`.

<?decl DualNumber?>
:::

::: mathlib
`DualNumber.eps` · `Mathlib.Algebra.DualNumber`

`DualNumber.eps` is `TrivSqZeroExt.inr 1`, with the notation `ε`. Its parts are `DualNumber.fst_eps` and `DualNumber.snd_eps`. The basic rules are `DualNumber.eps_mul_eps`, `DualNumber.eps_pow_two` and `DualNumber.commute_eps_left`.

<?decl DualNumber.eps?>
:::

**Definition (Commutative Jordan ring).** A *commutative Jordan ring* is a commutative ring $A$, not necessarily associative and without a unit, in which
$$(ab)(aa) = a(b(aa)) \quad \text{for all } a, b \in A.$$

Each commutative associative ring is a commutative Jordan ring. The main example of a ring that is Jordan and not associative is an associative ring with the product $x \circ y = (xy + yx)/2$, when $2$ is invertible. Mathlib writes the condition as the class `IsCommJordan A` on a commutative magma.

**Definition (Pre-Lie ring).** A ring $L$, not necessarily associative and without a unit, is a *left pre-Lie ring* if
$$\operatorname{assoc}(x, y, z) = \operatorname{assoc}(y, x, z) \quad \text{for all } x, y, z \in L,$$
and a *right pre-Lie ring* if $\operatorname{assoc}(x, y, z) = \operatorname{assoc}(x, z, y)$ for all $x, y, z$. Let $R$ be a commutative ring with a unit. A *left* or *right pre-Lie algebra* over $R$ is a left or right pre-Lie ring $L$ with an $R$-module structure such that $(rx)y = r(xy) = x(ry)$ for $r \in R$ and $x, y \in L$.

Each associative ring is a left and a right pre-Lie ring, since all its associators are zero. The pre-Lie identity is the weaker condition under which the commutator $xy - yx$ is still a Lie bracket.

::: mathlib
`LeftPreLieRing` · `Mathlib.Algebra.NonAssoc.PreLie.Basic`

`LeftPreLieRing L` extends `NonUnitalNonAssocRing L` with the field `assoc_symm'`: `associator x y z = associator y x z`. The rule for use is `LeftPreLieRing.assoc_symm`. The instance `LeftPreLieRing.instLieAdmissibleRing` of Section 10 gives the Lie bracket.

<?decl LeftPreLieRing?>
:::

::: mathlib
`RightPreLieRing` · `Mathlib.Algebra.NonAssoc.PreLie.Basic`

`RightPreLieRing L` extends `NonUnitalNonAssocRing L` with `associator x y z = associator x z y`, used through `RightPreLieRing.assoc_symm`.

<?decl RightPreLieRing?>
:::

::: mathlib
`LeftPreLieAlgebra` · `Mathlib.Algebra.NonAssoc.PreLie.Basic`

`LeftPreLieAlgebra R L` takes `[CommRing R]` and `[LeftPreLieRing L]` and extends `Module R L`, `IsScalarTower R L L` and `SMulCommClass R L L`. The last two classes are the rules $(rx)y = r(xy)$ and $x(ry) = r(xy)$.

<?decl LeftPreLieAlgebra?>
:::

::: mathlib
`RightPreLieAlgebra` · `Mathlib.Algebra.NonAssoc.PreLie.Basic`

`RightPreLieAlgebra R L` is the same for `[RightPreLieRing L]`. Since the module structure is a mixin over the ring class, one ring can carry the structure for several rings of scalars.

<?decl RightPreLieAlgebra?>
:::

### Theorems and proofs

The first result makes precise the claim of the Overview that the dual part is a derivative. It is the reason that the dual numbers appear in automatic differentiation.

**Proposition (Polynomials on dual numbers).** Let $R$ be a commutative ring with a unit, let $p \in R[X]$, and let $a, b \in R$. Then in $R[\varepsilon]$,
$$p(a + b\varepsilon) = p(a) + p'(a)\, b\, \varepsilon,$$
where $p'$ is the formal derivative of $p$.

*Proof.* Both sides are additive in $p$ and $R$-linear, so it is sufficient to prove the claim for $p = X^n$. The element $b\varepsilon$ commutes with $a$, and $(b\varepsilon)^k = 0$ for $k \ge 2$ because $\varepsilon^2 = 0$. The binomial theorem gives $(a + b\varepsilon)^n = a^n + n a^{n-1} b \varepsilon$, since only the terms for $k = 0$ and $k = 1$ remain. The derivative of $X^n$ is $n X^{n-1}$, so the right side is also $a^n + n a^{n-1} b \varepsilon$. $\square$

The library has the computation for one power as `TrivSqZeroExt.snd_pow`: the dual part of $x^n$ is $n x_0^{n-1} x_1$. The product rule `DualNumber.snd_mul` is the rule $(fg)' = f g' + f' g$ in the same form.

The second result is a step in the theory of Jordan algebras. The Jordan identity is of degree $3$ in $a$. Many arguments need an identity that is linear in each variable, and linearization gives it.

**Proposition (Linearized Jordan identity).** Let $A$ be a commutative Jordan ring. Then for all $a, b, c \in A$,
$$2\big([L_a, L_{bc}] + [L_b, L_{ca}] + [L_c, L_{ab}]\big) = 0.$$

*Proof.* Since $A$ is commutative, $(ab)(aa) = (aa)(ab) = L_{aa} L_a (b)$ and $a(b(aa)) = a((aa)b) = L_a L_{aa}(b)$. So the Jordan identity says that $F(a) = [L_a, L_{aa}]$ is $0$ for each $a$. Put $T(x, y, z) = [L_x, L_{yz}]$. The map $T$ is additive in each argument, because the product is biadditive, $x \mapsto L_x$ is additive and the commutator is biadditive. Also $T(x, y, z) = T(x, z, y)$ by commutativity, and $F(a) = T(a, a, a)$. Expand
$$F(a + b + c) - F(a + b) - F(b + c) - F(c + a) + F(a) + F(b) + F(c).$$
Each term $T(u, v, w)$ in which one of $a, b, c$ does not occur cancels, and the six terms with $a, b, c$ in some order remain. They are $2\big(T(a, b, c) + T(b, c, a) + T(c, a, b)\big)$ by the symmetry of $T$ in the last two arguments. Each value of $F$ is $0$, so this sum is $0$. $\square$

::: mathlib
`two_nsmul_lie_lmul_lmul_add_add_eq_zero` · `Mathlib.Algebra.Jordan.Basic`

The statement takes `[NonUnitalNonAssocCommRing A] [IsCommJordan A]` and three elements. The operators $L_x$ are `AddMonoid.End.mulLeft x`, and the bracket is the commutator in the ring of additive endomorphisms. The factor is `2 •`, so the result does not need $2$ to be invertible. The version with two variables is `two_nsmul_lie_lmul_lmul_add_eq_lie_lmul_lmul_add`, and the identity $[L_a, L_{aa}] = 0$ is `commute_lmul_lmul_sq`.

<?decl two_nsmul_lie_lmul_lmul_add_add_eq_zero?>
:::

When $2$ is invertible in $A$, the result gives $[L_a, L_{bc}] + [L_b, L_{ca}] + [L_c, L_{ab}] = 0$. This is the form of the identity in the textbooks.

The third result explains why Mathlib needs both kinds of pre-Lie ring, and why the theory of one kind gives the theory of the other.

**Proposition (Opposite pre-Lie rings).** If $L$ is a left pre-Lie ring, then the opposite ring $L^{\mathrm{op}}$ is a right pre-Lie ring. If $L$ is a right pre-Lie ring, then $L^{\mathrm{op}}$ is a left pre-Lie ring.

*Proof.* Write $x * y = yx$ for the product of $L^{\mathrm{op}}$, and $\operatorname{assoc}^{\mathrm{op}}$ for its associator. Then
$$\operatorname{assoc}^{\mathrm{op}}(x, y, z) = (x * y) * z - x * (y * z) = z(yx) - (zy)x = -\operatorname{assoc}(z, y, x).$$
Let $L$ be left pre-Lie. Then $\operatorname{assoc}(z, y, x) = \operatorname{assoc}(y, z, x)$, so $\operatorname{assoc}^{\mathrm{op}}(x, y, z) = -\operatorname{assoc}(y, z, x) = \operatorname{assoc}^{\mathrm{op}}(x, z, y)$. This is the right pre-Lie identity. The second claim has the same proof with the roles of the two identities exchanged. $\square$

Mathlib states the two claims as the instances `LeftPreLieRing.instRightPreLieRingMulOpposite` and `RightPreLieRing.instLeftPreLieRingMulOpposite`. With them, the instance `LeftPreLieRing.instLieAdmissibleRing` of Section 10 also applies to $L^{\mathrm{op}}$ for a right pre-Lie ring $L$.

### Examples

**Example (A derivative by dual numbers).** Let $p = X^3 - 2X$ in $\mathbb{Z}[X]$ and compute $p(2 + \varepsilon)$ in $\mathbb{Z}[\varepsilon]$. The binomial theorem gives $(2 + \varepsilon)^3 = 8 + 12\varepsilon$, since the terms with $\varepsilon^2$ and $\varepsilon^3$ are $0$. So $p(2 + \varepsilon) = 8 + 12\varepsilon - 4 - 2\varepsilon = 4 + 10\varepsilon$. The real part is $p(2) = 4$, and the dual part is $p'(2) = 3 \cdot 4 - 2 = 10$, as the first proposition says. One evaluation in $\mathbb{Z}[\varepsilon]$ gives the value and the derivative together.

**Example (The Jordan product of matrices).** Let $A$ be the ring $M_2(\mathbb{Q})$ with the new product $x \circ y = \tfrac12 (xy + yx)$. This product is commutative, and $x \circ x = x^2$. Let $l_a$ and $r_a$ be the left and the right multiplications for the old product. Then the left multiplication for $\circ$ is $L_a = \tfrac12 (l_a + r_a)$, and $L_{a \circ a} = \tfrac12 (l_{a^2} + r_{a^2})$. Each $l$ commutes with each $r$ by associativity, $l_a$ commutes with $l_{a^2}$, and $r_a$ commutes with $r_{a^2}$. So $[L_a, L_{a \circ a}] = 0$, and $A$ is a commutative Jordan ring. It is not associative. With the matrix units $e_{11}, e_{12}, e_{21}$, the product $e_{11} \circ e_{12}$ is $\tfrac12 e_{12}$, so $(e_{11} \circ e_{12}) \circ e_{21} = \tfrac14 I$. But $e_{12} \circ e_{21} = \tfrac12 I$, so $e_{11} \circ (e_{12} \circ e_{21}) = \tfrac12 e_{11}$.

**Example (A pre-Lie product on polynomials).** Let $R$ be a commutative ring with a unit, and give the additive group $R[X]$ the product $f \triangleright g = f g'$. This product is biadditive. Its associator is
$$\operatorname{assoc}(f, g, h) = (f g') h' - f (g h')' = f g' h' - f g' h' - f g h'' = -f g h''.$$
The result is symmetric in $f$ and $g$, so $R[X]$ with $\triangleright$ is a left pre-Lie ring. It is not associative when $2 \ne 0$ in $R$: $\operatorname{assoc}(1, 1, X^2) = -2$. By Section 10, the commutator $f g' - g f'$ is a Lie bracket on $R[X]$. This is the one-variable case of the vector fields of Section 10.

### The library around it

Section 10 of this chapter lists the library of the three modules. It also states and proves the universal property `DualNumber.lift` and the isomorphism `Quaternion.dualNumberEquiv` of the dual quaternions. The main entries for this section are these:

- `DualNumber.snd_mul`: the dual part of $xy$ is $x_0 y_1 + x_1 y_0$.
- `TrivSqZeroExt.snd_pow`: over a commutative base, the dual part of $x^n$ is $n x_0^{n-1} x_1$.
- `DualNumber.algHom_ext`: two $R$-algebra maps from $R[\varepsilon]$ that agree on $\varepsilon$ are equal.
- `IsCommJordan.lmul_comm_rmul_rmul`: the Jordan identity $(ab)(aa) = a(b(aa))$ of the class `IsCommJordan`.
- `commute_lmul_lmul_sq`: the operators $L_a$ and $L_{aa}$ commute in a Jordan ring.
- `two_nsmul_lie_lmul_lmul_add_eq_lie_lmul_lmul_add`: the identity with two variables, $2([L_a, L_{ab}] + [L_b, L_{ba}]) = [L_{aa}, L_b] + [L_{bb}, L_a]$.
- `LeftPreLieRing.assoc_symm` and `RightPreLieRing.assoc_symm`: the two pre-Lie identities.
- `associator_apply`: the associator is $(xy)z - x(yz)$.

### Exercises

1. (A) Compute $(1 + 2\varepsilon)^5$ in $\mathbb{Z}[\varepsilon]$ with the first proposition, and check the result with `TrivSqZeroExt.snd_pow`.
2. (A) Show that $a + b\varepsilon$ is a unit of $R[\varepsilon]$ if $a$ is a unit of $R$, and that its inverse is $a^{-1} - a^{-2} b \varepsilon$ when $R$ is commutative.
3. (B) Let $p, q \in R[X]$. Use the first proposition to prove the product rule $(pq)' = p'q + pq'$ for the formal derivative. Hint: evaluate $pq$ at $X + \varepsilon$ in $R[X][\varepsilon]$.
4. (B) Prove the identity with two variables, `two_nsmul_lie_lmul_lmul_add_eq_lie_lmul_lmul_add`, from $F(a + b) - F(a) - F(b) = 0$, with the notation of the proof of the second proposition.
5. (B) Put $a = b = c$ in the second proposition and show that the result is $6[L_a, L_{aa}] = 0$. Explain why this is weaker than the Jordan identity in a ring with $6 x = 0$ for each $x$, and why it is equivalent to the Jordan identity when $6$ is invertible.
6. (B) Show that the product $f \triangleright g = f' g$ on $R[X]$ is a right pre-Lie ring by the third proposition, applied to the example of polynomials.
7. (B) Show that an associative ring is a left and a right pre-Lie ring. Find a left pre-Lie ring that is not a right pre-Lie ring.
8. (C) Let $L$ be a left pre-Lie ring. Show that $[x, y] = xy - yx$ satisfies $[[x, y], z] + [[y, z], x] + [[z, x], y] = 0$ by the sum of the six associators, without the instance of Section 10.

### Notes and history

The dual numbers are the ring $R[X]/(X^2)$. They give the tangent vectors in algebraic geometry: a map from the spectrum of $k[\varepsilon]$ to a scheme is a point with a tangent vector. In computer science they are the forward mode of automatic differentiation, by the first proposition. The dual quaternions of Section 10 apply the same idea to the quaternions and describe the rigid motions of space. Jordan algebras come from the algebra of observables in quantum mechanics, where the product $\tfrac12 (xy + yx)$ of two self-adjoint operators is again self-adjoint. Linearization is the standard method of the theory: when $6$ is invertible, the linear identity of the second proposition is equivalent to the Jordan identity. Pre-Lie algebras appear in the deformation theory of associative algebras, in the theory of rooted trees and in numerical methods for differential equations, where the product of two vector fields is the product of the third example.

### Reference

<?reference?>
