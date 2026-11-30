---
title: The theorem of Fuglede, sums of unitaries and approximate units
kind: theory
modules:
  - Mathlib.Analysis.CStarAlgebra.Fuglede
  - Mathlib.Analysis.CStarAlgebra.Unitary.Span
  - Mathlib.Analysis.CStarAlgebra.ApproximateUnit
explains:
  E3: [fuglede_putnam_rosenblum, CStarAlgebra.exists_sum_four_unitary, CStarAlgebra.increasingApproximateUnit]
  E2: [isStarNormal_iff_forall_exp_mul_exp_mem_unitary, CStarAlgebra.span_unitary, CStarAlgebra.directedOn_nonneg_ball, CFC.monotoneOn_one_sub_one_add_inv, Set.InvOn.one_sub_one_add_inv]
  E1: auto
lower:
  isStarNormal_iff_forall_exp_mul_exp_mem_unitary: "a characterization of normal elements by exponentials, proved by a comparison of the terms of order two of two power series"
  CStarAlgebra.span_unitary: "a direct corollary of exists_sum_four_unitary"
  CStarAlgebra.directedOn_nonneg_ball: "a step in the proof of increasingApproximateUnit, which this section proves as Lemma 5"
  CFC.monotoneOn_one_sub_one_add_inv: "a step in the proof of increasingApproximateUnit, from the operator monotonicity of the inverse"
  Set.InvOn.one_sub_one_add_inv: "an identity of real functions, checked by a short computation"
families: []
requires: [V07, V13, V16.C01, V16.C02, V16.C06, V16.C09]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The theorem of Fuglede, sums of unitaries and approximate units

### Overview

This section proves three structure theorems on a C*-algebra $A$ that Sections 3 and 6 state without full proofs. The first is the theorem of Fuglede, Putnam and Rosenblum: if $a$ and $b$ are normal and $x a = b x$, then $x a^* = b^* x$. In particular, an element that commutes with a normal element $a$ also commutes with $a^*$. In finite dimension this is a statement about eigenspaces, but in a general C*-algebra there are no eigenvectors, and the proof of Rosenblum uses the theorem of Liouville for functions with values in $A$.

The second theorem says that each element $x$ of a unital C*-algebra is a sum $\sum_{i=1}^{4} c_i u_i$ of four unitaries $u_i$ with complex coefficients $|c_i| \le \|x\| / 2$. So the unitaries span $A$, and a linear map on $A$ is fixed by its values on the unitary group.

The third theorem constructs an approximate unit in a C*-algebra with no unit. The set $\Lambda$ of positive elements of norm less than $1$ is directed by the order of Section 3, and the net of the elements of $\Lambda$ satisfies $e a \to a$ and $a e \to a$ for each $a$. In Mathlib the net is a filter on $A$.

The three proofs use the continuous functional calculus of Sections 2 and 9, the operator monotonicity of the inverse from Section 3, and the exponential series in a Banach algebra.

### Definitions

Let $A$ be a C*-algebra. An element $a$ is *normal* if $a^* a = a a^*$, *self-adjoint* if $a^* = a$, and *skew-adjoint* if $a^* = -a$. If $A$ has a unit, an element $u$ is *unitary* if $u^* u = u u^* = 1$. The unitaries form a group $U(A)$, and each unitary has norm $1$ in a nonzero algebra, by the C*-identity. For $x$, $a$, $b$ in a monoid, $x$ *semiconjugates* $a$ to $b$ if $x a = b x$. In Lean this is `SemiconjBy x a b`.

The *exponential* of $c \in A$ is $e^c = \sum_{n \ge 0} c^n / n!$, a series that converges absolutely in the Banach algebra $A$. In Lean this is `NormedSpace.exp`. It satisfies $e^{c + d} = e^c e^d$ when $c d = d c$, and $(e^c)^* = e^{c^*}$, since the star operation is continuous and maps the partial sums of one series to the partial sums of the other. So if $c$ is skew-adjoint, then $(e^c)^* e^c = e^{-c} e^c = e^0 = 1$, and in the same way $e^c (e^c)^* = 1$: the exponential of a skew-adjoint element is unitary. For a self-adjoint $h$, the element $i h$ is skew-adjoint, and the unitary $e^{i h}$ is `selfAdjoint.expUnitary`.

**Definition (increasing approximate unit).** Let $A$ be a C*-algebra with a partial order that makes it a star ordered ring. A filter $l$ on $A$ is an *approximate unit* if $x m \to m$ and $m x \to m$ along $l$ for each $m \in A$. It is an *increasing approximate unit* if, in addition, the elements of $l$ are eventually positive and eventually of norm at most $1$.

In Lean, this is the structure `Filter.IsIncreasingApproximateUnit l`, which extends `Filter.IsApproximateUnit l`. A filter replaces the net of the classical texts.

The canonical filter `CStarAlgebra.approximateUnit A` has the basis of the sets
$$U_a = \{ y \in A : a \le y, \ \|y\| \le 1 \}$$
for positive $a$ with $\|a\| < 1$, by `CStarAlgebra.hasBasis_approximateUnit`. These sets form a filter basis because the set $\Lambda = \{ a : 0 \le a, \ \|a\| < 1 \}$ is directed, which is Lemma 5 below.

### Theorems and proofs

**Theorem 1 (Fuglede, Putnam and Rosenblum).** Let $a$ and $b$ be normal elements of a C*-algebra $A$, and let $x \in A$ with $x a = b x$. Then $x a^* = b^* x$.

*Proof.* If $A$ has no unit, apply the result in the unitization of $A$, which is a unital C*-algebra that contains $A$. So suppose that $A$ has a unit. From $x a = b x$, induction gives $x a^n = b^n x$ for each $n$, and the exponential series gives $x e^{w a} = e^{w b} x$ for each $w \in \mathbb{C}$. Multiply on the left by $e^{-w b}$ to get
$$x = e^{-w b} x e^{w a}.$$
For $z \in \mathbb{C}$, define
$$F(z) = e^{z b^*} x e^{-z a^*}.$$
Apply the identity above with $w = \bar z$:
$$F(z) = e^{z b^*} e^{-\bar z b} \, x \, e^{\bar z a} e^{-z a^*}.$$
Since $b$ is normal, $z b^*$ and $\bar z b$ commute, so $e^{z b^*} e^{-\bar z b} = e^{z b^* - \bar z b}$. The element $c = z b^* - \bar z b$ satisfies $c^* = \bar z b - z b^* = -c$, so it is skew-adjoint, and $U(z) = e^{c}$ is unitary. In the same way, the normality of $a$ gives $e^{\bar z a} e^{-z a^*} = e^{\bar z a - z a^*} = V(z)$, which is unitary. So
$$\|F(z)\| = \|U(z) x V(z)\| \le \|U(z)\| \, \|x\| \, \|V(z)\| = \|x\|$$
for each $z$. The function $F$ is a product of two power series in $z$ with coefficients in $A$, so it is differentiable on all of $\mathbb{C}$. By the theorem of Liouville for functions with values in a complex Banach space, a bounded entire function is constant. So $F'(0) = 0$. The product rule gives $F'(0) = b^* x - x a^*$, and so $x a^* = b^* x$. $\blacksquare$

::: mathlib
`fuglede_putnam_rosenblum` · `Mathlib.Analysis.CStarAlgebra.Fuglede`

The statement takes a `NonUnitalCStarAlgebra A`, hypotheses `IsStarNormal a` and `IsStarNormal b`, and `SemiconjBy x a b`, and it concludes `SemiconjBy x (star a) (star b)`. The proof reduces to the unitization and uses `Differentiable.apply_eq_apply_of_bounded`, the theorem of Liouville. The case $a = b$ is `IsStarNormal.commute_star_right`.

<?decl fuglede_putnam_rosenblum?>
:::

**Corollary 2.** Let $A$ be a unital C*-algebra and $a \in A$. Then $a$ is normal if and only if $e^{t a} e^{-t a^*}$ is unitary for each real $t$.

*Proof.* If $a$ is normal, then $t a$ and $t a^*$ commute, so $e^{t a} e^{-t a^*} = e^{t (a - a^*)}$, and $t (a - a^*)$ is skew-adjoint. So the product is unitary. Conversely, let $u(t) = e^{t a} e^{-t a^*}$. Then $u(t)^* = e^{-t a} e^{t a^*}$, and $u(t)^* u(t) = 1$ gives $e^{t a^*} e^{t a} = e^{t a} e^{t a^*}$ for each real $t$. Both sides are power series in $t$. The terms of order $2$ are $\tfrac12 (a^*)^2 + a^* a + \tfrac12 a^2$ and $\tfrac12 a^2 + a a^* + \tfrac12 (a^*)^2$, and two power series that agree on $\mathbb{R}$ have the same coefficients. So $a^* a = a a^*$. $\blacksquare$

In Lean, Corollary 2 is `isStarNormal_iff_forall_exp_mul_exp_mem_unitary`, in the same file as Theorem 1. A consequence of Theorem 1 is also there. The theorem `CStarAlgebra.isMulCommutative_adjoin` says that a set of normal elements that commute in pairs generates a commutative star subalgebra. Its proof: by Theorem 1, each element of the set commutes with the adjoints of the others, so the generators and their adjoints commute in pairs.

**Theorem 3 (four unitaries).** Let $A$ be a unital C*-algebra and $x \in A$. Then there are unitaries $u_1, u_2, u_3, u_4$ and complex numbers $c_1, c_2, c_3, c_4$ with $|c_i| \le \|x\| / 2$ and
$$x = c_1 u_1 + c_2 u_2 + c_3 u_3 + c_4 u_4.$$

*Proof.* If $x = 0$, take $u_i = 1$ and $c_i = 0$. Otherwise let $y = x / \|x\|$, so $\|y\| = 1$. Write $y = h + i k$ with the real part $h = (y + y^*)/2$ and the imaginary part $k = (y - y^*)/(2i)$. Both are self-adjoint, and $\|h\| \le (\|y\| + \|y^*\|)/2 = 1$, and in the same way $\|k\| \le 1$.

First let $h$ be any self-adjoint element with $\|h\| \le 1$. Its spectrum is in $[-1, 1]$, so the function $t \mapsto \sqrt{1 - t^2}$ is continuous and real on the spectrum, and the functional calculus gives a self-adjoint element $s = \sqrt{1 - h^2}$ with $s^2 = 1 - h^2$. As a function of $h$, the element $s$ commutes with $h$. Let $u = h + i s$. Then
$$u^* u = (h - i s)(h + i s) = h^2 + s^2 + i (h s - s h) = h^2 + 1 - h^2 = 1,$$
and the same computation gives $u u^* = 1$. So $u$ is unitary, and $u + u^* = 2 h$, which gives $h = (u + u^*)/2$.

Apply this to $h$ and to $k$, with unitaries $u$ and $v$. Then $u^*$ and $v^*$ are also unitary, and
$$x = \|x\| (h + i k) = \tfrac{\|x\|}{2} u + \tfrac{\|x\|}{2} u^* + \tfrac{i \|x\|}{2} v + \tfrac{i \|x\|}{2} v^*.$$
Each coefficient has absolute value $\|x\| / 2$. $\blacksquare$

::: mathlib
`CStarAlgebra.exists_sum_four_unitary` · `Mathlib.Analysis.CStarAlgebra.Unitary.Span`

The statement gives a family `u : Fin 4 → unitary A` and coefficients `c : Fin 4 → ℂ` with `x = ∑ i, c i • ↑(u i)` and `‖c i‖ ≤ ‖x‖ / 2`. The unitary $h + i \sqrt{1 - h^2}$ is `IsSelfAdjoint.self_add_I_smul_cfcSqrt_sub_sq_mem_unitary`, with the square root `CFC.sqrt`, and the explicit sum is `CStarAlgebra.norm_smul_two_inv_smul_add_four_unitary`.

<?decl CStarAlgebra.exists_sum_four_unitary?>
:::

**Corollary 4.** The unitaries of a unital C*-algebra $A$ span $A$ as a complex vector space. $\blacksquare$

In Lean, Corollary 4 is `CStarAlgebra.span_unitary`. So a linear functional that is zero on each unitary is zero, and two continuous linear maps that agree on the unitary group are equal.

The next three results construct the approximate unit. Let $A$ be a C*-algebra with or without a unit, with the order of Section 3. If $A$ has no unit, the computations below take place in its unitization, which is a unital C*-algebra that contains $A$ as a closed ideal. Let
$$f(t) = 1 - (1 + t)^{-1} = \frac{t}{1 + t}, \qquad g(s) = s (1 - s)^{-1} = \frac{s}{1 - s}.$$
The function $f$ maps $[0, \infty)$ onto $[0, 1)$, the function $g$ maps $[0, 1)$ onto $[0, \infty)$, and a short computation gives $f(g(s)) = s$ and $g(f(t)) = t$. Both functions are $0$ at $0$, so the functional calculus with no unit applies them to positive elements of $A$, and the results are again in $A$.

**Lemma 5 (the set $\Lambda$ is directed).** The map $x \mapsto f(x)$ is monotone on the positive elements, and it maps them into $\Lambda = \{ a : 0 \le a, \ \|a\| < 1 \}$. For $a, b \in \Lambda$ there is a $c \in \Lambda$ with $a \le c$ and $b \le c$.

*Proof.* Let $0 \le x \le y$. Then $1 \le 1 + x \le 1 + y$, so both $1 + x$ and $1 + y$ are positive and invertible, with spectrum in $[1, \infty)$. The inverse is operator antitone on positive invertible elements, by Section 3, so $(1 + y)^{-1} \le (1 + x)^{-1}$. This gives $f(x) = 1 - (1 + x)^{-1} \le 1 - (1 + y)^{-1} = f(y)$. For $x \ge 0$, the spectrum of $f(x)$ is $f(\sigma(x)) \subseteq [0, 1)$, a compact set, so $f(x)$ is positive and $\|f(x)\| = \|x\| / (1 + \|x\|) < 1$. So $f(x) \in \Lambda$.

Now let $a, b \in \Lambda$. The spectra of $a$ and $b$ are compact subsets of $[0, 1)$, so $g(a)$ and $g(b)$ are positive, and $f(g(a)) = a$ and $f(g(b)) = b$ by the composition rule of the calculus. Let $c = f(g(a) + g(b))$. Since $g(a) \le g(a) + g(b)$, the monotonicity gives $a = f(g(a)) \le c$, and in the same way $b \le c$. Also $c \in \Lambda$. $\blacksquare$

**Lemma 6.** Let $A$ be unital, let $0 \le x \le y \le 1$ and let $z \in A$. Then $\|z - y z\|^2 \le \|z^* (1 - x) z\|$.

*Proof.* The element $1 - y$ is positive with spectrum in $[0, 1]$, and $t^2 \le t$ on $[0, 1]$, so $(1 - y)^2 \le 1 - y$ by the functional calculus. Also $1 - y \le 1 - x$. Conjugation by $z$ preserves the order, so
$$0 \le z^* (1 - y)^2 z \le z^* (1 - y) z \le z^* (1 - x) z.$$
The norm is monotone on positive elements, by Section 3. With the C*-identity,
$$\|z - y z\|^2 = \|((1 - y) z)^* (1 - y) z\| = \|z^* (1 - y)^2 z\| \le \|z^* (1 - x) z\|. \qquad \blacksquare$$

**Theorem 7 (approximate unit).** The filter `CStarAlgebra.approximateUnit A`, with the basis of the sets $U_a$ for $a \in \Lambda$, is an increasing approximate unit of $A$.

*Proof.* By Lemma 5, the sets $U_a$ for $a \in \Lambda$ form a filter basis: for $a, b \in \Lambda$, an upper bound $c \in \Lambda$ gives $U_c \subseteq U_a \cap U_b$, and $U_a$ is not empty since it contains $a$. Each $y \in U_a$ satisfies $y \ge a \ge 0$ and $\|y\| \le 1$, so the elements of the filter are eventually positive and of norm at most $1$.

Fix $m \in A$ and an integer $n \ge 1$. Let $p = m m^*$, which is positive, and let $a = f(n p) \in \Lambda$. Then $1 - a = (1 + n p)^{-1}$. Let $y \in U_a$. Then $0 \le a \le y$, and $y \le \|y\| \cdot 1 \le 1$ by Section 3. Lemma 6, with $x = a$ and $z = m$, gives
$$\|m - y m\|^2 \le \|m^* (1 + n p)^{-1} m\|.$$
Let $r = (1 + n p)^{-1/2}$, a function of $p$. By the C*-identity, applied twice,
$$\|m^* r^2 m\| = \|r m\|^2 = \|r m m^* r\| = \|r p r\|.$$
The element $r p r$ is the function $t \mapsto t / (1 + n t)$ of $p$, and this function is at most $1/n$ on $[0, \infty)$. So $\|r p r\| \le 1/n$, and $\|m - y m\| \le n^{-1/2}$ for each $y \in U_a$. So $y m \to m$ along the filter.

For the other side, the elements $y$ are eventually self-adjoint, and $\|m - m y\| = \|(m - m y)^*\| = \|m^* - y m^*\|$. The first part, applied to $m^*$, gives $m y \to m$. $\blacksquare$

::: mathlib
`CStarAlgebra.increasingApproximateUnit` · `Mathlib.Analysis.CStarAlgebra.ApproximateUnit`

The statement is `(CStarAlgebra.approximateUnit A).IsIncreasingApproximateUnit` for a `NonUnitalCStarAlgebra A` with a `StarOrderedRing` order. The steps of the proof are `CFC.monotoneOn_one_sub_one_add_inv` for the monotonicity in Lemma 5, `Set.InvOn.one_sub_one_add_inv` for the inverse pair $f$ and $g$, `CStarAlgebra.directedOn_nonneg_ball` for the directed set, and `CStarAlgebra.norm_sub_mul_self_le` for Lemma 6. The lemma `CStarAlgebra.tendsto_mul_left_iff_tendsto_mul_right` is the last step, from one side to the other.

<?decl CStarAlgebra.increasingApproximateUnit?>
:::

### Examples

**Example 1 (a non-normal matrix).** The hypothesis of normality in Theorem 1 is necessary. In $M_2(\mathbb{C})$, let $a$ be the matrix with rows $(0, 1)$ and $(0, 0)$, and let $x = a$. Then $x a = b x$ with $b = a$, but $a^*$ has rows $(0, 0)$ and $(1, 0)$, and $a a^*$ has rows $(1, 0)$ and $(0, 0)$, while $a^* a$ has rows $(0, 0)$ and $(0, 1)$. So $x a^* \ne a^* x$. The matrix $a$ is not normal, so Theorem 1 does not apply.

**Example 2 (two different normal matrices).** Theorem 1 with $a \ne b$. In $M_2(\mathbb{C})$, let $a = \operatorname{diag}(1, i)$, $b = \operatorname{diag}(i, 1)$ and let $x$ be the matrix with rows $(0, 1)$ and $(1, 0)$. Then $x a$ and $b x$ both have rows $(0, i)$ and $(1, 0)$, so $x a = b x$. As the theorem says, $x a^*$ and $b^* x$ both have rows $(0, -i)$ and $(1, 0)$.

**Example 3 (four unitaries in the complex plane).** Theorem 3 in $A = \mathbb{C}$. Let $x = 3 + 4i$, so $\|x\| = 5$, $h = 3/5$ and $k = 4/5$. The proof gives $u = 3/5 + (4/5) i$ and $v = 4/5 + (3/5) i$, both of absolute value $1$. Then $\tfrac52 (u + \bar u) + \tfrac{5i}{2} (v + \bar v) = \tfrac52 \cdot \tfrac65 + \tfrac{5i}{2} \cdot \tfrac85 = 3 + 4 i$.

**Example 4 (compact operators).** In the C*-algebra $K(\ell^2)$ of compact operators, which has no unit, let $P_n$ be the projection onto the span of the first $n$ basis vectors. Then $0 \le P_n \le P_{n+1}$, $\|P_n\| = 1$, and $\|P_n T - T\| \to 0$ for each compact $T$, since $T$ is a norm limit of operators of finite rank. So $(P_n)$ is a sequential increasing approximate unit. Theorem 7 gives an approximate unit for each C*-algebra, also when no sequence works.

### The library around it

The file `Mathlib.Analysis.CStarAlgebra.Fuglede` contains Theorem 1, Corollary 2 and their consequences `IsStarNormal.commute_star_right` and `CStarAlgebra.isMulCommutative_adjoin`.

The file `Mathlib.Analysis.CStarAlgebra.Unitary.Span` contains Theorem 3, Corollary 4 and the bundled unitary `selfAdjoint.unitarySelfAddISMul`. The real and imaginary parts are `realPart` and `imaginaryPart`, from the general theory of complex modules.

The file `Mathlib.Analysis.CStarAlgebra.ApproximateUnit` contains the definitions, Lemmas 5 and 6 and Theorem 7. The instance `CStarAlgebra.instNeBotApproximateUnit` says that the filter is proper, and `norm_cfcₙ_one_sub_one_add_inv_lt_one` is the bound $\|f(x)\| < 1$ of Lemma 5. The approximate unit is used in Section 5 for the norm of a positive linear map. The unitization that the proofs use is `Unitization`, with its C*-algebra structure `Unitization.instCStarAlgebra` from Section 1.

### Exercises

1. (A) Use Theorem 1 to show that if $x$ commutes with a normal element $a$, then $x$ commutes with each element $f(a)$ of the functional calculus.
2. (A) Check the identities $f(g(s)) = s$ for $0 \le s < 1$ and $g(f(t)) = t$ for $t \ge 0$.
3. (A) Let $x \in M_2(\mathbb{C})$ be the diagonal matrix $\operatorname{diag}(2, 0)$. Write $x$ as a sum of four unitaries with coefficients of absolute value at most $1$, as in the proof of Theorem 3.
4. (B) Prove that the product of two commuting normal elements is normal. Use Theorem 1 to show that $a$ commutes with $b^*$.
5. (B) Show that the unitaries of Theorem 3 can be chosen in the closed star subalgebra generated by $x$ and $1$.
6. (B) Prove that a continuous linear functional $\varphi$ on a unital C*-algebra with $|\varphi(u)| \le 1$ for each unitary $u$ has norm at most $2$.
7. (C) Show that $C_0(\mathbb{R})$ has no unit, and describe the sets $U_a$ of the canonical filter for this algebra.
8. (C) Give a proof of Theorem 1 for matrices with the spectral theorem: if $a$ and $b$ are diagonal in orthonormal bases, write $x a = b x$ in coordinates and show that $x$ maps each eigenspace of $a$ for $\lambda$ into the eigenspace of $b$ for $\lambda$.

### Notes and history

Fuglede proved the case $a = b$ of Theorem 1 for operators on a Hilbert space in 1950, to answer a question of von Neumann. Putnam extended it to two normal operators in 1951. The proof with the theorem of Liouville is due to Rosenblum in 1958, and it works without change in each C*-algebra, which is why Mathlib uses it.

Theorem 3 is a quantitative form of the fact that the unitaries span a unital C*-algebra. The theorem of Russo and Dye goes further: the closed unit ball is the closed convex hull of the unitaries. Approximate units first appeared for group algebras and for ideals of C*-algebras. The construction with the set $\Lambda$ and the map $t \mapsto t / (1 + t)$ follows the book of Murphy, Theorem 3.1.1, and the use of a filter in place of a net is a choice of Mathlib.

### Reference

<?reference?>
