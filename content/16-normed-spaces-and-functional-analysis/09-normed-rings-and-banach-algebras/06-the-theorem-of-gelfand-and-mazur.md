---
title: The theorem of Gelfand and Mazur
kind: theory
modules:
  - Mathlib.Analysis.Normed.Algebra.GelfandMazur
  - Mathlib.Analysis.Normed.Algebra.GelfandFormula
explains:
  E3: [NormedAlgebra.Complex.algEquivOfNormMul, NormedAlgebra.Real.nonempty_algEquiv_or, NormedRing.algEquivComplexOfComplete]
  E2: []
  E1: auto
families: []
requires: [V06, V07, V11, V13, V16.C01, V16.C02, V16.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The theorem of Gelfand and Mazur

### Overview

A normed algebra over $\mathbb{C}$ in which each nonzero element is invertible is $\mathbb{C}$ itself. This is the theorem of Gelfand and Mazur. Section 3 states it in the library and gives the idea of the proof by the spectrum. This section proves three forms of it. The first form asks for a multiplicative norm, $\|xy\| = \|x\|\,\|y\|$, and no completeness. Its proof minimizes the distance from an element $x$ to the line $\mathbb{C} \cdot 1$ and uses the roots of unity. The second form is the same argument over $\mathbb{R}$: a field with a norm that makes it a normed real algebra is $\mathbb{R}$ or $\mathbb{C}$. The third form asks for completeness and for division, with a norm that is only submultiplicative. Its proof uses the spectrum, the theorem of Hahn and Banach and the theorem of Liouville.

The results classify the normed fields over $\mathbb{R}$, and they are the first step of the theory of commutative Banach algebras: a maximal ideal $J$ of a complex commutative Banach algebra $A$ is closed, and $A/J$ is a complex Banach division algebra, so it is $\mathbb{C}$. So each maximal ideal is the kernel of a character.

### Definitions

In this section an algebra is associative with a unit $1 \ne 0$. A *normed algebra* over $\mathbb{K}$ is an algebra $A$ over $\mathbb{K}$ with a norm such that $\|xy\| \le \|x\|\,\|y\|$ and $\|cx\| = |c|\,\|x\|$ for $c \in \mathbb{K}$. Chapter 9, Section 1 has the classes for these conditions.

**Definition (multiplicative norm).** A norm on a ring $A$ is *multiplicative* if $\|xy\| = \|x\|\,\|y\|$ for all $x, y \in A$, and it has $\|1\| = 1$.

A ring with a multiplicative norm has no zero divisors: $xy = 0$ gives $\|x\|\,\|y\| = 0$. So a normed field has a multiplicative norm, and the quaternions $\mathbb{H}$ with the Euclidean norm of $\mathbb{R}^4$ are a further example. For a nontrivial ring, $\|1\| = \|1\|^2$ and $1 \ne 0$ give $\|1\| = 1$ from the first condition. In a normed algebra over $\mathbb{K}$ with $\|1\| = 1$, the map $c \mapsto c \cdot 1$ is an isometry of $\mathbb{K}$ into $A$, since $\|c \cdot 1\| = |c|$.

**Definition (distance to the scalars).** For $x$ in a normed algebra $A$ over $\mathbb{K}$, put $\varphi_x(z) = \|x - z \cdot 1\|$ for $z \in \mathbb{K}$.

The function $\varphi_x$ is continuous, and $\varphi_x(z) \ge |z| - \|x\|$ by the triangle inequality, if $\|1\| = 1$. So $\varphi_x$ is large outside a bounded set. For $\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$, closed balls are compact, and $\varphi_x$ has a minimum on $\mathbb{K}$: take the minimum on the closed ball of radius $2\|x\|$, which is at most $\varphi_x(0) = \|x\|$, while $\varphi_x(z) \ge \|x\|$ outside the ball. The element $x$ is a scalar if and only if this minimum is $0$.

### Theorems and proofs

**Theorem (Gelfand-Mazur, multiplicative form).** Let $F$ be a nontrivial normed algebra over $\mathbb{C}$ with a multiplicative norm. Then $z \mapsto z \cdot 1$ is an isomorphism of algebras $\mathbb{C} \to F$.

*Proof.* The map is an algebra homomorphism, and it is injective since $\|z \cdot 1\| = |z|$. It remains to show that each $x \in F$ is a scalar. Let $M$ be the minimum of $\varphi_x$, taken at $z_0$. Replace $x$ by $x - z_0 \cdot 1$. Then the minimum of $\varphi_x$ is taken at $0$, and $M = \|x\|$. Assume $M > 0$.

*Step 1: $\varphi_x = M$ on the open disc of radius $M$.* Let $|z| < M$ and $n \ge 1$, and let $\omega = \cos(2\pi/n) + i\sin(2\pi/n)$. The polynomial identity $X^n - z^n = \prod_{k=0}^{n-1} (X - \omega^k z)$ holds in $\mathbb{C}[X]$, since both sides are monic of degree $n$ with the $n$ different roots $\omega^k z$ (for $z \ne 0$; for $z = 0$ it is clear). It stays true after the substitution $X = x$. The multiplicative norm gives
$$\|x^n - z^n \cdot 1\| = \prod_{k=0}^{n-1} \varphi_x(\omega^k z) \ge \varphi_x(z)\, M^{n-1},$$
since each factor is at least $M$. The triangle inequality gives $\|x^n - z^n \cdot 1\| \le M^n + |z|^n$. So
$$M \le \varphi_x(z) \le M\Bigl(1 + \bigl(|z|/M\bigr)^n\Bigr).$$
Since $|z| / M < 1$, the right side tends to $M$ as $n \to \infty$, and $\varphi_x(z) = M$.

*Step 2: $\varphi_x = M$ everywhere.* Let $S = \{z : \varphi_x(z) = M\}$. It is closed, since $\varphi_x$ is continuous, and $0 \in S$. Let $z_1 \in S$. The element $x' = x - z_1 \cdot 1$ has $\varphi_{x'}(w) = \varphi_x(z_1 + w)$, with the same minimum $M$ taken at $0$, and $\|x'\| = M$. Step 1 for $x'$ gives $\varphi_x(z_1 + w) = M$ for $|w| < M$. So $S$ is open. Since $\mathbb{C}$ is connected, $S = \mathbb{C}$.

*Step 3: contradiction.* $\varphi_x(z) \ge |z| - M$, which is larger than $M$ for $|z| > 2M$. This contradicts Step 2. So $M = 0$, and $x = z_0 \cdot 1$. $\square$

The proof uses no completeness and no complex analysis. It uses only that the closed discs of $\mathbb{C}$ are compact, that $\mathbb{C}$ is connected, and that $\mathbb{C}$ has the roots of unity.

::: mathlib
`NormedAlgebra.Complex.algEquivOfNormMul` · `Mathlib.Analysis.Normed.Algebra.GelfandMazur`

`NormedAlgebra.Complex.algEquivOfNormMul F : ℂ ≃ₐ[ℂ] F` under `[NormedRing F] [NormOneClass F] [NormMulClass F] [NormedAlgebra ℂ F] [Nontrivial F]`. The class `NormMulClass F` is the condition $\|xy\| = \|x\|\,\|y\|$, and `NormOneClass F` is $\|1\| = 1$. The statement with `Nonempty` is `NormedAlgebra.Complex.nonempty_algEquiv`.

<?decl NormedAlgebra.Complex.algEquivOfNormMul?>
:::

Over $\mathbb{R}$ the line $\mathbb{R} \cdot 1$ is too small: in $\mathbb{C}$ the element $i$ has distance $1$ from it. The real form replaces the line by the monic polynomials of degree $2$.

**Theorem (Gelfand-Mazur, real form).** Let $F$ be a field with a norm that makes it a normed field and a normed algebra over $\mathbb{R}$. Then $F$ is isomorphic as a real algebra to $\mathbb{R}$ or to $\mathbb{C}$.

*Proof.* Fix $x \in F$ and put $\psi(a, b) = \|x^2 - ax + b \cdot 1\|$ for $(a, b) \in \mathbb{R}^2$. For a real polynomial $q$ write $q(x)$ for its value at $x$.

*Step 1: $\psi$ has a minimum.* If $\varphi_x$ has the minimum $0$ on $\mathbb{R}$, then $x = r \cdot 1$ for some $r$, and $\psi(2r, r^2) = \|(x - r \cdot 1)^2\| = 0$. Otherwise $\varphi_x \ge m$ on $\mathbb{R}$ for some $m > 0$. For $a \ne 0$, $\|ax - b \cdot 1\| = |a|\,\varphi_x(b/a) \ge |a| m$, so $\psi(a, b) \ge |a| m - \|x^2\|$. For $|a| \le A$, $\psi(a, b) \ge |b| - A\|x\| - \|x^2\|$. So $\psi$ is large outside a bounded set, and it has a minimum $M$ on $\mathbb{R}^2$, at a point $(a_0, b_0)$, as for $\varphi_x$.

*Step 2: $M = 0$.* Assume $M > 0$. Let $q_0 = X^2 - a_0X + b_0$. Each monic real polynomial of degree $2k$ is a product of $k$ monic real polynomials of degree $2$, by the fundamental theorem of algebra (proved in Volume 19): its irreducible factors have degree $1$ or $2$, and the factors of degree $1$ are an even number, so they pair up. For such a polynomial $p = p_1 \cdots p_k$, the multiplicative norm gives $\|p(x)\| = \prod_j \|p_j(x)\| \ge M^k$. Now let $q = X^2 - aX + b$ and $d = q_0 - q = (a - a_0)X - (b - b_0)$, and let $c = \|d(x)\|$. Suppose $c < M$, which holds for $(a, b)$ near $(a_0, b_0)$. For $n \ge 1$,
$$q_0^n - d^n = (q_0 - d)\sum_{k=0}^{n-1} q_0^k d^{n-1-k} = q\,p,$$
where $p$ is monic of degree $2(n - 1)$, with leading part $q_0^{n-1}$. So
$$\psi(a, b)\,M^{n-1} \le \|q(x)\|\,\|p(x)\| = \|q_0(x)^n - d(x)^n\| \le M^n + c^n,$$
and $\psi(a, b) \le M(1 + (c/M)^n) \to M$. So $\psi = M$ near $(a_0, b_0)$. The same argument at each point where $\psi = M$ shows that this set is open. It is closed and nonempty, and $\mathbb{R}^2$ is connected, so $\psi = M$ everywhere. This contradicts Step 1, where $\psi$ is large outside a bounded set. So $M = 0$, and $x$ is a root of the monic polynomial $q_0$ of degree $2$.

*Step 3: the classification.* If each $x$ is in $\mathbb{R} \cdot 1$, then $F \cong \mathbb{R}$. Otherwise take $x \notin \mathbb{R} \cdot 1$ with $x^2 - a_0x + b_0 = 0$. The discriminant $a_0^2 - 4b_0$ is negative, since otherwise $q_0$ is a product of real linear factors and $x$, a root in the field $F$, is real. Then $j = (2x - a_0)/\sqrt{4b_0 - a_0^2}$ has $j^2 = -1$, and $u + iv \mapsto u + vj$ is an injective homomorphism of $\mathbb{C}$ onto a subfield $C$ of $F$. Each $y \in F$ is a root of a real polynomial of degree $2$, by Step 2, so it is algebraic over $C$. Since $C \cong \mathbb{C}$ is algebraically closed, $y \in C$. So $F = C \cong \mathbb{C}$. $\square$

::: mathlib
`NormedAlgebra.Real.nonempty_algEquiv_or` · `Mathlib.Analysis.Normed.Algebra.GelfandMazur`

`NormedAlgebra.Real.nonempty_algEquiv_or F : Nonempty (F ≃ₐ[ℝ] ℝ) ∨ Nonempty (F ≃ₐ[ℝ] ℂ)` for `[NormedField F] [NormedAlgebra ℝ F]`. The file follows Steps 1 and 2. The factorization into monic quadratics comes from the module `Mathlib.Analysis.Polynomial.Factorization`, and the algebraic closedness of $\mathbb{C}$ is the instance `Complex.isAlgClosed`.

<?decl NormedAlgebra.Real.nonempty_algEquiv_or?>
:::

The third form drops the multiplicative norm. A submultiplicative norm gives only $\|x^n - z^n\| \le \prod_k \varphi_x(\omega^k z)$ with the inequality in the wrong direction, so the argument of the first form fails. The proof uses completeness instead.

**Theorem (Gelfand-Mazur, complete form).** Let $A$ be a complete normed algebra over $\mathbb{C}$ in which each nonzero element is a unit. Then $z \mapsto z \cdot 1$ is an isomorphism of algebras $\mathbb{C} \to A$.

*Proof.* As before it suffices to show that each $a \in A$ is a scalar. The main step is that the spectrum $\sigma(a) = \{z : a - z \cdot 1 \text{ is not a unit}\}$ is nonempty. Given $z \in \sigma(a)$, the element $a - z \cdot 1$ is not a unit, so it is $0$ by the hypothesis, and $a = z \cdot 1$.

Assume $\sigma(a) = \emptyset$, and let $R(z) = (a - z \cdot 1)^{-1}$ for $z \in \mathbb{C}$. Chapter 2, Section 2 shows that the units of a complete normed ring form an open set and that $u \mapsto u^{-1}$ is continuous, by the series of Neumann. The identity $u^{-1} - v^{-1} = u^{-1}(v - u)v^{-1}$ with $u = a - z \cdot 1$ and $v = a - w \cdot 1$ gives $R(z) - R(w) = (z - w)R(z)R(w)$. So $(R(z) - R(w))/(z - w) \to R(w)^2$ as $z \to w$, and for each $f \in A^*$ the function $g = f \circ R$ is differentiable on $\mathbb{C}$ with $g'(w) = f(R(w)^2)$. For $|z| > 2\|a\|$, the series of Neumann gives $\|R(z)\| = |z|^{-1}\,\|(1 - a/z)^{-1}\| \le C/|z|$, with $C = \|1\| + 1$. So $g$ is bounded on $\mathbb{C}$, since it is continuous on the compact disc $|z| \le 2\|a\|$, and $g(z) \to 0$ as $|z| \to \infty$. By the theorem of Liouville (Volume 19), $g$ is constant, so $g = 0$. This holds for each $f \in A^*$, and the dual separates points by Chapter 5, Section 2. So $R(0) = a^{-1} = 0$, which contradicts $a^{-1}a = 1 \ne 0$. $\square$

::: mathlib
`NormedRing.algEquivComplexOfComplete` · `Mathlib.Analysis.Normed.Algebra.GelfandFormula`

`NormedRing.algEquivComplexOfComplete (hA : ∀ {a : A}, IsUnit a ↔ a ≠ 0) : ℂ ≃ₐ[ℂ] A` under `[NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]`. The nonempty spectrum is `spectrum.nonempty`, proved in the same file with the derivative of the resolvent and the theorem of Liouville for functions with values in a Banach space.

<?decl NormedRing.algEquivComplexOfComplete?>
:::

### Examples

**Example (the complex numbers as a real algebra).** The field $\mathbb{C}$ with $|z|$ is a normed field and a normed algebra over $\mathbb{R}$, and it is the second case of the real form. In Step 3 of that proof, $x = 1 + 2i$ has $x^2 - 2x + 5 = 0$, with discriminant $4 - 20 = -16$, and $j = (2x - 2)/4 = i$.

**Example (the quaternions).** The quaternions $\mathbb{H}$ have a multiplicative norm, they are a normed algebra over $\mathbb{R}$, and each nonzero element is a unit. They are neither $\mathbb{R}$ nor $\mathbb{C}$, since they have dimension $4$. The real form does not apply, since $\mathbb{H}$ is not commutative: Step 3 uses a field. The complex forms do not apply either, since $\mathbb{H}$ is not an algebra over $\mathbb{C}$: the complex numbers $\mathbb{R} + \mathbb{R}i$ inside $\mathbb{H}$ do not commute with $j$.

**Example (a submultiplicative norm).** The algebra $C[0, 1]$ of complex continuous functions with $\|f\|_\infty$ is a complete normed algebra over $\mathbb{C}$, and it is not $\mathbb{C}$. Its norm is not multiplicative: for $f$ and $g$ with disjoint supports, $fg = 0$ and $\|f\|_\infty\|g\|_\infty > 0$. Not each nonzero element is a unit: the function $t \mapsto t$ is not. For this $x$, $\varphi_x(z) = \max_{t \in [0,1]} |t - z|$, with the minimum $\tfrac12$ at $z = \tfrac12$, so $x$ is not a scalar.

**Example (rational functions).** The field $\mathbb{C}(t)$ of rational functions is a complex algebra in which each nonzero element is a unit, and it is not $\mathbb{C}$. By the complete form and the multiplicative form, $\mathbb{C}(t)$ has no complete algebra norm and no multiplicative algebra norm.

### The library around it

Section 3 of this chapter lists the library on the spectrum, and Section 2 the normed fields. The theorem `spectrum.nonempty` holds for each nontrivial complex Banach algebra, without division, and the theorem `spectrum.subset_closedBall_norm` gives the bound $|z| \le \|a\|$ on the spectrum. The class `NormMulClass` of Section 1 is the multiplicative norm, and a `NormedDivisionRing` has it by definition. The quaternions are the instance `Quaternion.instNormedDivisionRingReal`.

Common errors:

- `NormedAlgebra.Complex.algEquivOfNormMul` needs both `NormOneClass F` and `NormMulClass F`. A `NormedField F` with `NormedAlgebra ℂ F` provides them.
- `NormedAlgebra.Real.nonempty_algEquiv_or` needs a `NormedField`, so a commutative field. It does not apply to `ℍ`.
- `NormedRing.algEquivComplexOfComplete` takes the division hypothesis as `∀ {a : A}, IsUnit a ↔ a ≠ 0`, not as a `DivisionRing` instance.

### Exercises

1. (A) Let $x$ be an element of a normed algebra over $\mathbb{C}$ with $\|1\| = 1$. Show that $\varphi_x(z) \ge |z| - \|x\|$ and that $\varphi_x$ is Lipschitz with constant $1$.
2. (A) Show that a ring with a multiplicative norm has no zero divisors, and that $\|x^{-1}\| = \|x\|^{-1}$ for each unit $x$.
3. (A) For $x = 1 + 2i$ in $\mathbb{C}$ as a real algebra, compute the minimum of $\varphi_x$ on $\mathbb{R}$ and find the monic real polynomial of degree $2$ with root $x$.
4. (B) Show that $X^2 - aX + b$ divides $q_0^n - d^n$ in $\mathbb{R}[X]$, with $q_0$ and $d$ as in Step 2 of the real form, and that the quotient is monic of degree $2(n - 1)$.
5. (B) Let $A$ be a complex commutative Banach algebra and $J$ a maximal ideal. Show that $J$ is closed, and use the complete form to show that $A / J \cong \mathbb{C}$.
6. (B) Show that $\mathbb{R}^2$ with $(a, b)(c, d) = (ac, bd)$ and the norm $\max(|a|, |b|)$ is a normed real algebra with a submultiplicative norm that is neither $\mathbb{R}$ nor $\mathbb{C}$. Which hypothesis of the real form fails?
7. (C) Prove the multiplicative form directly when $F$ has finite dimension over $\mathbb{C}$: show that the linear map $y \mapsto xy$ has an eigenvalue $z$, and that $x = z \cdot 1$.

### Notes and history

The theorem of Gelfand and Mazur is a basic result of the theory of Banach algebras. The proof of the multiplicative form in Mathlib uses roots of unity in place of complex analysis, and its real form adapts the same argument to monic polynomials of degree $2$. The file `Mathlib.Analysis.Normed.Algebra.GelfandMazur` has the author Michael Stoll, and the file `Mathlib.Analysis.Normed.Algebra.GelfandFormula` has the author Jireh Loreaux.

### Reference

<?reference?>
