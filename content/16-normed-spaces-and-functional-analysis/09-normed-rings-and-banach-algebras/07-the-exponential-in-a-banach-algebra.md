---
title: The exponential in a Banach algebra
kind: theory
modules:
  - Mathlib.Analysis.Normed.Algebra.Exponential
  - Mathlib.Analysis.Normed.Algebra.MatrixExponential
explains:
  E3: [NormedSpace.exp]
  E2: []
  E1: auto
families: []
requires: [V06, V07, V13, V16.C01, V16.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The exponential in a Banach algebra

### Overview

The exponential series $\sum_n x^n / n!$ makes sense in each algebra where the powers of $x$ have a norm. In a complete normed algebra over $\mathbb{R}$ or $\mathbb{C}$ it converges for each $x$, and it defines the exponential of a matrix, of a bounded operator and of a quaternion. Section 4 lists the library on this exponential. This section proves its first properties in full. The series converges absolutely, its sum is continuous, and $\exp(x + y) = \exp(x)\exp(y)$ when $x$ and $y$ commute. So $\exp(x)$ is always a unit, with inverse $\exp(-x)$. The rule for a sum fails for elements that do not commute, and the examples show a pair of $2 \times 2$ matrices for which it fails.

The exponential of a matrix solves linear differential equations: $t \mapsto \exp(tA)v$ is the solution of $u' = Au$ with $u(0) = v$. Volume 17 proves this with the derivative of the exponential. Here only the algebra and the convergence are needed.

### Definitions

In this section $A$ is a complete normed algebra over $\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$, with $\|xy\| \le \|x\|\,\|y\|$. The algebra need not have $\|1\| = 1$.

**Definition (exponential).** For $x \in A$, the *exponential* of $x$ is
$$\exp(x) = \sum_{n=0}^{\infty} \frac{x^n}{n!},$$
with $x^0 = 1$.

The definition copies the series of the real exponential. Its first properties are these.

1. *Absolute convergence.* For $n \ge 1$, $\|x^n\| \le \|x\|^n$ by submultiplicativity, so $\|x^n / n!\| \le \|x\|^n / n!$. The real series $\sum_n \|x\|^n / n!$ converges to $e^{\|x\|}$. By the theorem on absolute convergence of Chapter 1, Section 3, the series converges in $A$, and
$$\|\exp(x)\| \le \|1\| - 1 + e^{\|x\|}.$$
2. *Value at $0$.* All terms with $n \ge 1$ vanish, so $\exp(0) = 1$.
3. *Continuity.* On the ball $\|x\| \le r$, the $n$-th term is a continuous function of $x$ with norm at most $r^n / n!$ for $n \ge 1$, and $\sum_n r^n / n! < \infty$. The test of Weierstrass of Chapter 1, Section 3 gives that $\exp$ is continuous on each such ball, so on $A$.
4. *Polynomials and limits.* If $x$ commutes with $y$, then each $x^n$ commutes with $y$, and by continuity of multiplication $\exp(x)$ commutes with $y$.
5. *Independence of the field.* The coefficients $1/n!$ are rational, so $\exp(x)$ does not depend on whether $A$ is seen as an algebra over $\mathbb{R}$, over $\mathbb{C}$ or over $\mathbb{Q}$.

::: mathlib
`NormedSpace.exp` · `Mathlib.Analysis.Normed.Algebra.Exponential`

`NormedSpace.exp : 𝔸 → 𝔸` for `[Ring 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸]`, with no field argument. It is the sum of the series `NormedSpace.expSeries ℚ 𝔸` when `𝔸` is an algebra over `ℚ`, with the junk value $0$ of `tsum` when the series has no sum, and the value $1$ when `𝔸` has no algebra structure over `ℚ`. The formula of the text is `NormedSpace.exp_eq_tsum 𝕂 : exp = fun x ↦ ∑' n, (n !⁻¹ : 𝕂) • x ^ n` for each field `𝕂` of characteristic $0$. Property 1 is `NormedSpace.expSeries_radius_eq_top` and `NormedSpace.norm_expSeries_div_summable`, property 2 is `NormedSpace.exp_zero` and property 3 is `NormedSpace.exp_continuous`.

<?decl NormedSpace.exp?>
:::

### Theorems and proofs

**Theorem (exponential of a sum).** If $x, y \in A$ commute, then $\exp(x + y) = \exp(x)\exp(y)$.

*Proof.* Since $xy = yx$, the binomial theorem holds for $x$ and $y$:
$$(x + y)^n = \sum_{k=0}^{n} \binom{n}{k} x^k y^{n-k}.$$
Divide by $n!$:
$$\frac{(x + y)^n}{n!} = \sum_{k=0}^{n} \frac{x^k}{k!}\,\frac{y^{n-k}}{(n-k)!}.$$
The right side is the $n$-th term of the Cauchy product of the series $\sum_k x^k / k!$ and $\sum_m y^m / m!$. Both series converge absolutely, by property 1. By the result on the Cauchy product in Section 1 of this chapter, the Cauchy product of two absolutely convergent series in a complete normed ring converges to the product of their sums. So
$$\exp(x + y) = \sum_n \frac{(x + y)^n}{n!} = \Bigl(\sum_k \frac{x^k}{k!}\Bigr)\Bigl(\sum_m \frac{y^m}{m!}\Bigr) = \exp(x)\exp(y). \quad \square$$

The binomial theorem is the only place where the proof uses $xy = yx$. Without it, $(x + y)^2 = x^2 + xy + yx + y^2$, and the term of degree $2$ of $\exp(x)\exp(y)$ is $\tfrac12 x^2 + xy + \tfrac12 y^2$. The two agree only if $xy = yx$.

**Corollary (units and powers).** For each $x \in A$, $\exp(x)$ is a unit with inverse $\exp(-x)$, and $\exp(nx) = \exp(x)^n$ for each integer $n$.

*Proof.* The elements $x$ and $-x$ commute, so the theorem gives $\exp(x)\exp(-x) = \exp(0) = 1$, and in the same way $\exp(-x)\exp(x) = 1$. For $n \ge 0$, induction with $\exp((n + 1)x) = \exp(nx)\exp(x)$ gives $\exp(nx) = \exp(x)^n$, since $nx$ and $x$ commute. For $n < 0$, use $\exp(nx) = \exp(-x)^{-n} = (\exp(x)^{-1})^{-n}$. $\square$

**Theorem (maps commute with the exponential).** Let $f : A \to B$ be a continuous homomorphism of rings with $f(1) = 1$ between complete normed algebras over $\mathbb{K}$. Then $f(\exp(x)) = \exp(f(x))$.

*Proof.* The map $f$ is additive, so $f(my) = mf(y)$ for each integer $m$, and $n!\,f(y/n!) = f(y)$ gives $f(y/n!) = f(y)/n!$. So $f$ maps each partial sum $\sum_{n < N} x^n / n!$ to $\sum_{n < N} f(x)^n / n!$. Since $f$ is continuous, it maps the limit to the limit. $\square$

For a fixed invertible matrix $U$, the map $A \mapsto UAU^{-1}$ is such a homomorphism, so $\exp(UAU^{-1}) = U\exp(A)U^{-1}$.

### Examples

**Example (a nilpotent matrix).** Let $N = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$. Then $N^2 = 0$, so $\exp(tN) = 1 + tN = \begin{pmatrix} 1 & t \\ 0 & 1 \end{pmatrix}$ for each $t$. The rule $\exp(sN)\exp(tN) = \exp((s + t)N)$ is the matrix identity $\begin{pmatrix} 1 & s \\ 0 & 1 \end{pmatrix}\begin{pmatrix} 1 & t \\ 0 & 1 \end{pmatrix} = \begin{pmatrix} 1 & s + t \\ 0 & 1 \end{pmatrix}$.

**Example (a diagonal matrix).** Let $D$ be diagonal with entries $d_1, \dots, d_m$. Then $D^n$ is diagonal with entries $d_i^n$, and $\exp(D)$ is diagonal with entries $e^{d_i}$. For a matrix $A = UDU^{-1}$, the theorem on maps gives $\exp(A) = U\exp(D)U^{-1}$. For example, $A = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ has the eigenvectors $(1, 1)$ and $(1, -1)$ with eigenvalues $1$ and $-1$, so
$$\exp(A) = \begin{pmatrix} c & s \\ s & c \end{pmatrix},$$
with $c = \tfrac12(e + e^{-1})$ and $s = \tfrac12(e - e^{-1})$.

**Example (the complex numbers).** In $A = \mathbb{C}$ as an algebra over $\mathbb{R}$, the series is the complex exponential. For $x = i\theta$, the even terms give $\sum_k (-1)^k\theta^{2k}/(2k)! = \cos\theta$ and the odd terms give $i\sin\theta$. So $\exp(i\theta) = \cos\theta + i\sin\theta$, and $|\exp(i\theta)| = 1$.

**Counterexample (two matrices that do not commute).** Let $N$ be as in the first example and $N' = \begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix}$. Then $N'^2 = 0$, so
$$\exp(N)\exp(N') = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}\begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix} = \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix}.$$
But $N + N'$ is the matrix $A$ of the second example, and $\exp(A)$ has the entry $c = \tfrac12(e + e^{-1}) \ne 2$ in the upper left corner. So $\exp(N + N') \ne \exp(N)\exp(N')$. Here $NN' \ne N'N$, since $NN'$ has the entry $1$ in the upper left corner and $N'N$ has $0$ there.

### The library around it

Section 4 of this chapter lists the rest of the library: the logarithm, the exponential of quaternions and the forms of the theorems over other fields. The theorem of this section is `NormedSpace.exp_add_of_commute`, and the corollary is `NormedSpace.isUnit_exp` with `NormedSpace.exp_neg` in a division ring. The proof in Mathlib goes through `tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm`, the result on the Cauchy product of Section 1, and `Commute.add_pow`, the binomial theorem. The theorem on maps is `NormedSpace.map_exp`. For matrices, `Matrix.exp_diagonal` is the diagonal example and `Matrix.exp_conj` is the rule for $UAU^{-1}$. The sum of the series for a fixed $x$ is `NormedSpace.expSeries_div_hasSum_exp`, in a complete normed division ring.

Common errors:

- `NormedSpace.exp` has no field argument, but `NormedSpace.exp_eq_tsum` and `NormedSpace.expSeries_radius_eq_top` take one. Supply `ℝ` or `ℂ` explicitly.
- `NormedSpace.exp_add` needs a commutative ring. For matrices use `Matrix.exp_add_of_commute`.
- The name `exp` alone after `open Real` is `Real.exp`. Write `NormedSpace.exp` for an element of an algebra.

### Exercises

1. (A) Compute $\exp(tN')$ for the matrix $N'$ of the counterexample, and check $\exp(tN')\exp(-tN') = 1$.
2. (A) Show that $\|\exp(x) - 1\| \le e^{\|x\|} - 1$ for each $x \in A$.
3. (A) Compute $\exp\begin{pmatrix} 0 & -\theta \\ \theta & 0 \end{pmatrix}$ from its even and odd terms, and show that it is a rotation.
4. (B) Let $x \in A$ with $x^2 = x$. Show that $\exp(tx) = 1 + (e^t - 1)x$ for each real $t$.
5. (B) Show that $\exp(x)$ commutes with each $y$ that commutes with $x$, and that $\exp(x)\exp(y) = \exp(y)\exp(x)$ for commuting $x$ and $y$.
6. (B) Let $A$ be a real square matrix. Show that $\det \exp(A) > 0$. Hint: $\exp(A) = \exp(A/2)^2$.
7. (C) Show that $\exp(sx)\exp(tx) = \exp((s + t)x)$ for all real $s, t$, so that $t \mapsto \exp(tx)$ is a homomorphism from $(\mathbb{R}, +)$ to the units of $A$, and that it is continuous.

### Notes and history

The exponential of a matrix is the classical tool for linear systems of differential equations with constant coefficients. The file `Mathlib.Analysis.Normed.Algebra.Exponential` has the authors Anatole Dedecker, Eric Wieser and Yuyang Zhao, and the file `Mathlib.Analysis.Normed.Algebra.MatrixExponential` has the author Eric Wieser.

### Reference

<?reference?>
