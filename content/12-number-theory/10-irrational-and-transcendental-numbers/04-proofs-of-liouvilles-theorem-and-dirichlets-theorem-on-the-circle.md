---
title: Proofs of Liouville's theorem and Dirichlet's theorem on the circle
kind: theory
modules:
  - Mathlib.NumberTheory.Transcendental.Liouville.Basic
  - Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
  - Mathlib.NumberTheory.WellApproximable
  - Mathlib.NumberTheory.SiegelsLemma
explains:
  E3: [Liouville.transcendental, transcendental_liouvilleNumber, AddCircle.exists_norm_nsmul_le, Int.Matrix.exists_ne_zero_int_vec_norm_le]
  E2: [Liouville.irrational, Liouville.exists_pos_real_of_irrational_root]
  E1: auto
families: []
requires: [V12.C04, V15.C03]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Proofs of Liouville's theorem and Dirichlet's theorem on the circle

### Overview

Section 2 of this chapter described the library on Liouville numbers and on approximation, with short proofs. This section gives the complete proofs of three of its results.

The first is Liouville's theorem: a Liouville number is transcendental. A Liouville number $x$ has, for each $n$, a rational approximation $a/b \ne x$ with $|x - a/b| < b^{-n}$. An algebraic number of degree $d$ does not have approximations better than a constant times $b^{-d}$, by Liouville's inequality, so a Liouville number is not algebraic. The only analytic tool is the mean value theorem of Volume 15, Chapter 3.

The second is that Liouville's constant $\sum_{i \ge 0}m^{-i!}$ is transcendental for each integer $m \ge 2$. The proof shows that its partial sums are Liouville approximations: the gaps between the exponents $i!$ grow so fast that the remainder of the series is much smaller than any fixed power of the denominator of the partial sum.

The third is Dirichlet's approximation theorem on the circle $\mathbb{R}/T\mathbb{Z}$: among the multiples $\xi, 2\xi, \dots, n\xi$ of a point of the circle, one is at distance at most $T/(n + 1)$ from $0$. The proof is the pigeonhole principle on the circle. Section 4.7 proved the same statement for real numbers, and the form on the circle is the one that the module on well approximable numbers uses.

The fourth is Siegel's lemma: a linear system with integer coefficients and more unknowns than equations has a nonzero integer solution with small entries, and the bound depends only on the size of the system and of the coefficients. The proof is again the pigeonhole principle, now on a box of integer vectors. Proofs of transcendence use the lemma to build an auxiliary polynomial with integer coefficients that vanishes to a high order at given points.

### Definitions

**Liouville numbers.** A real number $x$ is a Liouville number when for every $n \in \mathbb{N}$ there are integers $a$ and $b > 1$ with $x \ne a/b$ and $|x - a/b| < b^{-n}$.

The motivation: for every irrational $x$, Dirichlet's theorem gives infinitely many $a/b$ with $|x - a/b| < b^{-2}$. Liouville numbers are the numbers for which every exponent $n$ is possible. The condition $x \ne a/b$ excludes the trivial approximation of a rational number by itself.

**The norm on the circle.** For $T > 0$, the circle $\mathbb{R}/T\mathbb{Z}$ has the norm $\|\xi\| = \min_{k \in \mathbb{Z}}|x - kT|$, for any representative $x \in \mathbb{R}$ of $\xi$. It is the distance from $\xi$ to $0$ along the circle, it lies in $[0, T/2]$, and $\|{-\xi}\| = \|\xi\|$ and $\|\xi + \eta\| \le \|\xi\| + \|\eta\|$. For representatives $x, y$ of $\xi, \eta$, $\|\xi - \eta\| \le |x - y|$.

### Theorems and proofs

#### Liouville's inequality

**Lemma (Liouville numbers are irrational).** A Liouville number is irrational.

*Proof.* Suppose that $x = p/q$ with $q \ge 1$. Let $a/b \ne x$ with $b > 1$. Then $|x - a/b| = |pb - aq|/(qb) \ge 1/(qb)$, since $pb - aq$ is a nonzero integer. Choose $n$ with $2^{n-1} > q$. Then $b^{n-1} \ge 2^{n-1} > q$, so $1/(qb) > b^{-n}$, and no $a/b$ satisfies the condition for this $n$. $\square$

**Lemma (Liouville's inequality).** Let $f \in \mathbb{Z}[X]$ be nonzero of degree $d$, and let $\alpha$ be an irrational real root of $f$. There is $A > 0$ with $|\alpha - a/b| \ge A/b^d$ for all $a \in \mathbb{Z}$ and $b \ge 1$.

*Proof.* The polynomial $f$ has finitely many roots. Let $\delta \in (0, 1]$ be smaller than the distance from $\alpha$ to each other real root of $f$. The derivative $f'$ is continuous, so it is bounded on $[\alpha - 1, \alpha + 1]$: let $M \ge 1$ with $|f'(y)| \le M$ there. Let $A = \min(\delta, 1/M)$.

Let $a \in \mathbb{Z}$ and $b \ge 1$. If $|\alpha - a/b| \ge \delta$, then $|\alpha - a/b| \ge \delta \ge A/b^d$. Otherwise $a/b \ne \alpha$, because $\alpha$ is irrational, and $a/b$ is not one of the other roots by the choice of $\delta$. So $f(a/b) \ne 0$. The number $b^df(a/b)$ is an integer, since each term $c_ia^ib^{d-i}$ is one. So $|b^df(a/b)| \ge 1$, that is $|f(a/b)| \ge b^{-d}$. By the mean value theorem there is $y$ between $a/b$ and $\alpha$ with
$$|f(a/b)| = |f(a/b) - f(\alpha)| = |f'(y)|\,|a/b - \alpha| \le M|\alpha - a/b|.$$
So $|\alpha - a/b| \ge 1/(Mb^d) \ge A/b^d$. $\square$

::: mathlib
`Liouville.exists_pos_real_of_irrational_root` · `Mathlib.NumberTheory.Transcendental.Liouville.Basic`

The Lean form writes the denominator as $b + 1$ for $b \in \mathbb{N}$, so that it is at least $1$. The proof separates the metric part, `Liouville.exists_one_le_pow_mul_dist`, from the polynomial part.

<?decl Liouville.exists_pos_real_of_irrational_root?>
:::

**Example.** For $\alpha = \sqrt2$ and $f = X^2 - 2$, the other root is $-\sqrt2$, at distance $2\sqrt2 > 1$, so $\delta = 1$ is allowed. On $[\sqrt2 - 1, \sqrt2 + 1]$, $|f'(y)| = 2|y| \le 2(\sqrt2 + 1) < 5$, so $M = 5$ and $A = \frac15$. For $a/b = \frac75$: $|\sqrt2 - 1.4| \approx 0.0142 \ge \frac15 \cdot \frac1{25} = 0.008$.

#### Liouville's theorem

**Theorem (Liouville).** A Liouville number is transcendental: it is not a root of a nonzero polynomial with integer coefficients.

*Proof.* Let $x$ be a Liouville number and suppose that $f(x) = 0$ for a nonzero $f \in \mathbb{Z}[X]$. A nonzero constant has no roots, so $d = \deg f \ge 1$. By the first lemma $x$ is irrational, so Liouville's inequality gives $A > 0$ with $|x - a/b| \ge A/b^d$ for all $a$ and $b \ge 1$. Choose $n > d$ with $2^{n-d} > 1/A$. By the definition there are $a$ and $b > 1$ with $x \ne a/b$ and $|x - a/b| < b^{-n}$. Then $A/b^d < b^{-n}$, so $b^{n-d} < 1/A$. But $b \ge 2$, so $b^{n-d} \ge 2^{n-d} > 1/A$. This is a contradiction. $\square$

::: mathlib
`Liouville.transcendental` · `Mathlib.NumberTheory.Transcendental.Liouville.Basic`

The conclusion is `Transcendental ℤ x`, for integer coefficients. The first lemma is `Liouville.irrational`.

<?decl Liouville.transcendental?>
:::

**Example.** A rational number $p/q$ is algebraic, so it is not a Liouville number. The first lemma shows this directly: for $p/q = \frac12$ and $n = 3$, every $a/b \ne \frac12$ has $|\frac12 - a/b| \ge \frac1{2b} > b^{-3}$.

#### Liouville's constant

For an integer $m \ge 2$, let
$$x_m = \sum_{i \ge 0}m^{-i!}, \qquad S_k = \sum_{i=0}^{k}m^{-i!}, \qquad R_k = \sum_{i > k}m^{-i!}.$$
The series converges, since its terms are at most $m^{-i}$ for $i \ge 1$, and $x_m = S_k + R_k$.

**Theorem.** For each integer $m \ge 2$, $x_m$ is a Liouville number, so it is transcendental.

*Proof.* Fix $k \ge 0$ and let $b = m^{k!}$, so $b \ge 2$.

The partial sum: for $i \le k$, $i!$ divides $k!$, so $m^{-i!} = m^{k! - i!}/b$ with an integer numerator. So $S_k = p/b$ for an integer $p$.

The remainder is positive, since all its terms are positive. So $x_m \ne p/b$.

The bound: for $i \ge k + 1$, $i! \ge (k + 1)! + (i - k - 1)$, since $(j + 1)! - j! = j \cdot j! \ge 1$ for $j \ge 1$. The inequality is strict for $i \ge k + 3$. So
$$R_k < \sum_{t \ge 0}m^{-(k+1)! - t} = \frac{m}{m - 1}m^{-(k+1)!} \le 2m^{-(k+1)!}.$$
Now $(k + 1)! = k \cdot k! + k!$, so $2m^{-(k+1)!} = 2m^{-k!} \cdot b^{-k} \le b^{-k}$, since $m^{k!} \ge 2$. So $0 < x_m - p/b < b^{-k}$.

Given $n$, take $k = n$. Then $a = p$ and $b = m^{n!}$ satisfy the definition of a Liouville number. Liouville's theorem gives the transcendence. $\square$

::: mathlib
`transcendental_liouvilleNumber` · `Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber`

The hypothesis is `2 ≤ m` for a natural number $m$, and the conclusion is `Transcendental ℤ (liouvilleNumber m)`. The steps of the proof are `LiouvilleNumber.partialSum_eq_rat`, `LiouvilleNumber.remainder_pos` and `LiouvilleNumber.remainder_lt`, and the Liouville property is `liouville_liouvilleNumber`.

<?decl transcendental_liouvilleNumber?>
:::

**Example.** For $m = 10$, $x_{10} = 0.110001000000000000000001\ldots$, with a digit $1$ in the decimal places $1, 2, 6, 24, 120, \dots$ and $0$ elsewhere. For $k = 3$, $b = 10^6$ and $p/b = 0.110001$, and $x_{10} - p/b \approx 10^{-24} < b^{-3} = 10^{-18}$.

#### Dirichlet's theorem on the circle

**Theorem (Dirichlet).** Let $T > 0$, let $\xi \in \mathbb{R}/T\mathbb{Z}$ and let $n \ge 1$. There is $j$ with $1 \le j \le n$ and $\|j\xi\| \le T/(n + 1)$.

*Proof.* For $i = 0, 1, \dots, n$ let $x_i \in [0, T)$ be the representative of $i\xi$. These are $n + 1$ numbers in $[0, T)$. If two of them are equal, say $x_i = x_{i'}$ with $i < i'$, then $(i' - i)\xi = 0$ and $j = i' - i$ works. Otherwise put them in increasing order, $y_0 < y_1 < \cdots < y_n$. The $n + 1$ gaps
$$y_1 - y_0, \quad y_2 - y_1, \quad \dots, \quad y_n - y_{n-1}, \quad T + y_0 - y_n$$
are positive and their sum is $T$. So one of them is at most $T/(n + 1)$.

If it is $y_{t+1} - y_t$, with $y_{t+1} = x_{i'}$ and $y_t = x_i$, then $y_{t+1} - y_t$ is a representative of $(i' - i)\xi$, so $\|(i' - i)\xi\| \le T/(n + 1)$. If it is $T + y_0 - y_n$, with $y_n = x_{i'}$ and $y_0 = x_i$, then $y_n - y_0 - T$ is a representative of $(i' - i)\xi$ of the same absolute value. In both cases $i \ne i'$, both are in $\{0, \dots, n\}$, and $j = |i' - i|$ is in $\{1, \dots, n\}$, with $\|j\xi\| = \|(i' - i)\xi\|$ since the norm is symmetric. $\square$

::: mathlib
`AddCircle.exists_norm_nsmul_le` · `Mathlib.NumberTheory.WellApproximable`

The statement is `∃ j ∈ Icc 1 n, ‖j • ξ‖ ≤ T / (n + 1)` for `ξ : AddCircle T`. The Lean proof deduces it from `NormedAddCommGroup.exists_norm_nsmul_le`, which works in a compact connected group with a Haar measure: there the balls of radius $T/(2(n + 1))$ around the points $i\xi$ cannot be disjoint, by a measure count in place of the count of gaps.

<?decl AddCircle.exists_norm_nsmul_le?>
:::

**Example.** For $T = 1$, $\xi = \sqrt2 \bmod 1$ and $n = 4$, the multiples $j\sqrt2$ for $j = 1, 2, 3, 4$ are $1.414$, $2.828$, $4.243$, $5.657$, with norms $0.414$, $0.172$, $0.243$, $0.343$. The bound is $\frac15 = 0.2$, and $j = 2$ satisfies it.

**Example.** The bound is sharp. For $T = 1$ and $\xi = \frac1{n+1} \bmod 1$, $\|j\xi\| = \min(j, n + 1 - j)/(n + 1) \ge 1/(n + 1)$ for $1 \le j \le n$, with equality for $j = 1$ and $j = n$.

#### Siegel's lemma

For a matrix $A = (a_{ij})$ with real entries, write $\|A\| = \max_{i,j}|a_{ij}|$, and for a vector $t$ write $\|t\| = \max_j |t_j|$. These are the sup norms.

**Theorem (Siegel's lemma).** Let $0 < m < n$ and let $A$ be an $m \times n$ matrix with entries in $\mathbb{Z}$. Put $a = \max(1, \|A\|)$. Then there is $t \in \mathbb{Z}^n$ with $t \ne 0$, $A t = 0$ and
$$\|t\| \le (n a)^{m/(n - m)}.$$

*Proof.* Put $X = (n a)^{m/(n - m)}$ and $B = \lfloor X \rfloor$. Since $n a \ge 1$, $X \ge 1$ and $B \ge 1$. Also $X < B + 1$, so $(n a)^m = X^{n - m} < (B + 1)^{n - m}$.

Let $V$ be the set of vectors $x \in \mathbb{Z}^n$ with $0 \le x_j \le B$ for each $j$. It has $(B + 1)^n$ elements. Fix a row $i$ of $A$. Let $P_i$ be the sum of the positive entries of the row and let $N_i$ be the sum of the absolute values of the negative entries. For $x \in V$, the coordinate $(A x)_i = \sum_j a_{ij} x_j$ is an integer in the interval $[-N_i B, P_i B]$. This interval contains $(P_i + N_i)B + 1$ integers, and $P_i + N_i = \sum_j |a_{ij}| \le n a$. So $(A x)_i$ takes at most $n a B + 1$ values, and the vector $A x$ takes at most $(n a B + 1)^m$ values as $x$ runs through $V$.

Now $n a B + 1 \le n a B + n a = n a (B + 1)$. So
$$(n a B + 1)^m \le (n a)^m (B + 1)^m < (B + 1)^{n - m}(B + 1)^m = (B + 1)^n.$$
The set $V$ has more elements than the set of values of $x \mapsto A x$. By the pigeonhole principle there are $x \ne y$ in $V$ with $A x = A y$. Put $t = x - y$. Then $t \ne 0$ and $A t = 0$. Each entry of $t$ is a difference of two integers in $[0, B]$, so $|t_j| \le B \le X$. $\square$

Each hypothesis has a role. The condition $m < n$ makes the exponent finite and gives the strict inequality of the count. The condition $m > 0$ excludes the empty system, for which every $t$ is a solution and the exponent $0$ gives the bound $1$. The maximum with $1$ makes the proof work for the zero matrix, where $n a B + 1 \le n a (B + 1)$ needs $n a \ge 1$.

::: mathlib
`Int.Matrix.exists_ne_zero_int_vec_norm_le` · `Mathlib.NumberTheory.SiegelsLemma`

The matrix is `A : Matrix α β ℤ` with finite index types, and the hypotheses are `Fintype.card α < Fintype.card β` and `0 < Fintype.card α`. The conclusion gives `t : β → ℤ` with `t ≠ 0`, `A *ᵥ t = 0` and the bound on `‖t‖`, for the sup norm of the local instance `Matrix.seminormedAddCommGroup`. The variant `Int.Matrix.exists_ne_zero_int_vec_norm_le'` assumes $A \ne 0$ and drops the maximum with $1$.

<?decl Int.Matrix.exists_ne_zero_int_vec_norm_le?>
:::

**Example.** Take the $2 \times 3$ matrix with rows $(1, 1, 1)$ and $(1, 2, 3)$. Here $m = 2$, $n = 3$, $a = 3$, and the bound is $(3 \cdot 3)^{2/1} = 81$. The solution $t = (1, -2, 1)$ has $\|t\| = 1$: indeed $1 - 2 + 1 = 0$ and $1 - 4 + 3 = 0$. The bound of the lemma is far from sharp here, but its form, a power of $n a$ with exponent $m/(n - m)$, is the one that a proof of transcendence needs.

### Examples

**Example.** With $T = 1$ and $\xi = x \bmod 1$ for $x \in \mathbb{R}$, the theorem gives $j \in \{1, \dots, n\}$ and $a \in \mathbb{Z}$ with $|jx - a| \le 1/(n + 1)$. This is the theorem of Section 4.7. If $x$ is irrational, letting $n$ grow gives infinitely many fractions $a/j$ with $|x - a/j| < 1/j^2$.

**Counterexample.** The exponent $d$ in Liouville's inequality cannot be lowered for $d = 2$. The fractions $\frac32, \frac75, \frac{17}{12}, \frac{41}{29}, \dots$ satisfy $|\sqrt2 - a/b| < 1/b^2$, so for an exponent $e < 2$ and a constant $A > 0$, the inequality $|\sqrt2 - a/b| \ge A/b^e$ fails for large $b$ along these fractions.

**Counterexample.** Siegel's lemma needs $m < n$. The $2 \times 2$ identity matrix has the only solution $t = 0$ of $A t = 0$, so for $m = n$ no bound is possible.

**Example.** The exponent $m/(n - m)$ falls as the number $n$ of unknowns grows. For one equation $a_1 t_1 + \dots + a_n t_n = 0$ with $|a_j| \le H$, the lemma gives a nonzero integer solution with $\|t\| \le (n H)^{1/(n - 1)}$. For $n = 3$ and $H = 100$ this is $\sqrt{300} < 18$, and for $n = 11$ it is $1100^{1/10} < 2.02$, so there is a solution with entries in $\{-2, \dots, 2\}$.

**Counterexample.** The sum $\sum_{i \ge 0}m^{-2^i}$ has exponents that only double. Its partial sums $p/b$ with $b = m^{2^k}$ give $|x - p/b|$ of size about $b^{-2}$, so this proof does not show that it is a Liouville number.

### The library around it

Section 2 of this chapter describes the predicate `LiouvilleWith p x` with a fixed exponent, the measure and the category of the set of Liouville numbers, and the module on well approximable points with Gallagher's theorem. The real form of Dirichlet's theorem, `Real.exists_int_int_abs_mul_sub_le`, is proved in Section 4.7. The general form `NormedAddCommGroup.exists_norm_nsmul_le` applies to a torus $\mathbb{R}^k/\mathbb{Z}^k$ with the sup norm, and gives simultaneous approximation. Section 2 of this chapter describes the form of Siegel's lemma over the ring of integers of a number field, `NumberField.house.exists_ne_zero_int_vec_house_le`, which bounds the house of the entries of the solution.

### Exercises

1. (A) Write the first $30$ decimal digits of $x_{10}$.
2. (A) Show that $x + q$ is a Liouville number when $x$ is one and $q$ is rational.
3. (A) Compute the constant $A$ of the proof of Liouville's inequality for $\alpha = \sqrt[3]2$ and $f = X^3 - 2$.
4. (B) Show that $\sum_{i \ge 0}m^{-i!}$ with an integer $m \ge 2$ is not a quotient of two integers by the first lemma, without the transcendence.
5. (B) Show that $\sum_{i \ge 0}\varepsilon_i 2^{-i!}$ is a Liouville number for each sequence $\varepsilon_i \in \{1, 2\}$, and deduce that there are uncountably many Liouville numbers.
6. (B) For $T = 1$ and $\xi = \varphi \bmod 1$, find for $n = 1, \dots, 8$ the $j$ of Dirichlet's theorem.
7. (B) For $T = 1$ and $\xi = x \bmod 1$ with $x$ irrational, show that the inequality of Dirichlet's theorem is strict.
8. (A) Apply Siegel's lemma to the $1 \times 2$ matrix $(a, b)$ with integers $0 < a \le b$. Compare the bound $2b$ with the solution $(b, -a)/\gcd(a, b)$.
9. (B) Show that Siegel's lemma with $m = 1$ and $n = 2$ and the bound $2 \max(1, \|A\|)$ cannot be improved to $\max(1, \|A\|)/2$: use the matrix $(1, b)$.
10. (C) Prove Dirichlet's theorem on the torus $(\mathbb{R}/\mathbb{Z})^2$: for $\xi_1, \xi_2$ and $N \ge 1$ there is $1 \le j \le N^2$ with $\|j\xi_1\|, \|j\xi_2\| \le 1/N$. Use $N^2 + 1$ points and $N^2$ squares.

### Notes and history

The proof of Liouville's inequality follows the module `Mathlib.NumberTheory.Transcendental.Liouville.Basic`, which separates the estimate for a function with bounded derivative from the integrality of $b^df(a/b)$. The module on well approximable numbers proves Dirichlet's theorem by a measure count, and the count of gaps of this section is the classical form of the same pigeonhole principle.

### Reference

<?reference?>
