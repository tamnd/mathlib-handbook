---
title: The regularized hypergeometric function
kind: theory
modules:
  - Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
explains:
  E3: [Complex.regularizedHGFun]
  E2: [Complex.regularizedHGFunSeries, Complex.regularizedGaussHGFunSeries, Complex.regularizedGaussHGFun, Complex.radius_regularizedHGFunSeries_eq_top_of_finite, Complex.radius_regularizedHGFunSeries_eq_one, Complex.radius_regularizedGaussHGFunSeries_eq_one]
  E1: auto
lower:
  Complex.regularizedHGFunSeries: "the formal power series with the coefficients Complex.regularizedHGFunCoeff, an intermediate object whose sum is Complex.regularizedHGFun"
  Complex.regularizedGaussHGFunSeries: "the special case of Complex.regularizedHGFunSeries with two upper parameters and one lower parameter"
  Complex.regularizedGaussHGFun: "the special case of Complex.regularizedHGFun with two upper parameters and one lower parameter"
  Complex.radius_regularizedHGFunSeries_eq_top_of_finite: "the polynomial case of the radius, a companion of Complex.radius_regularizedHGFunSeries_eq_top"
  Complex.radius_regularizedHGFunSeries_eq_one: "the case of equal size of the radius, an application of the ratio test as in Complex.radius_regularizedHGFunSeries_eq_top"
  Complex.radius_regularizedGaussHGFunSeries_eq_one: "the Gauss case of Complex.radius_regularizedHGFunSeries_eq_one"
families: []
requires: [V19.C01, V19.C02, V17.C07]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The regularized hypergeometric function

### Overview

Section 3 met the hypergeometric series as a family of power series that contains the exponential, the geometric series and the Bessel functions. The classical series ${}_pF_q$ has a defect: its coefficients contain $1/(b_j)_n$, and this is not defined when a lower parameter $b_j$ is a nonpositive integer. The regularized function ${}_p\tilde{F}_q$ divides the classical coefficients by $\prod_j\Gamma(b_j)$. Then the coefficients contain $1/\Gamma(b_j + n)$, which is defined for every $b_j$ because $1/\Gamma$ is entire (Section 2). So ${}_p\tilde{F}_q$ makes sense for all complex parameters, and one formula covers all cases.

This section gives the definition and its first properties, and then answers the first question about a power series: where does it converge? The answer depends only on the numbers $p$ and $q$ of parameters, and on the upper parameters:

- if an upper parameter is a nonpositive integer, the series is a polynomial and the radius is $\infty$;
- if $p \le q$, the radius is $\infty$ (Section 3);
- if $p = q + 1$ and no upper parameter is a nonpositive integer, the radius is $1$.

The case $p = 2$, $q = 1$ is the regularized Gauss function, and the third case gives its radius $1$ for every lower parameter $c$.

The notation is the one of Section 3: $a = \{a_1, \ldots, a_p\}$ and $b = \{b_1, \ldots, b_q\}$ are finite families of complex numbers, $(x)_n = x(x + 1)\cdots(x + n - 1)$ is the ascending Pochhammer symbol with $(x)_0 = 1$, and
$$C_{a,b}(n) = \frac{\prod_i (a_i)_n}{n!\prod_j\Gamma(b_j + n)}.$$
At a pole of $\Gamma$ the value $1/\Gamma = 0$ is used, as the entire function $1/\Gamma$ gives.

### Definitions

**Definition (Regularized hypergeometric function).** The regularized hypergeometric series with parameters $a$ and $b$ is the power series $\sum_{n \ge 0}C_{a,b}(n)\,z^n$. The regularized hypergeometric function ${}_p\tilde{F}_q(a; b; z)$ is its sum
$${}_p\tilde{F}_q(a; b; z) = \sum_{n \ge 0}\frac{\prod_i (a_i)_n}{n!\prod_j\Gamma(b_j + n)}\,z^n.$$

The motivation is the classical series. If no $b_j$ is a nonpositive integer, then $\Gamma(b_j + n) = \Gamma(b_j)(b_j)_n$ by the functional equation of Section 1, so
$${}_p\tilde{F}_q(a; b; z) = \frac{1}{\prod_j\Gamma(b_j)}\,{}_pF_q(a; b; z), \qquad {}_pF_q(a; b; z) = \sum_{n \ge 0}\frac{\prod_i (a_i)_n}{\prod_j (b_j)_n}\,\frac{z^n}{n!}.$$
The regularized function is the classical one with a constant factor removed. This factor has poles, and the regularized function has none.

The first properties follow from the formula for the coefficients.

(a) The function depends only on the families $a$ and $b$, not on the order of their elements, since the products do not depend on the order.

(b) The value at $0$ is $C_{a,b}(0) = 1/\prod_j\Gamma(b_j)$. It is $0$ if and only if some $b_j$ is a nonpositive integer.

(c) With no parameters, $C(n) = 1/n!$, so ${}_0\tilde{F}_0(;; z) = e^z$.

(d) Inside the disc of convergence, the derivative raises each parameter by $1$: $(n + 1)C_{a,b}(n + 1) = \big(\prod_i a_i\big)C_{a+1,b+1}(n)$, since $(a_i)_{n+1} = a_i(a_i + 1)_n$ and $\Gamma(b_j + 1 + n) = \Gamma(b_j + (n + 1))$.

::: mathlib
`Complex.regularizedHGFun` · `Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric`

The parameters are `a b : Multiset ℂ`, so property (a) holds by construction. `Complex.regularizedHGFunSeries a b` is `FormalMultilinearSeries.ofScalars ℂ (regularizedHGFunCoeff a b)`, and `Complex.regularizedHGFun a b z` is its sum `FormalMultilinearSeries.sum`, a `tsum`: outside the disc of convergence the value is the junk value $0$. The properties are `regularizedHGFun_zero`, `regularizedHGFun_zero_zero` and `mul_regularizedHGFunCoeff`.

<?decl Complex.regularizedHGFun?>
<?decl Complex.regularizedHGFunSeries?>
<?decl Complex.regularizedHGFunSeries_coeff?>
<?decl Complex.regularizedHGFun_zero?>
<?decl Complex.regularizedHGFun_zero_zero?>
<?decl Complex.mul_regularizedHGFunCoeff?>
<?decl FormalMultilinearSeries.sum?>
:::

**Definition (Regularized Gauss function).** For $a, b, c \in \mathbb{C}$, the regularized Gauss function is the case $p = 2$, $q = 1$:
$${}_2\tilde{F}_1(a, b; c; z) = \sum_{n \ge 0}\frac{(a)_n(b)_n}{n!\,\Gamma(c + n)}\,z^n.$$
It is symmetric in $a$ and $b$, and for $c$ not a nonpositive integer it equals ${}_2F_1(a, b; c; z)/\Gamma(c)$, the Gauss function of Section 3 divided by $\Gamma(c)$.

::: mathlib
`Complex.regularizedGaussHGFun` · `Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric`

`regularizedGaussHGFunSeries a b c` is `regularizedHGFunSeries {a, b} {c}`, and `regularizedGaussHGFun a b c z` is its sum. The coefficient is `coeff_regularizedGaussHGFunSeries`, and the symmetry is `regularizedGaussHGFun_symm`. The link with the Gauss function of Section 3 is `Complex.ordinaryHypergeometric_div_Gamma_eq`.

<?decl Complex.regularizedGaussHGFun?>
<?decl Complex.regularizedGaussHGFunSeries?>
<?decl Complex.coeff_regularizedGaussHGFunSeries?>
<?decl Complex.regularizedGaussHGFun_symm?>
:::

### Theorems and proofs

**Lemma (The polynomial case).** If some $a_i = -k$ with $k \in \mathbb{N}$, then $C_{a,b}(n) = 0$ for all $n > k$. So the series is a polynomial of degree at most $k$, and its radius of convergence is $\infty$.

*Proof.* For $n > k$ the product $(-k)_n = (-k)(-k + 1)\cdots(-k + n - 1)$ contains the factor $-k + k = 0$. So the numerator of $C_{a,b}(n)$ is $0$. A power series with only finitely many nonzero coefficients converges everywhere. $\square$

::: mathlib
`Complex.radius_regularizedHGFunSeries_eq_top_of_finite` · `Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric`

The hypotheses are `j ∈ a` and `j = -n`. `Complex.regularizedHGFunCoeff_eq_zero_iff` lists all zero coefficients: some $a_i = -k$ with $k < n$, or some $b_j + n$ is a nonpositive integer. For the Gauss function, `radius_regularizedGaussHGFunSeries_eq_top_of_left` and `radius_regularizedGaussHGFunSeries_eq_top_of_right` treat $a = -k$ and $b = -k$.

<?decl Complex.radius_regularizedHGFunSeries_eq_top_of_finite?>
<?decl Complex.regularizedHGFunCoeff_eq_zero_iff?>
<?decl Complex.radius_regularizedGaussHGFunSeries_eq_top_of_left?>
<?decl Complex.radius_regularizedGaussHGFunSeries_eq_top_of_right?>
:::

**Lemma (Ratio of coefficients).** Suppose that no $a_i$ is a nonpositive integer. Then $C_{a,b}(n) \ne 0$ for all large $n$, and for these $n$
$$\frac{C_{a,b}(n + 1)}{C_{a,b}(n)} = \frac{\prod_i (a_i + n)}{(n + 1)\prod_j (b_j + n)}.$$

*Proof.* Each factor $a_i + m$ of $(a_i)_n$ is nonzero, so the numerator of $C_{a,b}(n)$ is nonzero for every $n$. For $n$ larger than $|b_j|$ for all $j$, no $b_j + n$ is a nonpositive integer, so $\Gamma(b_j + n)$ is finite and nonzero. For such $n$ the coefficient is nonzero. The quotient follows from $(a_i)_{n+1} = (a_i)_n(a_i + n)$, $(n + 1)! = n!(n + 1)$ and $\Gamma(b_j + n + 1) = (b_j + n)\Gamma(b_j + n)$. $\square$

**Theorem (Radius one).** Suppose that $p = q + 1$ and that no $a_i$ is a nonpositive integer. Then the regularized hypergeometric series has radius of convergence $1$.

*Proof.* By the lemma, for large $n$,
$$\left|\frac{C_{a,b}(n + 1)}{C_{a,b}(n)}\right| = \frac{\prod_{i=1}^{q+1}|1 + a_i/n|}{(1 + 1/n)\prod_{j=1}^{q}|1 + b_j/n|},$$
after division of the numerator and the denominator by $n^{q+1}$. Each factor tends to $1$ as $n \to \infty$, so the quotient tends to $1$. By the ratio test for the radius of a power series, the radius is $1/1 = 1$. $\square$

::: mathlib
`Complex.radius_regularizedHGFunSeries_eq_one` · `Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric`

The hypotheses are `a.card = b.card + 1` and `∀ j ∈ a, ∀ k : ℕ, j ≠ -k`. The proof uses `eventually_atTop_regularizedHGFunCoeff_ne_zero`, `regularizedHGFunCoeff_add_one_div_self` and `FormalMultilinearSeries.ofScalars_radius_eq_inv_of_tendsto`. Without the hypothesis on $a$, `radius_regularizedHGFunSeries_ge_one` gives a radius of at least $1$, and `analyticOnNhd_regularizedHGFun_of_card_eq_add_one` gives holomorphy on the unit disc.

<?decl Complex.radius_regularizedHGFunSeries_eq_one?>
<?decl Complex.eventually_atTop_regularizedHGFunCoeff_ne_zero?>
<?decl Complex.regularizedHGFunCoeff_add_one_div_self?>
<?decl FormalMultilinearSeries.ofScalars_radius_eq_inv_of_tendsto?>
<?decl Complex.radius_regularizedHGFunSeries_ge_one?>
:::

**Corollary (The Gauss case).** If neither $a$ nor $b$ is a nonpositive integer, the series of ${}_2\tilde{F}_1(a, b; c; z)$ has radius $1$ for every $c \in \mathbb{C}$.

*Proof.* The upper family $\{a, b\}$ has $2 = 1 + 1$ elements and the lower family $\{c\}$ has $1$. The theorem applies. $\square$

::: mathlib
`Complex.radius_regularizedGaussHGFunSeries_eq_one` · `Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric`

The hypothesis is `∀ k : ℕ, a ≠ -k ∧ b ≠ -k`. The bound `radius_regularizedGaussHGFunSeries_ge_one` holds for all parameters.

<?decl Complex.radius_regularizedGaussHGFunSeries_eq_one?>
<?decl Complex.radius_regularizedGaussHGFunSeries_ge_one?>
:::

The case $p \le q$ has the same proof, with a quotient that tends to $0$. Section 3 gives it, and it shows that ${}_p\tilde{F}_q(a; b; \cdot)$ is entire for $p \le q$.

### Examples

**Example (The exponential).** With no parameters, $C(n) = 1/n!$ because the empty products are $1$. So ${}_0\tilde{F}_0(;; z) = \sum z^n/n! = e^z$ for all $z$. Property (d) reads $\frac{d}{dz}e^z = e^z$, with the empty product $1$ in front.

**Example (The geometric series).** Let $p = 1$, $q = 0$ and $a = \{1\}$. Then $(1)_n = n!$, so $C(n) = 1$, and
$${}_1\tilde{F}_0(1;; z) = \sum_{n \ge 0}z^n = \frac{1}{1 - z} \quad (|z| < 1).$$
Here $p = q + 1$ and $1$ is not a nonpositive integer, so the theorem gives radius $1$, as the geometric series has. For $|z| \ge 1$ the series diverges, and the Mathlib value is the junk value $0$, not $1/(1 - z)$.

**Example (A lower parameter at a pole).** Let $c = 0$. The classical ${}_2F_1(a, b; 0; z)$ is not defined, since $(0)_n = 0$ for $n \ge 1$. In the regularized function, $C(0) = 1/\Gamma(0) = 0$ and, for $n \ge 1$, $\Gamma(n) = (n - 1)!$. With $(a)_n = a(a + 1)_{n-1}$ and $(b)_n = b(b + 1)_{n-1}$,
$${}_2\tilde{F}_1(a, b; 0; z) = \sum_{n \ge 1}\frac{ab\,(a + 1)_{n-1}(b + 1)_{n-1}}{n!\,(n - 1)!}z^n = ab\,z\,{}_2\tilde{F}_1(a + 1, b + 1; 2; z),$$
because $\Gamma(2 + (n - 1)) = n!$. The regularized function at the pole is a finite function, given by a shift of the parameters.

**Example (A polynomial).** Let $a = -1$. Then $(-1)_0 = 1$, $(-1)_1 = -1$ and $(-1)_n = 0$ for $n \ge 2$. So
$${}_2\tilde{F}_1(-1, b; c; z) = \frac{1}{\Gamma(c)} - \frac{b}{\Gamma(c + 1)}\,z$$
for all $z$, in accordance with the lemma on the polynomial case with $k = 1$. For $c = 0$ the value is $-bz$, and this agrees with the previous example, since ${}_2\tilde{F}_1(0, b + 1; 2; z) = 1/\Gamma(2) = 1$.

### The library around it

The module uses multisets for the parameters, so the families $a$ and $b$ have no order, and the numbers $p$ and $q$ are `a.card` and `b.card`. All results are over $\mathbb{C}$. The Gauss function of Section 3 works over a general field and algebra, and `Complex.ordinaryHypergeometric_div_Gamma_eq` links the two when $c$ is not a nonpositive integer.

- `Complex.regularizedHGFunSeries_zero_zero`: the series without parameters is the exponential series.
- `Complex.hasDerivAt_regularizedHGFun`: property (d) for the function, inside the disc of convergence.

The module has no result for $p \ge q + 2$, where the radius is $0$ unless the series is a polynomial, and no contiguous relations for ${}_2\tilde{F}_1$ beyond the case ${}_0\tilde{F}_1$ used for the Bessel functions in Section 3.

Common errors of a learner:

- Reading `regularizedHGFun a b z` outside the disc of convergence as the analytic continuation. It is the junk value $0$ of a divergent `tsum`.
- Forgetting the factor $\prod_j\Gamma(b_j)$ when comparing with a table of the classical ${}_pF_q$.

### Exercises

1. (A) Let $a$ be a complex number that is not a nonpositive integer. Show that ${}_1\tilde{F}_1(a; a; z) = e^z/\Gamma(a)$. What is ${}_1\tilde{F}_1(0; 0; z)$?
2. (A) Compute ${}_2\tilde{F}_1(-2, b; c; z)$ as a polynomial in $z$.
3. (B) Show that ${}_1\tilde{F}_0(a;; z) = (1 - z)^{-a}$ for $|z| < 1$, with the principal branch of Chapter 1, Section 3. Hint: both sides satisfy $(1 - z)f'(z) = af(z)$ and $f(0) = 1$.
4. (A) Let $b$ be a complex number that is not a nonpositive integer. Use Exercise 3 to show that ${}_2\tilde{F}_1(a, b; b; z) = (1 - z)^{-a}/\Gamma(b)$ for $|z| < 1$.
5. (B) Show that ${}_0\tilde{F}_1(; \tfrac12; z^2/4) = \cosh(z)/\sqrt{\pi}$ for all $z$. Hint: $\Gamma(n + \tfrac12) = \frac{(2n)!}{4^n n!}\sqrt{\pi}$.
6. (B) Prove property (d), and deduce that $\frac{d}{dz}\,{}_2\tilde{F}_1(a, b; c; z) = ab\,{}_2\tilde{F}_1(a + 1, b + 1; c + 1; z)$ for $|z| < 1$.
7. (C) Let $p \ge q + 2$ and suppose that no $a_i$ is a nonpositive integer. Show that the radius of convergence of the series is $0$.

### Notes and history

The series ${}_2F_1$ carries the name of Gauss, and the general ${}_pF_q$ is the generalized hypergeometric series of the textbooks. The regularized form ${}_2\tilde{F}_1 = {}_2F_1/\Gamma(c)$ is standard in tables of special functions, because it is entire in $c$. The regularization of ${}_0F_1$ is implicit in the series of the Bessel function $J_a$, which has the factor $1/\Gamma(k + a + 1)$.

### Reference

<?reference?>
