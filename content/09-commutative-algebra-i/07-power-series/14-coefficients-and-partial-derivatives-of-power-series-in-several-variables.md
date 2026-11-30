---
title: Coefficients and partial derivatives of power series in several variables
kind: theory
modules:
  - Mathlib.RingTheory.MvPowerSeries.Basic
  - Mathlib.RingTheory.MvPowerSeries.Derivative
  - Mathlib.RingTheory.MvPowerSeries.Expand
explains:
  E2: [MvPowerSeries.monomial, MvPowerSeries.C, MvPolynomial.toMvPowerSeries, MvPowerSeries.map, MvPowerSeries.expand, MvPowerSeries.coeff_prod, MvPowerSeries.coeff_pow, MvPowerSeries.coeff_eq_zero_of_constantCoeff_nilpotent, MvPowerSeries.X_pow_dvd_iff, MvPowerSeries.X_dvd_iff, MvPowerSeries.coeff_pderiv, MvPowerSeries.pderiv_coe, MvPowerSeries.trunc_pderiv, MvPowerSeries.pderiv_pow, MvPowerSeries.pderiv_inv, "MvPowerSeries.pderiv_inv'", MvPowerSeries.pderiv.ext]
  E1: auto
lower:
  MvPowerSeries.monomial: "the series with one nonzero coefficient, the building block of MvPowerSeries.X and MvPowerSeries.C; MvPowerSeries.monomial_mul_monomial gives its product"
  MvPowerSeries.C: "the constant series, equal to MvPowerSeries.monomial at the exponent 0 by MvPowerSeries.monomial_zero_eq_C"
  MvPolynomial.toMvPowerSeries: "the coercion of polynomials to power series with the same coefficients, by MvPolynomial.coeff_coe; MvPolynomial.coeToMvPowerSeries.ringHom is its ring form"
  MvPowerSeries.map: "the change of coefficients along a ring map, computed by MvPowerSeries.coeff_map"
  MvPowerSeries.expand: "the form for several variables of PowerSeries.expand, the substitution of the p-th power of each variable"
  MvPowerSeries.coeff_prod: "the form of MvPowerSeries.coeff_mul for a finite product, by induction on the number of factors"
  MvPowerSeries.coeff_pow: "the case of MvPowerSeries.coeff_prod with equal factors"
  MvPowerSeries.coeff_eq_zero_of_constantCoeff_nilpotent: "a consequence of MvPowerSeries.coeff_pow, the step behind MvPowerSeries.WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_isNilpotent"
  MvPowerSeries.X_pow_dvd_iff: "a coefficient criterion for divisibility by a power of a variable, the form for several variables of PowerSeries.X_pow_dvd_iff"
  MvPowerSeries.X_dvd_iff: "the case n = 1 of MvPowerSeries.X_pow_dvd_iff"
  MvPowerSeries.coeff_pderiv: "the coefficient formula that defines MvPowerSeries.pderiv"
  MvPowerSeries.pderiv_coe: "the compatibility of MvPowerSeries.pderiv with MvPolynomial.pderiv under the coercion of polynomials"
  MvPowerSeries.trunc_pderiv: "the compatibility of MvPowerSeries.pderiv with MvPowerSeries.trunc, a consequence of MvPowerSeries.coeff_pderiv"
  MvPowerSeries.pderiv_pow: "the power rule of MvPowerSeries.pderiv, a case of Derivation.leibniz_pow"
  MvPowerSeries.pderiv_inv: "the derivative of the inverse of a unit, a consequence of the Leibniz rule of MvPowerSeries.pderiv"
  "MvPowerSeries.pderiv_inv'": "the form of MvPowerSeries.pderiv_inv over a field, with the inverse of MvPowerSeries that is 0 when the constant coefficient is 0"
  MvPowerSeries.pderiv.ext: "the uniqueness of a series with given partial derivatives and constant coefficient, the form for several variables of PowerSeries.derivative.ext"
families: []
requires: [V06.C05, V09.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Coefficients and partial derivatives of power series in several variables

### Overview

Section 2 of this chapter defines the ring $R[[\sigma]]$ of power series in the variables $X_s$, $s \in \sigma$, and proves its main structural facts: the unit criterion and the domain property. Most computations with these series use a smaller set of tools. This section collects them. It has three parts.

The first part is about the basic series and maps: the monomials $r X^d$, the constant series, the polynomials seen as power series, the change of coefficients along a ring map, and the expansion $X_s \mapsto X_s^p$. Each of them is fixed by its coefficients, so each statement about them is a statement about coefficients.

The second part computes coefficients. The coefficient of a product of several factors is a sum over the ways to split the exponent vector among the factors. This formula gives the coefficients of a power, and with it a bound: if the constant coefficient of $f$ is nilpotent, then the low coefficients of the high powers of $f$ are $0$. The same kind of argument decides when a power of a variable divides a series: exactly when the coefficients of the monomials with a small exponent of that variable are $0$.

The third part is about the partial derivatives $\partial_i$. Section 7 of this chapter introduces them as derivations of $R[[\sigma]]$. Here the coefficient formula comes first, and the rules follow from it: the compatibility with polynomials and with truncation, the power rule, the rule for inverses, and the uniqueness of a series with given derivatives and constant coefficient. The last rule needs a hypothesis on $R$, and an example over a field of characteristic $p$ shows why.

Throughout, $R$ is a commutative semiring unless the text says otherwise, $\sigma$ is a set of variables, and an exponent vector $d$ is a finitely supported function $\sigma \to \mathbb{N}$. The total degree of $d$ is $|d| = \sum_s d_s$. For $i \in \sigma$, the vector $e_i$ has the entry $1$ at $i$ and $0$ elsewhere. The coefficient of $f$ at $d$ is $f_d$.

### Definitions

**Definition (Monomial series).** For an exponent vector $d$ and $r \in R$, the monomial $r X^d$ is the series with the coefficient $r$ at $d$ and $0$ at each other exponent. For fixed $d$ the map $r \mapsto r X^d$ is $R$-linear. The product of two monomials is $r X^d \cdot s X^e = rs X^{d + e}$, because the only pair $(p, q)$ with $p + q = d + e$, $p$ in the support of the first factor and $q$ in the support of the second, is $(d, e)$. The variable $X_s$ is the monomial $1 \cdot X^{e_s}$.

**Definition (Constant series).** The constant series of $r \in R$ is $C(r) = r X^0$. By the product of monomials, $C$ is a ring homomorphism $R \to R[[\sigma]]$. It is injective, since $r$ is the constant coefficient of $C(r)$.

**Definition (Polynomials as power series).** A polynomial $\varphi \in R[\sigma]$ is the power series with the same coefficients: $\varphi \mapsto \sum_d \varphi_d X^d$. The product of polynomials and the product of power series have the same coefficient formula, a sum over the pairs $(p, q)$ with $p + q = d$, so this map is an injective ring homomorphism. It sends the polynomial variable $X_s$ to the series variable $X_s$.

**Definition (Change of coefficients).** For a ring homomorphism $\phi : R \to S$, the map $R[[\sigma]] \to S[[\sigma]]$ applies $\phi$ to each coefficient. It is a ring homomorphism, because each coefficient of a product is a finite sum of products of coefficients, and $\phi$ preserves finite sums and products. It fixes the variables and sends $C(r)$ to $C(\phi(r))$.

**Definition (Expansion).** Let $R$ be a commutative ring and $p \ge 1$. The expansion by $p$ is the $R$-algebra homomorphism $R[[\sigma]] \to R[[\sigma]]$ that substitutes $X_s^p$ for each variable $X_s$. On a monomial it gives $r X^d \mapsto r X^{p d}$. So the expansion of $f$ has the coefficient $f_d$ at $p d$, and the coefficient $0$ at each exponent vector with an entry that $p$ does not divide. The substitution is possible because each $X_s^p$ has the constant coefficient $0$. In characteristic $p$, the Frobenius applied to each coefficient of the expansion of $f$ gives $f^p$.

::: mathlib
`MvPowerSeries.expand` · `Mathlib.RingTheory.MvPowerSeries.Expand`

`MvPowerSeries.expand p hp` needs a proof `hp : p ≠ 0` and is the substitution `MvPowerSeries.substAlgHom` at the family `X s ^ p`, made possible by `MvPowerSeries.HasSubst.X_pow`. The coefficient rules are `MvPowerSeries.coeff_expand_smul` and `MvPowerSeries.coeff_expand_of_not_dvd`, and `MvPowerSeries.map_frobenius_expand` is the rule in characteristic $p$.

<?decl MvPowerSeries.expand?>
:::

### Theorems and proofs

#### Coefficients of products and powers

**Proposition (Coefficients of a finite product).** Let $f_j$, $j \in J$, be finitely many power series. For each exponent vector $d$,
$$\Big( \prod_{j \in J} f_j \Big)_d = \sum_{(l_j)} \prod_{j \in J} (f_j)_{l_j},$$
where the sum runs over the families $(l_j)_{j \in J}$ of exponent vectors with $\sum_j l_j = d$.

*Proof.* There are finitely many such families, since $l_j \le d$ for each $j$. Use induction on the number of elements of $J$. For $J$ empty, the product is $1$, and the only family is the empty one, with sum $0$: both sides are $1$ at $d = 0$ and $0$ elsewhere. For $J = J' \cup \{k\}$ with $k \notin J'$, the product formula of Section 2 gives $(F f_k)_d = \sum_{p + q = d} F_p (f_k)_q$ for $F = \prod_{j \in J'} f_j$. The induction hypothesis writes $F_p$ as a sum over the families on $J'$ with sum $p$. A family on $J'$ with sum $p$ together with $l_k = q$ is a family on $J$ with sum $d$, and each family on $J$ arises once in this way. $\square$

**Corollary (Coefficients of a power).** For $n \ge 0$, $(f^n)_d = \sum \prod_{j = 0}^{n - 1} f_{l_j}$, where the sum runs over the families $(l_0, \dots, l_{n-1})$ with $l_0 + \dots + l_{n-1} = d$.

*Proof.* Apply the proposition to $J = \{0, \dots, n - 1\}$ and $f_j = f$. $\square$

**Proposition (Powers with a nilpotent constant coefficient).** Let $c = f_0$ be the constant coefficient of $f$, and let $c^m = 0$. If $m + |d| \le n$, then $(f^n)_d = 0$.

*Proof.* Take a family $(l_0, \dots, l_{n-1})$ with sum $d$. The number of indices $j$ with $l_j \ne 0$ is at most $|d|$, since each nonzero $l_j$ has a total degree of at least $1$. So at least $n - |d| \ge m$ of the vectors $l_j$ are $0$. The product $\prod_j f_{l_j}$ thus has at least $m$ factors equal to $c$, and it is $0$, because $R$ is commutative and $c^m = 0$. Each term of the corollary is $0$. $\square$

This is the coefficient bound behind the topological statement of Section 5: a series with a nilpotent constant coefficient has powers that tend to $0$.

#### Divisibility by a variable

**Proposition (Divisibility by a power of a variable).** Let $s \in \sigma$ and $n \ge 0$. Then $X_s^n$ divides $f$ if and only if $f_m = 0$ for each exponent vector $m$ with $m_s < n$. In particular, $X_s$ divides $f$ if and only if $f_m = 0$ for each $m$ with $m_s = 0$.

*Proof.* The power $X_s^n$ is the monomial $X^{n e_s}$. By the product formula, $(X^{n e_s} g)_m = g_{m - n e_s}$ if $m_s \ge n$, and $(X^{n e_s} g)_m = 0$ if $m_s < n$. So a multiple of $X_s^n$ has the coefficient $0$ at each $m$ with $m_s < n$. Conversely, assume the condition on $f$. Define $g$ by $g_m = f_{m + n e_s}$. Then $X^{n e_s} g$ has the coefficient $f_m$ at each $m$ with $m_s \ge n$, and the coefficient $0 = f_m$ at each $m$ with $m_s < n$. So $f = X_s^n g$. The second claim is the case $n = 1$. $\square$

In one variable, the condition is that the first $n$ coefficients are $0$, and this is `PowerSeries.X_pow_dvd_iff`.

#### Partial derivatives

For $i \in \sigma$, the partial derivative $\partial_i$ of Section 7 is the derivation of $R[[\sigma]]$ that is given by its coefficients.

**Proposition (Coefficients of a partial derivative).** For each exponent vector $n$, $(\partial_i f)_n = (n_i + 1) f_{n + e_i}$.

*Proof idea.* In Mathlib this formula is the definition of $\partial_i$. The content is that the map so defined satisfies the Leibniz rule $\partial_i(fg) = f \partial_i g + g \partial_i f$. Both sides are additive in $f$ and in $g$, and each coefficient of a product depends only on finitely many coefficients of the factors. So it is enough to check the rule on monomials, where $\partial_i(X^a X^b) = (a_i + b_i) X^{a + b - e_i}$ is the sum of $a_i X^{a - e_i} X^b$ and $b_i X^a X^{b - e_i}$. $\square$

On a monomial, the formula gives $\partial_i (r X^d) = d_i r X^{d - e_i}$ for $d_i \ge 1$ and $\partial_i (r X^d) = 0$ for $d_i = 0$. So $\partial_i X_i = 1$, and $\partial_i X_j = 0$ for $j \ne i$.

**Proposition (Polynomials).** For a polynomial $\varphi \in R[\sigma]$, the partial derivative of $\varphi$ as a power series is the power series of the partial derivative of $\varphi$ as a polynomial.

*Proof.* The partial derivative of a polynomial in Chapter 6, Section 6 sends $X^d$ to $d_i X^{d - e_i}$, so its coefficient at $n$ is $(n_i + 1) \varphi_{n + e_i}$. This is the formula of the previous proposition, and two series with the same coefficients are equal. $\square$

**Proposition (Truncation).** For an exponent vector $n$, let $\operatorname{trunc}_n(f)$ be the polynomial with the coefficient $f_m$ at each $m < n$, in the product order, and $0$ elsewhere. Then $\operatorname{trunc}_n(\partial_i f) = \partial_i \operatorname{trunc}_{n + e_i}(f)$.

*Proof.* At $m$, the left side has the coefficient $(m_i + 1) f_{m + e_i}$ if $m < n$ and $0$ otherwise. The right side has the coefficient $(m_i + 1)$ times the coefficient of $\operatorname{trunc}_{n + e_i}(f)$ at $m + e_i$. That coefficient is $f_{m + e_i}$ if $m + e_i < n + e_i$ and $0$ otherwise. Since $m + e_i < n + e_i$ holds exactly when $m < n$, the two sides agree. $\square$

So the derivative of a series can be computed on its truncations, one finite piece at a time.

**Proposition (Power rule).** For $g \in R[[\sigma]]$ and $n \ge 1$, $\partial_i(g^n) = n g^{n - 1} \partial_i g$.

*Proof.* Use induction on $n$. The case $n = 1$ is clear. If the rule holds for $n$, the Leibniz rule gives $\partial_i(g^{n+1}) = g \cdot n g^{n-1} \partial_i g + g^n \partial_i g = (n + 1) g^n \partial_i g$. $\square$

**Proposition (Inverses).** Let $R$ be a commutative ring and $u$ a unit of $R[[\sigma]]$. Then $\partial_i(u^{-1}) = -u^{-2} \partial_i u$. Over a field $k$, the same formula holds for each $f \in k[[\sigma]]$, with the inverse of the library, which is $0$ when $f_0 = 0$.

*Proof.* The Leibniz rule applied to $u u^{-1} = 1$ gives $u \, \partial_i(u^{-1}) + u^{-1} \partial_i u = \partial_i(1) = 0$. Multiply by $u^{-1}$ to get the formula. Over a field, $f$ is a unit when $f_0 \ne 0$, by the unit criterion of Section 2, and the first part applies. When $f_0 = 0$, the library sets $f^{-1} = 0$, and both sides are $0$. $\square$

**Proposition (Uniqueness).** Let $R$ be a commutative ring in which $n a = n b$ implies $a = b$ for each integer $n \ge 1$, such as a domain of characteristic $0$. If $\partial_i f = \partial_i g$ for each $i \in \sigma$ and $f_0 = g_0$, then $f = g$.

*Proof.* Let $m$ be a nonzero exponent vector. Choose $i$ with $m_i \ge 1$, and put $n = m - e_i$. The coefficient of $\partial_i f$ at $n$ is $m_i f_m$, and the coefficient of $\partial_i g$ at $n$ is $m_i g_m$. These are equal, so $f_m = g_m$ by the hypothesis on $R$. At $m = 0$, the coefficients are equal by assumption. $\square$

::: mathlib
`MvPowerSeries.pderiv.ext` · `Mathlib.RingTheory.MvPowerSeries.Derivative`

The hypothesis on $R$ is the class `HasUniqueDiv R`: multiplication by each nonzero natural number is injective on the additive group of $R$. The statement needs `CommRing R`, because the proof cancels in the additive group.

<?decl MvPowerSeries.pderiv.ext?>
:::

### Examples

**Example (A coefficient of a square).** Let $f = X + Y + XY$ in $\mathbb{Z}[[X, Y]]$, and compute the coefficient of $X^2 Y$ in $f^2$. The support of $f$ is $\{(1,0), (0,1), (1,1)\}$. The pairs $(l_0, l_1)$ in this support with $l_0 + l_1 = (2, 1)$ are $((1,0), (1,1))$ and $((1,1), (1,0))$. Each gives the product $1 \cdot 1$, so the coefficient is $2$. The direct expansion $f^2 = X^2 + Y^2 + X^2 Y^2 + 2XY + 2X^2 Y + 2XY^2$ confirms it.

**Example (A nilpotent constant coefficient).** Let $f = 2 + X$ in $(\mathbb{Z}/4\mathbb{Z})[[X]]$. The constant coefficient $c = 2$ satisfies $c^2 = 0$, so $m = 2$. The binomial formula gives the coefficient $\binom{n}{k} 2^{n-k}$ of $X^k$ in $f^n$. This is $0$ in $\mathbb{Z}/4\mathbb{Z}$ when $n - k \ge 2$, that is, when $m + k \le n$, as the proposition says.

**Example (Divisibility).** Let $f = XY + Y^2$ in $R[[X, Y]]$ with $R \ne 0$. Each monomial of $f$ has an exponent of $Y$ at least $1$, so $Y$ divides $f$, and indeed $f = Y(X + Y)$. The monomial $Y^2$ has the exponent $0$ in $X$ and the coefficient $1 \ne 0$, so $X$ does not divide $f$.

**Example (Derivative of an inverse).** Let $u = 1 - X - Y$ in $\mathbb{Z}[[X, Y]]$. Its constant coefficient is $1$, so $u$ is a unit, with $u^{-1} = \sum_{n \ge 0} (X + Y)^n = \sum_{a, b} \binom{a + b}{a} X^a Y^b$. The rule for inverses gives $\partial_X (u^{-1}) = -u^{-2} \cdot (-1) = u^{-2}$. Check one coefficient with the coefficient formula: the coefficient of $\partial_X(u^{-1})$ at $(a, b)$ is $(a + 1) \binom{a + b + 1}{a + 1} = (a + b + 1) \binom{a + b}{a}$. The series $u^{-2} = \sum_n (n + 1)(X + Y)^n$ has the coefficient $(a + b + 1) \binom{a + b}{a}$ at $(a, b)$ too.

**Counterexample (Uniqueness in characteristic $p$).** Let $k$ be a field of characteristic $p > 0$, and let $f = X^p$ and $g = 0$ in $k[[X, Y]]$. Then $\partial_X f = p X^{p-1} = 0$, $\partial_Y f = 0$, and $f_0 = 0 = g_0$, but $f \ne g$. The proof of uniqueness fails at the exponent $m = (p, 0)$, where it must cancel the factor $m_X = p$, which is $0$ in $k$.

**Example (Expansion).** In $\mathbb{Z}[[X, Y]]$, the expansion by $2$ of $u^{-1} = (1 - X - Y)^{-1}$ is $(1 - X^2 - Y^2)^{-1}$, since the expansion is a ring homomorphism and sends $u$ to $1 - X^2 - Y^2$. Its coefficient at $(2a, 2b)$ is $\binom{a + b}{a}$, and its coefficient at an exponent with an odd entry is $0$.

### The library around it

The statements of this section are in Mathlib as follows.

- `MvPowerSeries.monomial`: for `d : σ →₀ ℕ`, the linear map `R →ₗ[R] MvPowerSeries σ R` of the monomials, with `MvPowerSeries.coeff_monomial` and `MvPowerSeries.monomial_mul_monomial`.
- `MvPowerSeries.C`: the ring homomorphism `R →+* MvPowerSeries σ R`, with `MvPowerSeries.coeff_C` and `MvPowerSeries.C_injective`.
- `MvPolynomial.toMvPowerSeries`: the coercion `MvPolynomial σ R → MvPowerSeries σ R`, with `MvPolynomial.coeff_coe`, `MvPolynomial.coe_mul`, `MvPolynomial.coe_X` and `MvPolynomial.coe_injective`.
- `MvPowerSeries.map`: for `f : R →+* S`, the ring homomorphism `MvPowerSeries σ R →+* MvPowerSeries σ S`, with `MvPowerSeries.coeff_map`, `MvPowerSeries.map_C` and `MvPowerSeries.map_X`.
- `MvPowerSeries.coeff_prod`: the coefficient of `∏ j ∈ s, f j` at `d` as a sum over `s.finsuppAntidiag d`, with `Finset.finsuppAntidiag` for the families with sum `d`.
- `MvPowerSeries.coeff_pow`: the case of a power, with the families over `Finset.range n`.
- `MvPowerSeries.coeff_eq_zero_of_constantCoeff_nilpotent`: from `constantCoeff f ^ m = 0` and `m + Finsupp.degree d ≤ n`, the coefficient of `f ^ n` at `d` is `0`.
- `MvPowerSeries.X_pow_dvd_iff`: `X s ^ n ∣ φ` if and only if `coeff m φ = 0` for each `m` with `m s < n`.
- `MvPowerSeries.X_dvd_iff`: `X s ∣ φ` if and only if `coeff m φ = 0` for each `m` with `m s = 0`.
- `MvPowerSeries.coeff_pderiv`: the coefficient of `pderiv i f` at `n` is `coeff (n + single i 1) f * (n i + 1)`.
- `MvPowerSeries.pderiv_coe`: `pderiv i` of the coercion of a polynomial is the coercion of `MvPolynomial.pderiv i` of it.
- `MvPowerSeries.trunc_pderiv`: `MvPowerSeries.trunc` at `n` of `pderiv i f` is `MvPolynomial.pderiv i` of the truncation at `n + single i 1`, with `MvPowerSeries.coeff_trunc` for the truncation.
- `MvPowerSeries.pderiv_pow`: `pderiv i (g ^ n) = n * g ^ (n - 1) * pderiv i g`.
- `MvPowerSeries.pderiv_inv`: for a unit `f`, the derivative of the inverse is `-f⁻¹ ^ 2 * pderiv i f`. The form for `Invertible` is `MvPowerSeries.pderiv_invOf`.
- `MvPowerSeries.pderiv_inv'`: the same formula over a field, with `MvPowerSeries.inv_eq_zero` for the case of the constant coefficient $0$.
- `MvPowerSeries.pderiv.ext`: two series with the same partial derivatives and the same constant coefficient are equal, under `HasUniqueDiv R`.

The partial derivative `MvPowerSeries.pderiv i` is a `Derivation`, so the general lemmas on derivations apply to it, such as `Derivation.leibniz` and `Derivation.leibniz_pow`. The values on the variables are `MvPowerSeries.pderiv_X_self` and `MvPowerSeries.pderiv_X_of_ne`. For the expansion, `MvPowerSeries.expand_X` and `MvPowerSeries.expand_monomial` give the values on the basic series, `MvPowerSeries.order_expand` multiplies the order by $p$, and `MvPowerSeries.expand_eq_expand` compares with `MvPolynomial.expand`.

### Exercises

1. (A) Compute the coefficient of $X^2 Y^2$ in $(1 + X + Y)^4$ in $\mathbb{Z}[[X, Y]]$ with the formula for the coefficients of a power, and check the result with the multinomial theorem.
2. (A) Show that $X$ divides $f$ and $Y$ divides $f$ in $R[[X, Y]]$ if and only if $XY$ divides $f$.
3. (B) Let $f \in R[[\sigma]]$ have a nilpotent constant coefficient. Show that $1 + f$ is a unit, with the help of the proposition on powers with a nilpotent constant coefficient, and give the inverse as a series whose coefficients are finite sums.
4. (B) Prove the quotient rule $\partial_i(f g^{-1}) = (g \partial_i f - f \partial_i g) g^{-2}$ for a unit $g$ of $R[[\sigma]]$.
5. (B) Let $p$ be a prime and $k$ a field of characteristic $p$. Find all $f \in k[[X, Y]]$ with $\partial_X f = 0$ and $\partial_Y f = 0$.
6. (B) Show that the expansion by $p$ is injective, and that its image is the set of series whose coefficients are $0$ at each exponent with an entry that $p$ does not divide.

### Notes and history

Formal partial derivatives are the algebraic form of the derivatives of calculus. They need no limits: the coefficient formula defines them over each commutative ring. A standard reference for formal power series in several variables is Bourbaki, Algebra, Chapter IV. The counterexample in characteristic $p$ shows why the uniqueness of a series with given derivatives needs a hypothesis on the coefficients.

### Reference

<?reference?>
