---
title: Signs of polynomials and the Cauchy index
kind: theory
modules:
  - Mathlib.Analysis.Polynomial.SignRight
  - Mathlib.Analysis.Polynomial.CauchyIndex
explains:
  E2: [Polynomial.signRight_C, Polynomial.signRight_eq_zero_iff, Polynomial.signRight_of_eval_ne_zero, Polynomial.signRight_neg, Polynomial.signRight_of_eval_eq_zero, Polynomial.eventually_sign_eq_signRight, Polynomial.signRight_eq_iff, RatFunc.jump_eq_zero_of_eval_denom_ne_zero, RatFunc.jump_algebraMap, RatFunc.jump_div, RatFunc.jump_add_algebraMap, RatFunc.cauchyIndex_add_algebraMap, RatFunc.cauchyIndex_div_mod, RatFunc.jump_algebraMap_mul, RatFunc.jump_derivative_mul_div]
  E1: auto
lower:
  Polynomial.signRight_C: "the API of the definition Polynomial.signRight: the value on a constant"
  Polynomial.signRight_eq_zero_iff: "the API of the definition Polynomial.signRight: the sign is zero only for the zero polynomial"
  Polynomial.signRight_of_eval_ne_zero: "the API of the definition Polynomial.signRight: the value away from a root"
  Polynomial.signRight_neg: "the API of the definition Polynomial.signRight: the value on the negative"
  Polynomial.signRight_of_eval_eq_zero: "the API of the definition Polynomial.signRight: at a root the sign is the sign of the derivative"
  Polynomial.eventually_sign_eq_signRight: "the link of the algebraic definition Polynomial.signRight with the values of the polynomial to the right of the point"
  Polynomial.signRight_eq_iff: "the characterization form of Polynomial.eventually_sign_eq_signRight"
  RatFunc.jump_eq_zero_of_eval_denom_ne_zero: "a direct consequence of the definition RatFunc.jump: no jump away from the poles"
  RatFunc.jump_algebraMap: "the case of a polynomial of RatFunc.jump_eq_zero_of_eval_denom_ne_zero"
  RatFunc.jump_div: "the computation of RatFunc.jump from any representation as a quotient, a step toward RatFunc.jump_derivative_mul_div"
  RatFunc.jump_add_algebraMap: "the invariance of RatFunc.jump under the addition of a polynomial, a step of the proof of Sturm's theorem"
  RatFunc.cauchyIndex_add_algebraMap: "the sum over the poles of RatFunc.jump_add_algebraMap"
  RatFunc.cauchyIndex_div_mod: "the case of the remainder of a division of RatFunc.cauchyIndex_add_algebraMap"
  RatFunc.jump_algebraMap_mul: "the rule for a factor without a pole at the point, a consequence of RatFunc.jump_div"
  RatFunc.jump_derivative_mul_div: "the jump of p' q / p at a root of p, a consequence of RatFunc.jump_div and a step toward the theorem of Sturm and Tarski"
families: []
requires: [V02, V06, V13, V15.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Signs of polynomials and the Cauchy index

### Overview

Section 1 of this chapter surveys the Mathlib modules on the sign of a polynomial just to the right of a point and on the Cauchy index of a rational function. This section proves their results. They are the first steps of the theorem of Sturm on the number of real roots in an interval.

The sign of a polynomial $p$ just to the right of $x$ is the sign of $p(y)$ for $y > x$ close to $x$. If $p(x) \ne 0$, it is the sign of $p(x)$, by continuity. At a root it needs more care. Mathlib defines it by algebra, from the Taylor expansion of $p$ at $x$, so that the definition makes sense over every ordered commutative ring. A theorem then connects the definition with the values of $p$ over an ordered field.

A rational function $f = q/p$ can tend to $\pm\infty$ at a root $x$ of its denominator. The jump of $f$ at $x$ is $1$ when $f$ goes from $-\infty$ to $+\infty$, $-1$ when it goes from $+\infty$ to $-\infty$, and $0$ otherwise. The Cauchy index of $f$ on $(a, b)$ is the sum of the jumps at the poles in $(a, b)$. The results of this section compute jumps and indices: from any quotient $q/p$, after the addition of a polynomial, after the multiplication by a polynomial, and for the logarithmic derivative $p'/p$. The last computation shows that the index of $p'/p$ on $(a, b)$ is the number of distinct roots of $p$ in $(a, b)$.

### Definitions

In this section $R$ is an ordered commutative ring, such as $\mathbb{Z}$ or $\mathbb{R}$, and $K$ is an ordered field, such as $\mathbb{Q}$ or $\mathbb{R}$. The sign of a number $c$ is $\operatorname{sign} c \in \{-1, 0, 1\}$.

**Definition (Sign to the right).** Let $p \in R[X]$ and $x \in R$. Write the Taylor expansion of $p$ at $x$ as $p(x + h) = c_0 + c_1 h + \dots + c_d h^d$, with $c_i \in R$. If $p = 0$, the sign of $p$ to the right of $x$ is $0$. Otherwise it is $\operatorname{sign} c_k$, where $c_k$ is the first nonzero coefficient.

Over a field of characteristic $0$, $c_i = p^{(i)}(x) / i!$, so $k$ is the multiplicity of $x$ as a root of $p$. In Mathlib this is `Polynomial.signRight x p`, defined as the sign of the trailing coefficient of `Polynomial.taylor x p`. Its values lie in `SignType`.

**Definition (Jump and Cauchy index).** Let $f \in K(X)$ be a rational function. Write $f = q/p$ in lowest terms, with $p$ monic. Let $x \in K$, and let $m$ be the multiplicity of $x$ as a root of $p$. The *jump* of $f$ at $x$ is the sign of $qp$ to the right of $x$ if $m$ is odd, and $0$ if $m$ is even. For $a, b \in K$, the *Cauchy index* of $f$ on $(a, b)$ is the sum of the jumps of $f$ at the roots of $p$ in $(a, b)$.

To see the meaning of the definition, let $m \ge 1$. Near $x$ the function $f$ has the sign of $qp$, because $q/p = qp/p^2$. Since the fraction is in lowest terms, $q(x) \ne 0$, so $|f(y)| \to \infty$ as $y \to x$. For odd $m$ the sign of $p$ changes at $x$ and the sign of $q$ does not, so the sign of $f$ changes. If $f$ is positive to the right of $x$, it goes from $-\infty$ to $+\infty$, and the jump is $1$. For even $m$ the sign of $f$ is the same on the two sides, and the jump is $0$. In Mathlib these are `RatFunc.jump f x` and `RatFunc.cauchyIndex f a b`, with the lowest terms `RatFunc.num f` and `RatFunc.denom f`.

### Theorems and proofs

#### The sign to the right of a point

In this part $p \in R[X]$, $x \in R$, and $c_0, c_1, \dots$ are the coefficients of the Taylor expansion of $p$ at $x$. Section 1 proves that the sign to the right of a product is the product of the signs (`Polynomial.signRight_mul`). The proofs below use this rule.

**Proposition (First values of the sign to the right).**

1. For a constant $c$, the sign of $c$ to the right of $x$ is $\operatorname{sign} c$.
2. The sign of $p$ to the right of $x$ is $0$ if and only if $p = 0$.
3. If $p(x) \ne 0$, the sign of $p$ to the right of $x$ is $\operatorname{sign} p(x)$.
4. The sign of $-p$ to the right of $x$ is the negative of the sign of $p$.

*Proof.* The constant term of the Taylor expansion is $c_0 = p(x)$. For a constant $c$ the expansion is $c$ itself, which gives part 1. For part 2, a nonzero polynomial has a nonzero Taylor expansion, since $p(X) = \sum c_i (X - x)^i$, and so it has a first nonzero coefficient, whose sign is not $0$. For part 3, $c_0 = p(x) \ne 0$ is the first nonzero coefficient. For part 4, the expansion of $-p$ has the coefficients $-c_i$. $\square$

::: mathlib
`Polynomial.signRight_of_eval_ne_zero` · `Mathlib.Analysis.Polynomial.SignRight`

Part 3, as `eval x p ≠ 0 → signRight x p = SignType.sign (eval x p)`. Parts 1, 2 and 4 are `Polynomial.signRight_C`, `Polynomial.signRight_eq_zero_iff` and `Polynomial.signRight_neg`. Parts 1 to 3 hold over any linearly ordered commutative ring.

<?decl Polynomial.signRight_of_eval_ne_zero?>
:::

**Proposition (The sign at a root).** Let $R$ be strictly ordered. If $p(x) = 0$, then the sign of $p$ to the right of $x$ is the sign of $p'$ to the right of $x$.

*Proof.* If $p = 0$, both signs are $0$. Otherwise $c_0 = 0$, and the first nonzero coefficient is $c_k$ with $k \ge 1$. The Taylor expansion commutes with the derivative, so the expansion of $p'$ at $x$ is $\sum_{i \ge 1} i\, c_i\, h^{i - 1}$. Its coefficients $i c_i$ vanish for $1 \le i < k$, and its first nonzero coefficient is $k c_k$: in a strictly ordered ring $k \cdot 1 > 0$, so $k c_k \ne 0$ and $\operatorname{sign}(k c_k) = \operatorname{sign} c_k$. $\square$

::: mathlib
`Polynomial.signRight_of_eval_eq_zero` · `Mathlib.Analysis.Polynomial.SignRight`

`eval x p = 0 → signRight x p = signRight x (derivative p)`. The companion `Polynomial.signRight_derivative_mul` says that the sign of $p' p$ to the right of a root of $p \ne 0$ is $1$: by the proposition and the product rule, it is the square of the sign of $p'$.

<?decl Polynomial.signRight_of_eval_eq_zero?>
:::

**Theorem (The sign to the right and the values).** Let $K$ be an ordered field with the order topology, $p \in K[X]$ and $x \in K$. For all $y > x$ close enough to $x$, $\operatorname{sign} p(y)$ is the sign of $p$ to the right of $x$. Conversely, if $\operatorname{sign} p(y) = s$ for all $y > x$ close to $x$, then $s$ is the sign of $p$ to the right of $x$.

*Proof.* If $p = 0$, both sides are $0$. Otherwise let $c_k$ be the first nonzero coefficient. Then $p(x + h) = h^k g(h)$ with $g(h) = c_k + c_{k+1} h + \dots + c_d h^{d - k}$. The polynomial $g$ is continuous and $g(0) = c_k \ne 0$, so $g(h)$ has the sign of $c_k$ for $h$ close to $0$. For $h > 0$ also $h^k > 0$. So $\operatorname{sign} p(x + h) = \operatorname{sign} c_k$ for small $h > 0$. For the converse, there are points $y > x$ arbitrarily close to $x$, for example $x + \frac{1}{n}$. At such a point both statements hold, so $s = \operatorname{sign} c_k$. $\square$

::: mathlib
`Polynomial.eventually_sign_eq_signRight` · `Mathlib.Analysis.Polynomial.SignRight`

The first claim, as `∀ᶠ y in 𝓝[>] x, SignType.sign (eval y p) = signRight x p`. The filter `𝓝[>] x` is the filter of the points $y > x$ close to $x$ of Volume 13. The two claims together are `Polynomial.signRight_eq_iff`.

<?decl Polynomial.eventually_sign_eq_signRight?>
:::

#### Jumps and Cauchy indices

In this part $K$ is a strictly ordered field, $f \in K(X)$, and $x, a, b \in K$. For a polynomial $r$, write $m_x(r)$ for the multiplicity of $x$ as a root of $r$, with $m_x(0) = 0$. The subtraction $m - n$ of natural numbers is truncated: it is $0$ when $m \le n$.

**Proposition (No jump away from the poles).** If the denominator of $f$ in lowest terms does not vanish at $x$, then the jump of $f$ at $x$ is $0$. In particular a polynomial has no jumps, and its Cauchy index on each interval is $0$.

*Proof.* The multiplicity of $x$ as a root of the denominator is $0$, which is even. A polynomial has the denominator $1$. $\square$

::: mathlib
`RatFunc.jump_eq_zero_of_eval_denom_ne_zero` · `Mathlib.Analysis.Polynomial.CauchyIndex`

`eval x f.denom ≠ 0 → f.jump x = 0`. For a polynomial `p`, embedded with `algebraMap`, this is `RatFunc.jump_algebraMap`, and the index is `RatFunc.cauchyIndex_algebraMap`.

<?decl RatFunc.jump_eq_zero_of_eval_denom_ne_zero?>
:::

**Theorem (The jump of a quotient).** Let $p, q \in K[X]$. The jump of $q/p$ at $x$ is the sign of $pq$ to the right of $x$ if $m_x(p) - m_x(q)$ is odd, and $0$ otherwise.

*Proof.* If $p = 0$, then $q/p = 0$ by the convention of Mathlib, its jump is $0$, and $0 - m_x(q) = 0$ is even. If $q = 0$, the jump is $0$, and the sign of $pq = 0$ is $0$. Otherwise write $q/p = Q/P$ in lowest terms. Then $qP = Qp$. Since $P$ divides $Qp$ and has no common factor with $Q$, $P$ divides $p$, say $p = rP$ with $r \ne 0$. Then $qP = QrP$, so $q = rQ$. The rule for products gives that the sign of $pq = r^2 PQ$ to the right of $x$ is the sign of $PQ$, because the sign of $r^2$ is $(\pm 1)^2 = 1$. For the multiplicities, $m_x(p) = m_x(r) + m_x(P)$ and $m_x(q) = m_x(r) + m_x(Q)$. Since $P$ and $Q$ have no common root, one of $m_x(P)$ and $m_x(Q)$ is $0$. If $m_x(Q) = 0$, then $m_x(p) - m_x(q) = m_x(P)$, and the two sides agree by the definition of the jump. If $m_x(Q) > 0$, then $m_x(P) = 0$, so the jump is $0$, and $m_x(p) - m_x(q) = 0$ is even. $\square$

::: mathlib
`RatFunc.jump_div` · `Mathlib.Analysis.Polynomial.CauchyIndex`

The rational function is `algebraMap K[X] (RatFunc K) q / algebraMap K[X] (RatFunc K) p`, and the condition is `Odd (rootMultiplicity x p - rootMultiplicity x q)` with the truncated subtraction of `ℕ`. It needs no hypothesis `p ≠ 0`, because `rootMultiplicity x 0 = 0` and `q / 0 = 0`.

<?decl RatFunc.jump_div?>
:::

**Corollary (Adding a polynomial).** For $g \in K[X]$, the jump of $f + g$ at each $x$ equals the jump of $f$, and the Cauchy index of $f + g$ on $(a, b)$ equals the Cauchy index of $f$. In particular, the index of $q/p$ equals the index of $r/p$, where $r$ is the remainder of the division of $q$ by $p$.

*Proof.* Write $f = Q/P$ in lowest terms. Then $f + g = (Q + gP)/P$, again in lowest terms, with the same denominator. If $m_x(P)$ is even, both jumps are $0$. If $m_x(P)$ is odd, then $P(x) = 0$, so $(Q + gP)(x) = Q(x) \ne 0$. By the rule for products and part 3 of the first proposition, the sign of $(Q + gP)P$ to the right of $x$ is $\operatorname{sign} Q(x)$ times the sign of $P$, which is the sign of $QP$. The Cauchy indices are sums of equal jumps over the roots of the same denominator. For the remainder, $q = sp + r$ for a polynomial $s$, so $q/p = r/p + s$. $\square$

::: mathlib
`RatFunc.jump_add_algebraMap` · `Mathlib.Analysis.Polynomial.CauchyIndex`

The jump of `f + algebraMap K[X] (RatFunc K) g`. The index form is `RatFunc.cauchyIndex_add_algebraMap`, and the form with the remainder `q % p` is `RatFunc.cauchyIndex_div_mod`.

<?decl RatFunc.jump_add_algebraMap?>
:::

**Corollary (A factor without a pole).** If $g \in K[X]$ and $g(x) \ne 0$, then the jump of $gf$ at $x$ is $\operatorname{sign} g(x)$ times the jump of $f$ at $x$.

*Proof.* Write $f = Q/P$ in lowest terms, so $gf = gQ/P$. Since $g(x) \ne 0$, $m_x(gQ) = m_x(Q)$. The theorem gives the jump of $gf$ from the condition on $m_x(P) - m_x(Q)$, which is the same condition as for $f$, and from the sign of $gQP$ to the right of $x$, which is $\operatorname{sign} g(x)$ times the sign of $QP$. $\square$

::: mathlib
`RatFunc.jump_algebraMap_mul` · `Mathlib.Analysis.Polynomial.CauchyIndex`

`eval x g ≠ 0 → (algebraMap K[X] (RatFunc K) g * f).jump x = sign (eval x g) * f.jump x`, with the sign cast to `ℤ`.

<?decl RatFunc.jump_algebraMap_mul?>
:::

**Theorem (The jump of a logarithmic derivative).** Let $p \ne 0$ with $p(x) = 0$, and let $q \in K[X]$. Then the jump of $p' q / p$ at $x$ is $\operatorname{sign} q(x)$.

*Proof.* Let $m = m_x(p) \ge 1$. In characteristic $0$, $m_x(p') = m - 1$. Apply the theorem on the quotient with the numerator $p' q$ and the denominator $p$. If $q(x) \ne 0$, then $m_x(p'q) = m - 1$, and $m - (m - 1) = 1$ is odd. So the jump is the sign of $p \cdot p' q$ to the right of $x$. By the rule for products this is the sign of $p' p$, which is $1$ by `Polynomial.signRight_derivative_mul`, times $\operatorname{sign} q(x)$, by part 3 of the first proposition. If $q(x) = 0$, then $m_x(p'q) \ge m$, so $m - m_x(p'q) = 0$ is even, and the jump is $0 = \operatorname{sign} q(x)$. $\square$

::: mathlib
`RatFunc.jump_derivative_mul_div` · `Mathlib.Analysis.Polynomial.CauchyIndex`

`p ≠ 0 → eval x p = 0 → ∀ q, (algebraMap K[X] (RatFunc K) (derivative p * q) / algebraMap K[X] (RatFunc K) p).jump x = sign (eval x q)`.

<?decl RatFunc.jump_derivative_mul_div?>
:::

**Corollary (Counting roots).** Let $p \ne 0$. The Cauchy index of $p'/p$ on $(a, b)$ is the number of distinct roots of $p$ in $(a, b)$.

*Proof.* By the theorem with $q = 1$, the jump of $p'/p$ is $1$ at each root of $p$. At a point that is not a root of $p$, the denominator of $p'/p$ in lowest terms, a divisor of $p$ up to a constant, does not vanish, and the jump is $0$. Conversely, each root of $p$ is a root of the denominator, since otherwise its jump would be $0$ by Proposition (No jump away from the poles). So the roots of the denominator in $(a, b)$ are exactly the roots of $p$ in $(a, b)$, and each contributes $1$. $\square$

### Examples

**Example (A sign at a double root).** Let $p = X^3 - X^2$ and $x = 0$. The Taylor expansion at $0$ is $p$ itself, $-h^2 + h^3$, with the first nonzero coefficient $-1$. So the sign of $p$ to the right of $0$ is $-1$. Indeed $p(y) = y^2(y - 1) < 0$ for $0 < y < 1$. The proposition on the sign at a root gives the same value twice: $p' = 3X^2 - 2X$ vanishes at $0$, and $p'' = 6X - 2$ has $p''(0) = -2 < 0$.

**Example (Three jumps).** At $x = 0$, the function $1/X$ has the denominator $X$ with multiplicity $1$, and the sign of $1 \cdot X$ to the right of $0$ is $1$. So its jump is $1$: the function goes from $-\infty$ to $+\infty$. The function $-1/X$ has the jump $-1$. The function $1/X^2$ has multiplicity $2$ and the jump $0$: it tends to $+\infty$ from both sides.

**Example (An index with a division).** Let $f = (X^3 + 1)/(X^2 - 1)$ on $(-2, 2)$. Division gives $X^3 + 1 = X(X^2 - 1) + (X + 1)$, so the index of $f$ is the index of $(X + 1)/(X^2 - 1) = 1/(X - 1)$. Its only pole is $1$, with multiplicity $1$, and the sign of $X - 1$ to the right of $1$ is $1$. So the index is $1$. The pole at $-1$ of the original quotient is not a pole of $f$: the factor $X + 1$ cancels.

**Example (Counting the roots of $X^2 - 2$).** Let $p = X^2 - 2$, so $p'/p = 2X/(X^2 - 2)$. On $(0, 2)$ the only root of $p$ is $\sqrt 2$, and the corollary on counting roots gives the index $1$. Directly: the multiplicity of $\sqrt 2$ is $1$, and $2X(X^2 - 2)$ is positive just to the right of $\sqrt 2$, so the jump is $1$.

### The library around it

The module `Mathlib.Analysis.Polynomial.SignRight` has the definition `Polynomial.signRight` and the rules for products, negatives, constants and derivatives. The module `Mathlib.Analysis.Polynomial.CauchyIndex` has `RatFunc.jump`, `RatFunc.cauchyIndex` and the rules of this section. The lemma `RatFunc.cauchyIndex_eq_sum` computes the index as a sum over the roots of any nonzero multiple of the denominator, which avoids the lowest terms.

- `Polynomial.signRight_C`: part 1 of Proposition (First values of the sign to the right).
- `Polynomial.signRight_eq_zero_iff`: part 2 of the same proposition.
- `Polynomial.signRight_neg`: part 4 of the same proposition.
- `Polynomial.signRight_eq_iff`: Theorem (The sign to the right and the values), both claims.
- `RatFunc.jump_algebraMap`: a polynomial has no jumps.
- `RatFunc.cauchyIndex_add_algebraMap`: the index part of Corollary (Adding a polynomial).
- `RatFunc.cauchyIndex_div_mod`: the form with the remainder `q % p`.

Common errors of a learner:

- Reading `signRight x p` as the sign of `eval x p`. The two agree only when $p(x) \ne 0$.
- Computing a jump from a quotient that is not in lowest terms without the condition on the multiplicities: $X/X^2$ and $1/X$ are the same rational function.

### Exercises

1. (A) Compute the sign to the right of $1$ of $(X - 1)^3 (2 - X)$ and of $-(X - 1)^2$.
2. (A) Compute the jumps of $\frac{1}{X(X - 1)^2}$ at $0$ and at $1$, and its Cauchy index on $(-1, 2)$.
3. (B) Prove that the sign to the right of $x$ of $p$ is $1$ for every $p \ne 0$ with nonnegative coefficients and $x = 0$.
4. (B) Let $p$ have only simple roots. Prove that the jump of $q/p$ at a root $x$ of $p$ with $q(x) \ne 0$ is $\operatorname{sign}\bigl(p'(x) q(x)\bigr)$.
5. (B) Prove that the Cauchy index of $-f$ on $(a, b)$ is the negative of the Cauchy index of $f$.
6. (C) Let $p_0 = p$, $p_1 = p'$, and let $p_{i+1}$ be the negative of the remainder of $p_{i-1}$ by $p_i$, until the remainder is $0$. Use Corollary (Adding a polynomial) and Corollary (Counting roots) to prove the theorem of Sturm for a polynomial $p$ with $p(a) p(b) \ne 0$: the number of distinct roots of $p$ in $(a, b)$ is $V(a) - V(b)$, where $V(t)$ is the number of sign changes in the sequence $p_0(t), p_1(t), \dots$.

### Notes and history

The index of a rational function is due to Cauchy, who used it to count the roots of a polynomial in a region of the plane. The theorem of Sturm counts the real roots of a polynomial in an interval with the sequence of Exercise 6. The theorem of Sturm and Tarski counts the roots of $p$ at which another polynomial $q$ is positive, with the index of $p' q / p$.

### Reference

<?reference?>
