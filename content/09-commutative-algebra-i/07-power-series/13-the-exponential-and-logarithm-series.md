---
title: The exponential and logarithm series
kind: theory
modules:
  - Mathlib.RingTheory.PowerSeries.Exp
  - Mathlib.RingTheory.PowerSeries.Log
explains:
  E3: [PowerSeries.exp, PowerSeries.log, PowerSeries.subst_exp_log]
  E2: [PowerSeries.coeff_exp, PowerSeries.constantCoeff_exp, PowerSeries.map_exp, PowerSeries.derivative_exp, PowerSeries.exp_unique_of_derivative_eq_self, PowerSeries.isUnit_exp, PowerSeries.order_exp, PowerSeries.exp_mul_exp_neg_eq_one, PowerSeries.exp_pow_eq_rescale_exp, PowerSeries.exp_pow_sum, PowerSeries.coeff_log, PowerSeries.constantCoeff_log, PowerSeries.map_log, PowerSeries.coeff_one_log, PowerSeries.order_log, PowerSeries.derivative_log, PowerSeries.derivative_log_mul_one_add_X, PowerSeries.subst_log_exp_sub_one, PowerSeries.logOf_exp, PowerSeries.HasSubst.log]
  E1: auto
lower:
  PowerSeries.coeff_exp: "the coefficient formula that defines PowerSeries.exp"
  PowerSeries.constantCoeff_exp: "the case n = 0 of PowerSeries.coeff_exp"
  PowerSeries.map_exp: "the compatibility of PowerSeries.exp with a change of rings, a consequence of PowerSeries.coeff_exp"
  PowerSeries.derivative_exp: "the differential equation of PowerSeries.exp, a step of the proof of PowerSeries.subst_exp_log"
  PowerSeries.exp_unique_of_derivative_eq_self: "the characterization of PowerSeries.exp by its differential equation, the converse of PowerSeries.derivative_exp"
  PowerSeries.isUnit_exp: "a special case of PowerSeries.isUnit_iff_constantCoeff, since the constant coefficient of PowerSeries.exp is 1"
  PowerSeries.order_exp: "a consequence of PowerSeries.constantCoeff_exp: the constant coefficient 1 is not 0"
  PowerSeries.exp_mul_exp_neg_eq_one: "the special case a = 1 and b = -1 of PowerSeries.exp_mul_exp_eq_exp_add"
  PowerSeries.exp_pow_eq_rescale_exp: "a consequence of PowerSeries.exp_mul_exp_eq_exp_add by induction on the exponent"
  PowerSeries.exp_pow_sum: "the coefficientwise form of PowerSeries.exp_pow_eq_rescale_exp summed over k less than n, the generating function of sums of powers"
  PowerSeries.coeff_log: "the coefficient formula that defines PowerSeries.log"
  PowerSeries.constantCoeff_log: "the case n = 0 of PowerSeries.coeff_log"
  PowerSeries.map_log: "the compatibility of PowerSeries.log with a change of rings, a consequence of PowerSeries.coeff_log"
  PowerSeries.coeff_one_log: "the case n = 1 of PowerSeries.coeff_log"
  PowerSeries.order_log: "a consequence of PowerSeries.constantCoeff_log and PowerSeries.coeff_one_log"
  PowerSeries.derivative_log: "the derivative of PowerSeries.log, the geometric series in -X, a step of the proof of PowerSeries.subst_exp_log"
  PowerSeries.derivative_log_mul_one_add_X: "the form of PowerSeries.derivative_log as the equation of the inverse of 1 + X, the form that the proof of PowerSeries.subst_exp_log uses"
  PowerSeries.subst_log_exp_sub_one: "the other half of PowerSeries.subst_exp_log, with the same proof by derivatives"
  PowerSeries.logOf_exp: "the form of PowerSeries.subst_log_exp_sub_one with PowerSeries.logOf"
  PowerSeries.HasSubst.log: "the hypothesis that allows the substitution of PowerSeries.log, a special case of PowerSeries.HasSubst.of_constantCoeff_zero"
families: []
requires: [V06.C05, V09.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The exponential and logarithm series

### Overview

In analysis the exponential function and the logarithm are inverse to each other, and $e^x$ is the unique solution of $y' = y$ with $y(0) = 1$. The same facts hold for formal power series, with no convergence at all. The exponential series is $e^X = \sum_n X^n / n!$, and the logarithm series is $\log(1 + X) = \sum_{n \geq 1} (-1)^{n+1} X^n / n$. Both need the inverses of the integers, so the ring $A$ of coefficients is a $\mathbb{Q}$-algebra.

This section proves the main identity between the two series:
$$e^{\log(1 + X)} = 1 + X.$$
The proof uses the formal derivative of Section 7 and the substitution of Section 6, and it is the same as the proof in calculus. The series $F = e^{\log(1+X)}$ satisfies the differential equation $(1 + X) F' = F$, and the uniqueness of the solution of such an equation gives $F = 1 + X$. The other identity, $\log(e^X) = X$, has a proof of the same kind.

The results of the section fit together as follows. The coefficient formulas give the first values and the derivatives of the two series. The derivatives give the differential equations $(e^X)' = e^X$ and $(1 + X) \log(1 + X)' = 1$. The uniqueness of a series with a given derivative and constant coefficient, from Section 7, turns these equations into identities. The functional equation $e^{aX} e^{bX} = e^{(a+b)X}$ of Section 8 gives the rules for powers of $e^X$.

### Definitions

Let $A$ be a ring with an algebra structure over $\mathbb{Q}$. Then $1/n!$ and $1/n$ make sense in $A$ for $n \geq 1$.

**Definition (Exponential series).** The exponential series over $A$ is
$$e^X = \exp_A = \sum_{n \geq 0} \frac{1}{n!} X^n \in A[[X]].$$

The series is the formal model of the exponential function. Its first properties come directly from the coefficients. The constant coefficient is $1/0! = 1$. So $e^X$ is a unit of $A[[X]]$ by the theorem on the units of $R[[X]]$ in Section 1, and its order is $0$ when $A \neq 0$. A ring homomorphism $\varphi : A \to A'$ between $\mathbb{Q}$-algebras sends $1/n!$ to $1/n!$, because $\varphi(1/n!) \cdot n! = \varphi(1) = 1$. So $\varphi$ applied to the coefficients sends $\exp_A$ to $\exp_{A'}$.

::: mathlib
`PowerSeries.exp` · `Mathlib.RingTheory.PowerSeries.Exp`

The series `PowerSeries.exp A` for a ring `A` with `[Algebra ℚ A]`, defined as `PowerSeries.mk fun n ↦ algebraMap ℚ A (1 / n !)`. The ring is an explicit argument. The ring need not be commutative for the definition, but the results on derivatives and on products need `CommRing A`.

<?decl PowerSeries.exp?>
:::

**Definition (Logarithm series).** The logarithm series over a commutative $\mathbb{Q}$-algebra $A$ is
$$\log(1 + X) = \sum_{n \geq 1} \frac{(-1)^{n+1}}{n} X^n = X - \frac{X^2}{2} + \frac{X^3}{3} - \cdots \in A[[X]].$$

The series is the formal model of the function $x \mapsto \log(1 + x)$ near $0$. Its constant coefficient is $0$ and its coefficient of $X$ is $1$, so its order is $1$ when $A \neq 0$. A series with constant coefficient $0$ can be substituted into every series (Section 6). So for a series $f$ with constant coefficient $1$, the series $\log f$ is defined as the substitution of $f - 1$ into $\log(1 + X)$. As for the exponential, a ring homomorphism of $\mathbb{Q}$-algebras sends the logarithm series over $A$ to the logarithm series over $A'$.

::: mathlib
`PowerSeries.log` · `Mathlib.RingTheory.PowerSeries.Log`

The series `PowerSeries.log A` for a commutative ring `A` with `[Algebra ℚ A]`. It is the series of $\log(1 + X)$, not of $\log X$: its coefficient of index $n$ is `if n = 0 then 0 else algebraMap ℚ A ((-1) ^ (n + 1) / n)`. The logarithm of a series `f` is `PowerSeries.logOf f`, the substitution of `f - 1` into `PowerSeries.log A`.

<?decl PowerSeries.log?>
:::

### Theorems and proofs

The first results are the coefficient formulas and their direct consequences.

**Proposition.** Let $A$ be a $\mathbb{Q}$-algebra. The coefficient of $X^n$ in $e^X$ is $1/n!$. So the constant coefficient of $e^X$ is $1$, $e^X$ is a unit, its order is $0$ when $A \neq 0$, and a ring homomorphism $\varphi : A \to A'$ of $\mathbb{Q}$-algebras maps $\exp_A$ to $\exp_{A'}$.

*Proof.* The first claim is the definition. The other claims are the first properties after the definition. $\square$

**Proposition.** Let $A$ be a commutative $\mathbb{Q}$-algebra. The coefficient of $X^n$ in $\log(1 + X)$ is $0$ for $n = 0$ and $(-1)^{n+1}/n$ for $n \geq 1$. So its constant coefficient is $0$, its coefficient of $X$ is $1$, its order is $1$ when $A \neq 0$, it can be substituted into every series, and a ring homomorphism of $\mathbb{Q}$-algebras maps it to the logarithm series of the target.

*Proof.* The first claim is the definition. For $n = 1$ the coefficient is $(-1)^2 / 1 = 1$. The order is $1$ because the coefficient of $X^0$ is $0$ and the coefficient of $X^1$ is $1 \neq 0$. A series with constant coefficient $0$ can be substituted by Section 6. The claim on homomorphisms holds because $\varphi$ fixes the rational numbers $(-1)^{n+1}/n$. $\square$

**Proposition (Derivatives).** Let $A$ be a commutative $\mathbb{Q}$-algebra. Then $(e^X)' = e^X$, and
$$\log(1 + X)' = \sum_{n \geq 0} (-1)^n X^n, \qquad (1 + X) \cdot \log(1 + X)' = 1.$$

*Proof.* By the coefficient formula of the derivative in Section 7, the coefficient of $X^n$ in $(e^X)'$ is $(n + 1) \cdot \frac{1}{(n+1)!} = \frac{1}{n!}$. The coefficient of $X^n$ in $\log(1 + X)'$ is $(n + 1) \cdot \frac{(-1)^{n+2}}{n+1} = (-1)^n$. Finally $(1 + X) \sum_n (-1)^n X^n$ has the coefficient $1$ at $X^0$ and $(-1)^n + (-1)^{n-1} = 0$ at $X^n$ for $n \geq 1$. $\square$

**Proposition (Uniqueness of the exponential).** Let $A$ be a commutative $\mathbb{Q}$-algebra and let $f \in A[[X]]$ satisfy $f' = f$ and $f(0) = 1$. Then $f = e^X$. The same holds over a commutative ring in which $n a = n b$ implies $a = b$ for $n \neq 0$, when $e^X$ exists.

*Proof.* Write $f = \sum a_n X^n$. The equation $f' = f$ says $(n + 1) a_{n+1} = a_n$ for each $n$. Show $a_n = 1/n!$ by induction. For $n = 0$ this is $f(0) = 1$. If $a_n = 1/n!$, then $(n + 1) a_{n+1} = 1/n! = (n + 1) \cdot \frac{1}{(n+1)!}$, and the cancellation of $n + 1$ gives $a_{n+1} = 1/(n+1)!$. $\square$

The main theorem of the section uses one more fact. A $\mathbb{Q}$-algebra $A$ has the cancellation property of the last proposition: if $n a = n b$ with $n \neq 0$, then $a = \frac{1}{n} (n a) = \frac{1}{n} (n b) = b$. So the uniqueness result of Section 7 applies: two series over $A$ with the same derivative and the same constant coefficient are equal.

**Theorem (The exponential of the logarithm).** Let $A$ be a commutative $\mathbb{Q}$-algebra. Then
$$e^{\log(1 + X)} = 1 + X$$
in $A[[X]]$, where the left side is the substitution of $\log(1 + X)$ into $e^X$.

::: mathlib
`PowerSeries.subst_exp_log` · `Mathlib.RingTheory.PowerSeries.Log`

The statement `PowerSeries.subst (PowerSeries.log A) (PowerSeries.exp A) = 1 + PowerSeries.X` for a commutative ring `A` with `[Algebra ℚ A]`. Note the order of the arguments: `PowerSeries.subst a f` substitutes `a` into `f`. The substitution is allowed by `PowerSeries.HasSubst.log`.

<?decl PowerSeries.subst_exp_log?>
:::

The idea of the proof: $F = e^{\log(1+X)}$ satisfies the differential equation $(1 + X) F' = F$, which also $1 + X$ satisfies. The quotient $F / (1 + X)$ then has derivative $0$, so it is the constant $F(0) = 1$.

*Proof.* Write $L = \log(1 + X)$, $E = e^X$ and $F = E(L)$, the substitution of $L$ into $E$. The constant coefficient of $L$ is $0$, so the substitution is defined, and the constant coefficient of $F$ is the constant coefficient of $E$, which is $1$.

Step 1: the differential equation. By the chain rule of Section 7 and the equation $E' = E$,
$$F' = E'(L) \cdot L' = E(L) \cdot L' = F \cdot L'.$$
Multiply by $1 + X$ and use $(1 + X) L' = 1$ from the proposition on derivatives:
$$(1 + X) F' = F \cdot (1 + X) L' = F.$$

Step 2: the quotient. The series $1 + X$ has constant coefficient $1$, so it is a unit with inverse $u = (1 + X)^{-1}$. The rule for the derivative of an inverse in Section 7 gives $u' = -u^2 \cdot (1 + X)' = -u^2$. Let $G = F u$. By the Leibniz rule and Step 1,
$$G' = F' u + F u' = F' u - F u^2 = u^2 \bigl( (1 + X) F' - F \bigr) = 0.$$
Here the third equality uses $u = u^2 (1 + X)$.

Step 3: the conclusion. The series $G$ and $1$ have the same derivative $0$ and the same constant coefficient $F(0) \cdot u(0) = 1 \cdot 1 = 1$. By the uniqueness result of Section 7, which applies over the $\mathbb{Q}$-algebra $A$, $G = 1$. So $F = G (1 + X) = 1 + X$. $\square$

The hypothesis that $A$ is a $\mathbb{Q}$-algebra is needed twice: for the coefficients $1/n!$ and $1/n$ of the two series, and for the uniqueness in Step 3.

**Proposition (The logarithm of the exponential).** Let $A$ be a commutative $\mathbb{Q}$-algebra. The substitution of $e^X - 1$ into $\log(1 + X)$ is $X$. Equivalently, $\log(e^X) = X$.

*Proof.* Write $P = e^X - 1$ and $M = L(P)$. The constant coefficient of $P$ is $0$, so the substitution is defined and $M(0) = 0$. Substitute $P$ into the equation $(1 + X) L' = 1$. The substitution is a ring homomorphism, so $(1 + P) \cdot L'(P) = 1$, that is, $e^X \cdot L'(P) = 1$. The chain rule gives
$$M' = L'(P) \cdot P' = L'(P) \cdot e^X = 1.$$
So $M$ and $X$ have the same derivative $1$ and the same constant coefficient $0$, and $M = X$ by the uniqueness result of Section 7. The series $\log(e^X)$ is by definition the substitution of $e^X - 1$ into $\log(1 + X)$, which is $M$. $\square$

**Proposition (Powers of the exponential).** Let $A$ be a commutative $\mathbb{Q}$-algebra. Then $e^X \cdot e^{-X} = 1$, and $(e^X)^k = e^{kX}$ for each $k \in \mathbb{N}$. For each $n \in \mathbb{N}$,
$$\sum_{k=0}^{n-1} (e^X)^k = \sum_{p \geq 0} \Bigl( \sum_{k=0}^{n-1} k^p \Bigr) \frac{X^p}{p!}.$$

*Proof.* The functional equation $e^{aX} e^{bX} = e^{(a+b)X}$ of Section 8 with $a = 1$ and $b = -1$ gives $e^X e^{-X} = e^{0 \cdot X} = 1$. For the powers use induction on $k$: $(e^X)^0 = 1 = e^{0 \cdot X}$, and $(e^X)^{k+1} = e^{kX} e^X = e^{(k+1)X}$ by the functional equation. The coefficient of $X^p$ in $e^{kX}$ is $k^p / p!$. Sum over $k < n$ to get the last formula. $\square$

The last formula is the generating function of the sums of powers $\sum_{k < n} k^p$. It is the starting point of the formula of Faulhaber with the Bernoulli numbers.

### Examples

**Example (The first terms of $e^X$ and $e^{-X}$).** Over $\mathbb{Q}$,
$$e^X = 1 + X + \frac{X^2}{2} + \frac{X^3}{6} + \cdots, \qquad e^{-X} = 1 - X + \frac{X^2}{2} - \frac{X^3}{6} + \cdots.$$
In the product the coefficient of $X$ is $1 - 1 = 0$, the coefficient of $X^2$ is $\frac12 - 1 + \frac12 = 0$, and the coefficient of $X^3$ is $-\frac16 + \frac12 - \frac12 + \frac16 = 0$. This agrees with $e^X e^{-X} = 1$.

**Counterexample (No exponential in characteristic $p$).** Let $p$ be a prime. There is no $f \in \mathbb{F}_p[[X]]$ with $f' = f$ and $f(0) = 1$. Suppose $f = \sum a_n X^n$ is one. The equation $(n + 1) a_{n+1} = a_n$ gives $a_n = 1/n!$ for $n < p$, so $a_{p-1} = 1/(p-1)! \neq 0$. But for $n = p - 1$ the equation reads $p \, a_p = a_{p-1}$, and $p = 0$ in $\mathbb{F}_p$. So $a_{p-1} = 0$, a contradiction. This is why the exponential needs a $\mathbb{Q}$-algebra.

**Example (The logarithm of $1 - X$).** Replace $X$ by $-X$ in $\log(1 + X)$. The coefficient of $X^n$ becomes $(-1)^n (-1)^{n+1}/n = -1/n$, so
$$\log(1 - X) = -\sum_{n \geq 1} \frac{X^n}{n}.$$
Its derivative is $-\sum_{n \geq 0} X^n = -(1 - X)^{-1}$, which is the formal version of $\frac{d}{dx} \log(1 - x) = -1/(1 - x)$.

**Example (A check of the main theorem).** Let $L = X - \frac{X^2}{2} + \frac{X^3}{3} + \cdots$. Up to the terms of degree $3$, $L^2 = X^2 - X^3$ and $L^3 = X^3$. So
$$e^L = 1 + L + \frac{L^2}{2} + \frac{L^3}{6} = 1 + X + \Bigl( -\frac12 + \frac12 \Bigr) X^2 + \Bigl( \frac13 - \frac12 + \frac16 \Bigr) X^3 + \cdots = 1 + X + 0 \cdot X^2 + 0 \cdot X^3 + \cdots.$$
The terms $L^k / k!$ with $k \geq 4$ start in degree $4$, so they do not change these coefficients. The theorem says that all the higher coefficients vanish too.

**Example (Sums of powers).** Take $n = 4$ in the formula for the powers of the exponential. The series $1 + e^X + e^{2X} + e^{3X}$ has the constant coefficient $4$, the coefficient $(0 + 1 + 2 + 3)/1! = 6$ at $X$, and the coefficient $(0 + 1 + 4 + 9)/2! = 7$ at $X^2$. A direct check: the coefficient of $X^2$ in $e^{kX}$ is $k^2/2$, and $\frac{0 + 1 + 4 + 9}{2} = 7$.

### The library around it

The two modules `Mathlib.RingTheory.PowerSeries.Exp` and `Mathlib.RingTheory.PowerSeries.Log` contain the statements of this section. Section 8 of this chapter gives the functional equation `PowerSeries.exp_mul_exp_eq_exp_add` and the other classical series. The statements:

- `PowerSeries.coeff_exp`: `coeff n (exp A) = algebraMap ℚ A (1 / n !)`.
- `PowerSeries.constantCoeff_exp`: `constantCoeff (exp A) = 1`.
- `PowerSeries.map_exp`: `map f (exp A) = exp A'` for a ring homomorphism `f : A →+* A'`.
- `PowerSeries.isUnit_exp`: `IsUnit (exp A)`.
- `PowerSeries.order_exp`: `(exp A).order = 0` when `A` is nontrivial.
- `PowerSeries.derivative_exp`: the derivative of `exp A` is `exp A`.
- `PowerSeries.exp_unique_of_derivative_eq_self`: with `HasUniqueDiv A`, a series with `derivative f = f` and constant coefficient `1` is `exp A`.
- `PowerSeries.exp_mul_exp_neg_eq_one`: `exp A * evalNegHom (exp A) = 1`, where `PowerSeries.evalNegHom` replaces `X` by `-X`.
- `PowerSeries.exp_pow_eq_rescale_exp`: `exp A ^ k = rescale (k : A) (exp A)`.
- `PowerSeries.exp_pow_sum`: the sum of `exp A ^ k` over `k < n` is `mk fun p ↦ ∑ k ∈ range n, k ^ p * algebraMap ℚ A (p !)⁻¹`.
- `PowerSeries.coeff_log`: the coefficient of index `n` of `log A` is `0` for `n = 0` and `algebraMap ℚ A ((-1) ^ (n + 1) / n)` otherwise.
- `PowerSeries.constantCoeff_log`: `constantCoeff (log A) = 0`.
- `PowerSeries.coeff_one_log`: `coeff 1 (log A) = 1`.
- `PowerSeries.order_log`: `(log A).order = 1` when `A` is nontrivial.
- `PowerSeries.map_log`: `map f (log A) = log A'`.
- `PowerSeries.derivative_log`: the derivative of `log A` is `mk fun n ↦ (-1) ^ n`.
- `PowerSeries.derivative_log_mul_one_add_X`: the derivative of `log A` times `1 + X` is `1`.
- `PowerSeries.HasSubst.log`: `HasSubst (log A)`, so `log A` can be substituted.
- `PowerSeries.subst_log_exp_sub_one`: `subst (exp A - 1) (log A) = X`.
- `PowerSeries.logOf_exp`: `(exp A).logOf = X`.

The module `Mathlib.RingTheory.PowerSeries.Log` also gives `PowerSeries.logOf_one_add_X`, which says that the logarithm of $1 + X$ is the series `PowerSeries.log A`, and `PowerSeries.constantCoeff_logOf` for the constant coefficient of a logarithm.

### Exercises

1. (A) Write the coefficients of $X^4$ and $X^5$ in $e^X$ and in $\log(1 + X)$ over $\mathbb{Q}$.
2. (A) Use the formula for the powers of the exponential with $p = 2$ to show that $\sum_{k < n} k^2$ is $2!$ times the coefficient of $X^2$ in $\sum_{k < n} e^{kX}$, and compute it for $n = 4$.
3. (A) Show that the order of $\log(1 + X)^2$ is $2$ over $\mathbb{Q}$, and compute its coefficient of $X^3$.
4. (B) Check the theorem $e^{\log(1 + X)} = 1 + X$ up to the terms of degree $4$ by hand.
5. (B) Prove $(e^X)^2 = e^{2X}$ directly from the coefficients, with the binomial formula $\sum_{i + j = n} \frac{1}{i! \, j!} = \frac{2^n}{n!}$.
6. (B) Let $f, g \in \mathbb{Q}[[X]]$ have constant coefficient $1$. Prove $(\log f)' = f' / f$ with the chain rule, and deduce $\log(f g) = \log f + \log g$ from the uniqueness result of Section 7.
7. (B) Prove that $\log(1 + X)$ has no preimage in $\mathbb{Z}[[X]]$: no series with integer coefficients maps to it under $\mathbb{Z} \to \mathbb{Q}$.
8. (C) Let $f \in \mathbb{Q}[[X]]$ have constant coefficient $0$. Prove that $e^f$ and $\log(1 + f)$ are inverse in the sense $\log(e^f) = f$ and $e^{\log(1 + f)} = 1 + f$, by the substitution of $f$ into the two identities of this section.

### Notes and history

The series of $\log(1 + x)$ is often called the Mercator series. Both series are in every textbook of calculus. The formal proofs by differential equations in this section follow the proofs of calculus: the role of the mean value theorem is taken by the uniqueness of a formal series with a given derivative and constant coefficient, which needs the division by integers.

### Reference

<?reference?>
