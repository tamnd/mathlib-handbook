---
title: The quadratic formula and the sign of the discriminant
kind: theory
modules:
  - Mathlib.Algebra.QuadraticDiscriminant
explains:
  E3: [quadratic_eq_zero_iff]
  E2: [quadratic_ne_zero_of_discrim_ne_sq, discrim_le_zero_of_nonpos, discrim_lt_zero, discrim_lt_zero_of_neg]
  E1: auto
lower:
  quadratic_ne_zero_of_discrim_ne_sq: "the contrapositive of discrim_eq_sq_of_quadratic_eq_zero, the completed square behind quadratic_eq_zero_iff"
  discrim_le_zero_of_nonpos: "the form of discrim_le_zero for a polynomial with values at most 0, proved by a change of sign with discrim_neg"
  discrim_lt_zero: "the strict form of discrim_le_zero for a polynomial with positive values, proved with quadratic_eq_zero_iff_of_discrim_eq_zero"
  discrim_lt_zero_of_neg: "the form of discrim_lt_zero for a polynomial with negative values, proved by a change of sign with discrim_neg"
families: []
requires: [V06.C01, V06.C03, V06.C07]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The quadratic formula and the sign of the discriminant

### Overview

A quadratic polynomial $a x^2 + b x + c$ with $a \neq 0$ has a root in a field exactly when its discriminant $b^2 - 4ac$ is a square. The quadratic formula then gives the two roots. This section proves the formula in each field in which $2 \neq 0$, and it proves the results about the sign of the discriminant in an ordered field. Section 4 lists these results in the library of quadratic algebras. Here they get full proofs.

All the results come from one identity, the completed square:
$$4a\,(a x^2 + b x + c) = (2ax + b)^2 - (b^2 - 4ac).$$
The identity holds in each commutative ring. It gives three kinds of results. In a ring, a root makes the discriminant a square. In a field with $2 \neq 0$, a square root of the discriminant gives the roots. In an ordered field, the sign of the values of the polynomial controls the sign of the discriminant. The last kind of result is the step that proves the inequality of Cauchy and Schwarz.

The section needs fields from Chapter 3 and ordered fields from Chapter 7. It does not use the polynomial ring of Chapter 5. Mathlib writes the polynomial as the expression `a * (x * x) + b * x + c` in the variable `x`, and the results are statements about the values at each `x`.

### Definitions

**Definition (Discriminant).** Let $R$ be a ring and $a, b, c \in R$. The discriminant of the quadratic expression $a x^2 + b x + c$ is
$$\Delta(a, b, c) = b^2 - 4ac.$$

The discriminant is a polynomial in the three coefficients. It does not change when all three coefficients change sign: $\Delta(-a, -b, -c) = (-b)^2 - 4(-a)(-c) = b^2 - 4ac$. So a result about polynomials with nonnegative values gives a result about polynomials with nonpositive values.

::: mathlib
`discrim` · `Mathlib.Algebra.QuadraticDiscriminant`

The definition `discrim a b c` is `b ^ 2 - 4 * a * c` in a ring `R`. The lemma `discrim_neg` states the invariance under the change of sign of the three coefficients.

<?decl discrim?>
:::

Note the sign convention. The quadratic algebra `QuadraticAlgebra R a b` of Section 4 has the relation $\omega^2 = a + b\omega$, which is a root of $X^2 - bX - a$. Its discriminant $b^2 + 4a$ is $\Delta(1, -b, -a)$, not $\Delta(a, b, \cdot)$.

### Theorems and proofs

**Lemma (Completed square).** Let $R$ be a commutative ring, $a, b, c \in R$, and let $x \in R$ be a root: $a x^2 + b x + c = 0$. Then $\Delta(a, b, c) = (2ax + b)^2$.

*Proof.* Expand: $(2ax + b)^2 = 4a^2x^2 + 4abx + b^2$. Subtract $4a(a x^2 + b x + c) = 4a^2x^2 + 4abx + 4ac$. The difference is $b^2 - 4ac$. So $(2ax + b)^2 - \Delta(a, b, c) = 4a(a x^2 + b x + c) = 0$. $\square$

::: mathlib
`discrim_eq_sq_of_quadratic_eq_zero` · `Mathlib.Algebra.QuadraticDiscriminant`

The statement in a commutative ring, with the root as a hypothesis. The lemma `quadratic_eq_zero_iff_discrim_eq_sq` gives the converse when $a \neq 0$, $2 \neq 0$ and $R$ has no zero divisors.

<?decl discrim_eq_sq_of_quadratic_eq_zero?>
:::

**Corollary.** Let $R$ be a commutative ring and $a, b, c \in R$. If $\Delta(a, b, c)$ is not a square in $R$, then $a x^2 + b x + c \neq 0$ for each $x \in R$.

*Proof.* A root $x$ gives $\Delta(a, b, c) = (2ax + b)^2$ by the lemma, and this is a square. $\square$

::: mathlib
`quadratic_ne_zero_of_discrim_ne_sq` · `Mathlib.Algebra.QuadraticDiscriminant`

The hypothesis is `∀ s, discrim a b c ≠ s ^ 2`, and the conclusion holds for each `x`. The ring is commutative, with no other hypothesis.

<?decl quadratic_ne_zero_of_discrim_ne_sq?>
:::

**Theorem (Quadratic formula).** Let $K$ be a field with $2 \neq 0$, and let $a, b, c \in K$ with $a \neq 0$. Let $s \in K$ with $s^2 = \Delta(a, b, c)$. Then for each $x \in K$,
$$a x^2 + b x + c = 0 \iff x = \frac{-b + s}{2a} \ \text{or}\ x = \frac{-b - s}{2a}.$$

::: mathlib
`quadratic_eq_zero_iff` · `Mathlib.Algebra.QuadraticDiscriminant`

The hypotheses are `a ≠ 0` and `discrim a b c = s * s`, and the characteristic condition $2 \neq 0$ is a class on the field. The square root $s$ is an argument: the theorem does not choose it. The polynomial is the expression `a * (x * x) + b * x + c`.

<?decl quadratic_eq_zero_iff?>
:::

*Proof.* Since $2 \neq 0$ and $a \neq 0$ in a field, $4a = 2 \cdot 2 \cdot a \neq 0$ and $2a \neq 0$. The identity of the completed square gives
$$4a\,(a x^2 + b x + c) = (2ax + b)^2 - s^2 = (2ax + b - s)(2ax + b + s).$$
Since $4a \neq 0$, the left side is $0$ exactly when $a x^2 + b x + c = 0$. A field has no zero divisors, so the right side is $0$ exactly when $2ax + b - s = 0$ or $2ax + b + s = 0$. Divide by $2a$. The first equation is $x = (-b + s)/(2a)$, and the second is $x = (-b - s)/(2a)$. $\square$

The two roots are equal exactly when $s = -s$, that is $2s = 0$, that is $s = 0$. So the polynomial has one root exactly when its discriminant is $0$. This is `discrim_eq_zero_iff`, and `quadratic_eq_zero_iff_of_discrim_eq_zero` gives the single root $-b/(2a)$. When the discriminant is a square, a root exists, by `exists_quadratic_eq_zero`.

The results on the sign of the discriminant work in an ordered field $K$. The first one is in Section 4 as `discrim_le_zero`: if $a x^2 + b x + c \ge 0$ for each $x \in K$, then $\Delta(a, b, c) \le 0$. Section 4 gives its proof by the value at $x = -b/(2a)$. The other three follow from it.

**Proposition.** Let $K$ be an ordered field and $a, b, c \in K$. If $a x^2 + b x + c \le 0$ for each $x \in K$, then $\Delta(a, b, c) \le 0$.

*Proof.* The polynomial $-a x^2 - b x - c$ is nonnegative at each $x$. So $\Delta(-a, -b, -c) \le 0$ by `discrim_le_zero`. The discriminant does not change under the change of sign, so $\Delta(a, b, c) \le 0$. $\square$

::: mathlib
`discrim_le_zero_of_nonpos` · `Mathlib.Algebra.QuadraticDiscriminant`

The field carries `[LinearOrder K] [IsStrictOrderedRing K]`. The hypothesis is `∀ x, a * (x * x) + b * x + c ≤ 0`.

<?decl discrim_le_zero_of_nonpos?>
:::

**Proposition.** Let $K$ be an ordered field and $a, b, c \in K$ with $a \neq 0$. If $a x^2 + b x + c > 0$ for each $x \in K$, then $\Delta(a, b, c) < 0$.

*Proof.* The values are nonnegative, so $\Delta(a, b, c) \le 0$ by `discrim_le_zero`. Assume that $\Delta(a, b, c) = 0$. In an ordered field $2 > 0$, so $2 \neq 0$. The quadratic formula with $s = 0$ then gives the root $x = -b/(2a)$. The value at this root is $0$, not positive. This is a contradiction, so $\Delta(a, b, c) < 0$. $\square$

::: mathlib
`discrim_lt_zero` · `Mathlib.Algebra.QuadraticDiscriminant`

The hypotheses are `a ≠ 0` and `∀ x, 0 < a * (x * x) + b * x + c`. Without `a ≠ 0` the result fails, by the constant polynomial $1$.

<?decl discrim_lt_zero?>
:::

**Proposition.** Let $K$ be an ordered field and $a, b, c \in K$ with $a \neq 0$. If $a x^2 + b x + c < 0$ for each $x \in K$, then $\Delta(a, b, c) < 0$.

*Proof.* Apply the previous proposition to $-a x^2 - b x - c$, which has positive values and a nonzero leading coefficient $-a$. The discriminant does not change under the change of sign. $\square$

::: mathlib
`discrim_lt_zero_of_neg` · `Mathlib.Algebra.QuadraticDiscriminant`

The form of `discrim_lt_zero` for negative values. The proof in Mathlib applies `discrim_lt_zero` to the negated coefficients and rewrites with `discrim_neg`.

<?decl discrim_lt_zero_of_neg?>
:::

### Examples

**Example (Two rational roots).** Take $x^2 - 5x + 6$ over $\mathbb{Q}$, so $a = 1$, $b = -5$ and $c = 6$. The discriminant is $25 - 24 = 1 = 1^2$. With $s = 1$, the quadratic formula gives the roots $(5 + 1)/2 = 3$ and $(5 - 1)/2 = 2$. Check: $x^2 - 5x + 6 = (x - 2)(x - 3)$. The lemma of the completed square at the root $x = 3$ gives $(2 \cdot 3 - 5)^2 = 1$, which is the discriminant.

**Example (No real root, two roots modulo 7).** Take $x^2 + x + 1$. The discriminant is $1 - 4 = -3$. In $\mathbb{R}$ the number $-3$ is negative, so it is not a square, and the corollary says that the polynomial has no real root. The values are positive: $x^2 + x + 1 = (x + 1/2)^2 + 3/4$. In the field $\mathbb{Z}/7\mathbb{Z}$, the class of $-3$ is $4 = 2^2$, and $2 \neq 0$. The inverse of $2$ is $4$, since $2 \cdot 4 = 8 = 1$. With $s = 2$ the roots are $(-1 + 2) \cdot 4 = 4$ and $(-1 - 2) \cdot 4 = -12 = 2$. Check: $4^2 + 4 + 1 = 21 = 0$ and $2^2 + 2 + 1 = 7 = 0$ in $\mathbb{Z}/7\mathbb{Z}$.

**Counterexample (The field must have $2 \neq 0$).** In $\mathbb{Z}/2\mathbb{Z}$ take $x^2 + x$, with $a = b = 1$ and $c = 0$. The discriminant is $1 = 1^2$, and the polynomial has the two roots $0$ and $1$. The formula $(-b \pm s)/(2a)$ cannot give them, because $2a = 0$ has no inverse. So the theorem needs $2 \neq 0$.

**Example (The inequality of Cauchy and Schwarz).** Let $u, v \in \mathbb{R}^n$, with the dot product $u \cdot v$ and $|u|^2 = u \cdot u$. For each real $t$,
$$0 \le |u + t v|^2 = |v|^2 t^2 + 2 (u \cdot v) t + |u|^2.$$
So the polynomial with $a = |v|^2$, $b = 2 (u \cdot v)$ and $c = |u|^2$ is nonnegative, and `discrim_le_zero` gives $4 (u \cdot v)^2 - 4 |u|^2 |v|^2 \le 0$. This is $(u \cdot v)^2 \le |u|^2 |v|^2$. If $v \neq 0$, equality holds exactly when the discriminant is $0$, that is when the polynomial has a root $t$, and then $u = -t v$. The same argument in an inner product space is `real_inner_mul_inner_self_le`.

### The library around it

The module `Mathlib.Algebra.QuadraticDiscriminant` is short. It works with the expression `a * (x * x) + b * x + c` and not with `Polynomial`. A user with a polynomial `p` of degree $2$ first rewrites its evaluation into this form.

- `discrim`: the discriminant $b^2 - 4ac$ in a ring.
- `discrim_neg`: the discriminant of $-a, -b, -c$ is the discriminant of $a, b, c$.
- `discrim_eq_sq_of_quadratic_eq_zero`: a root $x$ gives $\Delta = (2ax + b)^2$ in a commutative ring.
- `quadratic_eq_zero_iff_discrim_eq_sq`: in a commutative ring with no zero divisors and $2 \neq 0$, and for $a \neq 0$, the element $x$ is a root exactly when $\Delta = (2ax + b)^2$.
- `quadratic_ne_zero_of_discrim_ne_sq`: no root when the discriminant is not a square.
- `quadratic_eq_zero_iff`: the quadratic formula in a field with $2 \neq 0$.
- `exists_quadratic_eq_zero`: a root exists when the discriminant is a square.
- `quadratic_eq_zero_iff_of_discrim_eq_zero` and `discrim_eq_zero_iff`: the case of one root.
- `discrim_le_zero`, `discrim_le_zero_of_nonpos`, `discrim_lt_zero` and `discrim_lt_zero_of_neg`: the sign of the discriminant in an ordered field.

**Common errors of a learner.**

- Forgetting the hypothesis $a \neq 0$. For $a = 0$ the expression is linear, and the quadratic formula divides by $0$.
- Expecting the theorem to choose a square root. The user gives $s$ with $\Delta = s \cdot s$. Over $\mathbb{R}$, take $s = \sqrt{\Delta}$ when $\Delta \ge 0$.
- Writing `x ^ 2` in place of `x * x`. The statements use the product, and a rewrite with `sq` connects the two forms.

### Exercises

1. (A) Use the quadratic formula to find the roots of $2x^2 + 3x - 2$ in $\mathbb{Q}$. Check the result with the lemma of the completed square.
2. (A) Show that $x^2 - 2$ has no root in $\mathbb{Q}$ by the corollary, with the fact that $8$ is not the square of a rational number.
3. (B) Let $K$ be a field with $2 \neq 0$. Show that the two roots $x_1, x_2$ of the quadratic formula satisfy $x_1 + x_2 = -b/a$ and $x_1 x_2 = c/a$.
4. (B) Find all the roots of $x^2 + 3x + 5$ in $\mathbb{Z}/11\mathbb{Z}$ with the quadratic formula. Hint: compute the discriminant and find its square roots by a table of squares.
5. (B) Let $K$ be an ordered field, $a > 0$, and $\Delta(a, b, c) < 0$. Show that $a x^2 + b x + c > 0$ for each $x \in K$. This is the converse of `discrim_lt_zero` for $a > 0$.
6. (B) Prove the inequality $(x_1 y_1 + x_2 y_2 + x_3 y_3)^2 \le (x_1^2 + x_2^2 + x_3^2)(y_1^2 + y_2^2 + y_3^2)$ for real numbers with `discrim_le_zero`, as in the example.
7. (C) Let $R$ be a commutative ring with $2$ invertible. Show that $a x^2 + b x + c$ with $a$ a unit has a root in $R$ if and only if its discriminant is a square in $R$. Then show that $x^2 - 1$ has four roots in $R = \mathbb{Z}/15\mathbb{Z}$, so the two values $(-b \pm s)/(2a)$ for one square root $s$ do not give all the roots.

### Notes and history

The completed square and the formula for the roots of a quadratic equation are among the oldest results of algebra. The method of the completed square gives the formula in each field in which $2$ is invertible. In characteristic $2$ the substitution $x = b y / a$ turns the equation into $y^2 + y = ac/b^2$ for $b \neq 0$, and the theory of Artin and Schreier treats these equations. The inequality of Cauchy and Schwarz through the discriminant is the standard proof in textbooks of linear algebra.

### Reference

<?reference?>
