---
title: Legendre's theorem and Hurwitz's theorem
kind: theory
modules:
  - Mathlib.NumberTheory.DiophantineApproximation.Basic
  - Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
  - Mathlib.NumberTheory.DiophantineApproximation.Hurwitz
explains:
  E3: [Real.exists_rat_eq_convergent, Real.infinite_rat_abs_sub_lt_one_div_sqrt_five_mul_den_sq_of_irrational]
  E2: [Real.convergent, Real.exists_convs_eq_rat, Real.Hurwitz.IsFarey, Real.Hurwitz.IsGoodApprox, Real.Hurwitz.isGoodApprox_iff]
  E1: auto
lower:
  Real.convergent: "the recursive definition of the convergents that states Real.exists_rat_eq_convergent; the continued fractions of the library are GenContFract.of"
  Real.exists_convs_eq_rat: "the form of Real.exists_rat_eq_convergent for GenContFract.convs, by Real.convs_eq_convergent"
  Real.Hurwitz.IsFarey: "an auxiliary structure of the proof of Real.infinite_rat_abs_sub_lt_one_div_sqrt_five_mul_den_sq_of_irrational"
  Real.Hurwitz.IsGoodApprox: "the bound of Hurwitz's theorem without division, an auxiliary predicate of its proof"
  Real.Hurwitz.isGoodApprox_iff: "the unfolding lemma of the definition Real.Hurwitz.IsGoodApprox"
families: []
requires: [V02.C04, V06.C08]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Legendre's theorem and Hurwitz's theorem

### Overview

Section 7 of this chapter proved Dirichlet's theorem: each irrational number $\xi$ has infinitely many rational approximations $p/q$ with $|\xi - p/q| < \frac{1}{q^2}$. This section answers two questions about these approximations.

The first question is where the good approximations come from. Legendre's theorem says that a fraction with $|\xi - p/q| < \frac{1}{2q^2}$ is a convergent of the continued fraction of $\xi$. So the convergents contain all the very good approximations, and a search for them needs only the continued fraction. Section 3 of this chapter uses this fact to find the solutions of Pell's equation.

The second question is how large the constant in $\frac{1}{c\,q^2}$ can be. Hurwitz's theorem says that $c = \sqrt 5$ is possible: each irrational $\xi$ has infinitely many $p/q$ with $|\xi - p/q| < \frac{1}{\sqrt 5\, q^2}$. The golden ratio shows that no larger constant works. The proof in Mathlib does not use continued fractions. It uses Farey pairs and mediants, and the irrationality of $\sqrt 5$.

### Definitions

**Definition (Convergents).** For a real number $\xi$ and $n \in \mathbb{N}$, the convergent $c_n(\xi) \in \mathbb{Q}$ is defined by recursion on $n$, for all $\xi$ at once:
$$c_0(\xi) = \lfloor \xi \rfloor, \qquad c_{n+1}(\xi) = \lfloor \xi \rfloor + \frac{1}{c_n\big(1/\{\xi\}\big)},$$
where $\{\xi\} = \xi - \lfloor \xi \rfloor$ is the fractional part, with the convention $1/0 = 0$.

If $\xi = [a_0; a_1, a_2, \dots]$ is the continued fraction of $\xi$, then $1/\{\xi\} = [a_1; a_2, \dots]$, and the recursion gives $c_n(\xi) = [a_0; a_1, \dots, a_n]$, the usual convergents. The convention $1/0 = 0$ makes the definition total: for an integer $\xi$ all the convergents are $\xi$.

**Example.** For $\xi = \sqrt 2$, the fractional part is $\sqrt 2 - 1$ and $1/(\sqrt 2 - 1) = \sqrt 2 + 1$. For $\eta = \sqrt 2 + 1$, $\lfloor \eta \rfloor = 2$ and $1/\{\eta\} = \eta$ again. So $c_0(\eta) = 2$, $c_{n+1}(\eta) = 2 + 1/c_n(\eta)$, which gives $2, \frac52, \frac{12}{5}, \frac{29}{12}$, and $c_{n+1}(\sqrt 2) = 1 + 1/c_n(\eta)$ gives
$$c_0(\sqrt 2), c_1(\sqrt 2), \dots = 1, \tfrac32, \tfrac75, \tfrac{17}{12}, \tfrac{41}{29}, \dots$$

**Definition (Farey pair).** Let $\xi$ be real. Integers $p, q, r, s$ form a *Farey pair* around $\xi$ if $q > 0$, $s > 0$, $qr - ps = 1$ and
$$\frac pq < \xi < \frac rs.$$
The *mediant* of the pair is $\frac{p + r}{q + s}$.

**Definition (Good approximation).** A pair of integers $(x, y)$ is a *good approximation* of $\xi$ if $y > 0$ and $|y\xi - x| \cdot y \cdot \sqrt 5 < 1$. Division by $y^2 \sqrt 5$ shows that this is the bound $|\xi - x/y| < \frac{1}{\sqrt 5\, y^2}$.

**Example.** The integers $\lfloor \xi \rfloor, 1, \lfloor \xi \rfloor + 1, 1$ form a Farey pair around each irrational $\xi$, since $1 \cdot (\lfloor \xi \rfloor + 1) - \lfloor \xi \rfloor \cdot 1 = 1$. For $\xi = \sqrt 2$ this is $\frac11 < \sqrt 2 < \frac21$. The pair $(1, 1)$ is a good approximation of $\sqrt 2$, since $(\sqrt 2 - 1)\sqrt 5 = 0.926\ldots < 1$. The pair $(4, 3)$ is not, since $|3\sqrt 2 - 4| \cdot 3\sqrt 5 = 1.628\ldots$.

### Theorems and proofs

#### Legendre's theorem

The proof is an induction on the denominator. The induction needs a weaker hypothesis than the one of the theorem, with the bound $\frac{1}{v(2v - 1)}$ in place of $\frac{1}{2v^2}$, because this weaker bound is the one that passes from $\xi$ to $1/\{\xi\}$.

**Lemma (Inductive form).** Let $\xi$ be real, and let $u, v$ be coprime integers with $v \ge 1$. Suppose that

1. $|\xi - u/v| < \frac{1}{v(2v - 1)}$, and
2. if $v = 1$, then $\xi - u > -\frac12$.

Then $u/v = c_n(\xi)$ for some $n$.

*Proof.* The proof is by strong induction on $v$, for all $\xi$ and $u$ at once.

Let $v = 1$. Condition 1 says $|\xi - u| < 1$. If $u \le \xi$, then $u \le \xi < u + 1$, so $u = \lfloor \xi \rfloor = c_0(\xi)$. If $\xi < u$, then condition 2 gives $u - \frac12 < \xi < u$. So $\lfloor \xi \rfloor = u - 1$ and $f = \{\xi\} = \xi - u + 1$ lies in $(\frac12, 1)$. Then $1 < 1/f < 2$, so $c_0(1/f) = 1$, and $c_1(\xi) = (u - 1) + \frac11 = u$.

Let $v \ge 2$. Put $a = \lfloor \xi \rfloor$, $f = \{\xi\}$ and $u' = u - av$.

Step 1: $f > 0$. Otherwise $\xi = a$ and $|\xi - u/v| = |av - u|/v$. The fraction $u/v$ is not an integer, since $\gcd(u, v) = 1$ and $v \ge 2$. So $|av - u| \ge 1$ and $|\xi - u/v| \ge \frac1v \ge \frac{1}{v(2v - 1)}$, against condition 1.

Step 2: $0 < u' < v$. Multiply condition 1 by $v$: $|v\xi - u| < \frac{1}{2v - 1} \le \frac13$. Since $v\xi - u = vf - u'$ and $0 \le f < 1$, the integer $u' = vf - (v\xi - u)$ lies in $(-\frac13, v + \frac13)$, so $0 \le u' \le v$. Also $\gcd(u', v) = \gcd(u, v) = 1$ and $v \ge 2$, so $u' \ne 0$ and $u' \ne v$.

Step 3: the pair $(v, u')$ satisfies the hypotheses for $\xi' = 1/f$. The two numbers are coprime by Step 2. Since $u/v = a + u'/v$ and $\xi = a + f$, condition 1 says $|f - u'/v| < \frac{1}{v(2v - 1)}$. Now
$$\frac1f - \frac{v}{u'} = \Big(\frac{u'}{v} - f\Big) \cdot \frac{v}{u' f}, \qquad \text{so} \qquad \Big|\xi' - \frac{v}{u'}\Big| < \frac{1}{u' (2v - 1) f}.$$
The lower bound $f > \frac{u'}{v} - \frac{1}{v(2v - 1)}$ gives
$$(2v - 1) f > \frac{(2v - 1)u' - 1}{v} = 2u' - \frac{u' + 1}{v} \ge 2u' - 1,$$
because $u' + 1 \le v$. So $|\xi' - v/u'| < \frac{1}{u'(2u' - 1)}$, which is condition 1 for $\xi'$. For condition 2, let $u' = 1$. The upper bound gives $f < \frac1v + \frac{1}{v(2v - 1)} = \frac{2}{2v - 1}$, so $\xi' - v = \frac1f - v > \frac{2v - 1}{2} - v = -\frac12$.

Step 4: since $u' < v$, the induction hypothesis gives $n$ with $v/u' = c_n(1/f)$. Then
$$c_{n+1}(\xi) = a + \frac{1}{c_n(1/f)} = a + \frac{u'}{v} = \frac uv. \qquad \square$$

**Theorem (Legendre).** Let $\xi$ be real and $q$ rational with
$$|\xi - q| < \frac{1}{2\,\mathrm{den}(q)^2}.$$
Then $q = c_n(\xi)$ for some $n$: $q$ is a convergent of $\xi$.

*Proof.* Write $q = u/v$ in lowest terms with $v = \mathrm{den}(q) \ge 1$. Since $v(2v - 1) \le 2v^2$, the hypothesis gives condition 1 of the lemma. If $v = 1$, the hypothesis gives $|\xi - u| < \frac12$, so $\xi - u > -\frac12$, which is condition 2. The lemma gives the result. $\square$

::: mathlib
`Real.exists_rat_eq_convergent` · `Mathlib.NumberTheory.DiophantineApproximation.Basic`

The theorem: `|ξ - q| < 1 / (2 * q.den ^ 2) → ∃ n, q = ξ.convergent n`. The lemma is `Real.exists_rat_eq_convergent'`, with the two conditions packed in the predicate `Real.ContfracLegendre.Ass ξ u v`, which also contains the coprimality of $u$ and $v$.

<?decl Real.exists_rat_eq_convergent?>
:::

#### Hurwitz's theorem

The proof has three lemmas on a Farey pair $p/q < \xi < r/s$. The first lemma says that the mediant splits the pair into two Farey pairs.

**Lemma (Mediant).** Let $p, q, r, s$ be a Farey pair around $\xi$. Then $\frac pq < \frac{p + r}{q + s} < \frac rs$, and $\frac rs - \frac pq = \frac{1}{qs}$. If $\xi$ is irrational, then exactly one of $(p, q, p + r, q + s)$ and $(p + r, q + s, r, s)$ is a Farey pair around $\xi$.

*Proof.* The difference is $\frac rs - \frac pq = \frac{qr - ps}{qs} = \frac{1}{qs}$. In the same way $\frac{p + r}{q + s} - \frac pq = \frac{1}{q(q + s)} > 0$ and $\frac rs - \frac{p + r}{q + s} = \frac{1}{s(q + s)} > 0$. The two new quadruples have the determinants $q(p + r) - p(q + s) = qr - ps = 1$ and $(q + s)r - (p + r)s = 1$. The irrational $\xi$ is not equal to the rational mediant, so it lies on exactly one side of it. $\square$

**Lemma (Two bad endpoints).** Let $p, q, r, s$ be a Farey pair around $\xi$. If neither $(p, q)$ nor $(r, s)$ is a good approximation, then $q^2 + s^2 \le \sqrt 5\, qs$.

*Proof.* Since $p/q < \xi < r/s$, the numbers $q\xi - p$ and $r - s\xi$ are positive. The two pairs are not good, so $\sqrt 5\, q(q\xi - p) \ge 1$ and $\sqrt 5\, s(r - s\xi) \ge 1$. Multiply the first inequality by $s^2$, the second by $q^2$, and add:
$$s^2 + q^2 \le \sqrt 5\, qs\big(s(q\xi - p) + q(r - s\xi)\big) = \sqrt 5\, qs\,(qr - ps) = \sqrt 5\, qs. \qquad \square$$

**Lemma (A quadratic bound).** Let $b > 0$ and $d$ be real with $b^2 + d^2 \le \sqrt 5\, bd$. Then $(\sqrt 5 - 1)b \le 2d \le (\sqrt 5 + 1)b$.

*Proof.* Since $(\sqrt 5 - 1) + (\sqrt 5 + 1) = 2\sqrt 5$ and $(\sqrt 5 - 1)(\sqrt 5 + 1) = 4$,
$$\big(2d - (\sqrt 5 - 1)b\big)\big(2d - (\sqrt 5 + 1)b\big) = 4d^2 - 4\sqrt 5\, bd + 4b^2 \le 0.$$
So $2d$ lies between the two roots $(\sqrt 5 - 1)b < (\sqrt 5 + 1)b$. $\square$

**Proposition (One of three is good).** Let $\xi$ be irrational and $p, q, r, s$ a Farey pair around $\xi$. Then at least one of $(p, q)$, $(r, s)$ and $(p + r, q + s)$ is a good approximation of $\xi$.

*Proof.* Suppose that none of the three is good. By the mediant lemma, $\xi$ lies in one of the two halves. Let it be the left half, so that $p, q, p + r, q + s$ is a Farey pair around $\xi$. The lemma on two bad endpoints, for the given pair and for the left half, gives
$$q^2 + s^2 \le \sqrt 5\, qs, \qquad q^2 + (q + s)^2 \le \sqrt 5\, q(q + s).$$
The quadratic bound with $b = q$ gives $(\sqrt 5 - 1)q \le 2s$ from the first inequality and $2(q + s) \le (\sqrt 5 + 1)q$, that is $2s \le (\sqrt 5 - 1)q$, from the second. So $2s = (\sqrt 5 - 1)q$ and $\sqrt 5 = (2s + q)/q$ is rational, which is false. If $\xi$ lies in the right half, the same argument with $b = s$ gives $2q = (\sqrt 5 - 1)s$, which is false for the same reason. $\square$

**Theorem (Hurwitz).** Let $\xi$ be irrational. Then there are infinitely many rational numbers $t$ with
$$|\xi - t| < \frac{1}{\sqrt 5\, \mathrm{den}(t)^2}.$$

*Proof.* Step 1: Farey pairs with large denominators. Start with the pair $\lfloor \xi \rfloor, 1, \lfloor \xi \rfloor + 1, 1$ of the example. The mediant lemma replaces a Farey pair around $\xi$ by a half that is again a Farey pair around $\xi$, and the sum of the two denominators grows by $s \ge 1$ or by $q \ge 1$. After $n$ steps there is a Farey pair with $q + s \ge n$.

Step 2: for each rational $t$ there is a rational $t'$ in the set with $|\xi - t'| < |\xi - t|$. Since $\xi$ is irrational, $\delta = |\xi - t| > 0$. Choose a Farey pair with $q + s > 2/\delta$. By the proposition, one of its three fractions $x/y$ comes from a good approximation $(x, y)$. The three fractions lie in the closed interval $[p/q, r/s]$ of length $\frac{1}{qs}$, and $\xi$ lies strictly inside it, so
$$|\xi - x/y| < \frac{1}{qs} \le \frac{2}{q + s} < \delta,$$
where $q + s \le 2qs$ because $q, s \ge 1$. Put $t' = x/y$. Its denominator in lowest terms divides $y$, so $\mathrm{den}(t') \le y$ and
$$|\xi - t'| < \frac{1}{\sqrt 5\, y^2} \le \frac{1}{\sqrt 5\, \mathrm{den}(t')^2}.$$

Step 3: Step 2 with $t = 0$ shows that the set is not empty. Suppose that it is finite. Then it has an element $t_0$ with the least distance $|\xi - t_0|$. Step 2 with $t = t_0$ gives an element of the set that is nearer to $\xi$, a contradiction. $\square$

::: mathlib
`Real.infinite_rat_abs_sub_lt_one_div_sqrt_five_mul_den_sq_of_irrational` · `Mathlib.NumberTheory.DiophantineApproximation.Hurwitz`

The theorem: `Irrational ξ → {t : ℚ | |ξ - t| < 1 / (√5 * t.den ^ 2)}.Infinite`. The proposition is `Real.Hurwitz.IsFarey.isGoodApprox_or`, Step 1 is `Real.Hurwitz.exists_isFarey_large`, and Step 2 is `Real.Hurwitz.exists_rat_abs_sub_lt_one_div_sqrt_five_mul_den_sq_and_lt_of_irrational`.

<?decl Real.infinite_rat_abs_sub_lt_one_div_sqrt_five_mul_den_sq_of_irrational?>
:::

### Examples

**Example (Convergents of $\sqrt 2$).** The fraction $\frac75$ has $|\sqrt 2 - \frac75| = 0.01421\ldots < \frac{1}{50}$, so Legendre's theorem says that it is a convergent. It is $c_2(\sqrt 2)$ by the example of the definitions. The same test for $\frac{17}{12}$ gives $0.00245\ldots < \frac{1}{288} = 0.00347\ldots$.

**Counterexample (The constant $\frac12$ in Legendre's theorem).** The fraction $\frac43$ has $|\sqrt 2 - \frac43| = 0.0809\ldots < \frac19$, so it satisfies the bound of Dirichlet's theorem. It is not a convergent of $\sqrt 2$, by the list $1, \frac32, \frac75, \frac{17}{12}, \dots$. So the hypothesis $\frac{1}{2q^2}$ of Legendre's theorem cannot be replaced by $\frac{1}{q^2}$. Consistently, $0.0809\ldots > \frac{1}{18}$.

**Example (The golden ratio).** Let $\varphi = \frac{1 + \sqrt 5}{2}$, $\psi = \frac{1 - \sqrt 5}{2}$, and let $F_m$ be the Fibonacci numbers. Binet's formula $F_m = (\varphi^m - \psi^m)/\sqrt 5$ gives $F_{m+1} - F_m\varphi = \psi^m$, and so
$$|F_m \varphi - F_{m+1}| \cdot F_m \cdot \sqrt 5 = |\psi|^m (\varphi^m - \psi^m) = 1 - (-1)^m \varphi^{-2m}.$$
For even $m$ this is less than $1$: the fraction $\frac{F_{m+1}}{F_m}$ is a good approximation. For $m = 4$ it is $\frac53$, with $|\varphi - \frac53| = 0.04863\ldots < \frac{1}{9\sqrt 5} = 0.04969\ldots$. For odd $m$ the value is more than $1$: for $m = 3$, $\frac32$ has $|\varphi - \frac32| = 0.118\ldots > \frac{1}{4\sqrt 5} = 0.1118\ldots$. The values tend to $1$, so for any $c > \sqrt 5$ these fractions fail the bound $\frac{1}{c\,q^2}$ for large $m$. Exercise 5 shows that every other fraction fails it too.

**Example (A Farey step for $\sqrt 2$).** Start with $\frac11 < \sqrt 2 < \frac21$. The mediant is $\frac32 > \sqrt 2$, so the next pair is $\frac11 < \sqrt 2 < \frac32$, with the mediant $\frac43$. Of the three fractions $\frac11$, $\frac32$ and $\frac43$, the first two are good approximations: $(\sqrt 2 - 1)\sqrt 5 = 0.926\ldots$ and $|2\sqrt 2 - 3| \cdot 2\sqrt 5 = 0.767\ldots$. The third is not.

### The library around it

The convergents and Legendre's theorem are in `Mathlib.NumberTheory.DiophantineApproximation.Basic`, and their link to the continued fractions of the library is in `Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions`. Hurwitz's theorem has its own module.

- `Real.convergent`: the convergent `ξ.convergent n : ℚ`, defined by the recursion of this section. The two equations of the recursion are `Real.convergent_zero` and `Real.convergent_succ`, and `Real.convergent_of_int` says that all convergents of an integer are the integer.
- `Real.exists_convs_eq_rat`: Legendre's theorem for the continued fraction `GenContFract.of ξ` of the library, `|ξ - q| < 1 / (2 * q.den ^ 2) → ∃ n, (GenContFract.of ξ).convs n = q`. The proof is `Real.exists_rat_eq_convergent` and `Real.convs_eq_convergent`, which says that `(GenContFract.of ξ).convs n` is the cast of `ξ.convergent n`.
- `Real.Hurwitz.IsFarey`: the structure `IsFarey ξ p q r s`, with the five fields `q_pos`, `s_pos`, `det`, `left` and `right` for $q > 0$, $s > 0$, $qr - ps = 1$, $p/q < \xi$ and $\xi < r/s$.
- `Real.Hurwitz.IsGoodApprox`: the predicate `IsGoodApprox ξ x y`, defined as `0 < y ∧ |y * ξ - x| * y * √5 < 1`. The form with division is `Real.Hurwitz.IsGoodApprox.abs_sub_div_lt`.
- `Real.Hurwitz.isGoodApprox_iff`: the statement `IsGoodApprox ξ x y ↔ 0 < y ∧ |y * ξ - x| * y * √5 < 1`, which holds by definition.

Common errors of a learner:

- `ξ.convergent n` is a rational number, but `(GenContFract.of ξ).convs n` is a real number. Use `Real.convs_eq_convergent` to pass from one to the other.
- In Hurwitz's theorem the set is a set of rational numbers, and the bound uses `t.den`, the denominator in lowest terms. The pair $(x, y)$ of a good approximation need not be in lowest terms.

### Exercises

1. (A) Compute $c_0, c_1, c_2, c_3$ of the golden ratio $\varphi$ from the definition. Hint: $1/\{\varphi\} = \varphi$.
2. (A) Show that $\frac{22}{7}$ and $\frac{355}{113}$ satisfy the hypothesis of Legendre's theorem for $\pi$, so they are convergents of $\pi$.
3. (A) Show that $\frac{10}{7}$ does not satisfy the hypothesis of Legendre's theorem for $\sqrt 2$. Is it a convergent of $\sqrt 2$?
4. (B) Show that the two fractions of a Farey pair are in lowest terms, and that no fraction with a denominator less than $q + s$ lies strictly between them.
5. (C) Let $c > \sqrt 5$. Show that only finitely many rationals $p/q$ with $q \ge 1$ satisfy $|\varphi - p/q| < \frac{1}{c\,q^2}$. Hint: $(p - q\varphi)(p - q\psi) = p^2 - pq - q^2$ is a nonzero integer, and $|p - q\psi| = |p - q\varphi + q\sqrt 5|$.
6. (B) Let $v \ge 2$. Show that a fraction $u/v$ in lowest terms with $|\xi - u/v| < \frac{1}{v(2v - 1)}$ satisfies $0 < u - \lfloor \xi \rfloor v < v$, without the rest of the proof of the lemma.
7. (C) Use Hurwitz's theorem and Exercise 5 to show that the best constant $c$ such that every irrational number has infinitely many approximations with $|\xi - p/q| < \frac{1}{c\,q^2}$ is $c = \sqrt 5$.

### Notes and history

Legendre's theorem is the reason that the continued fraction algorithm finds the solutions of Pell's equation, the subject of Section 3 of this chapter. The proof of this section avoids the classical theory of continued fractions, with the recurrences for numerators and denominators: the recursion of the definition is the only property of the convergents that it uses. The proof of Hurwitz's theorem with Farey pairs works in the Stern and Brocot tree of fractions, which the mediant step walks down. For irrational numbers that are not equivalent to the golden ratio under the action of $\mathrm{GL}_2(\mathbb{Z})$, the constant $\sqrt 5$ can be replaced by $\sqrt 8$; this is the start of the Markov spectrum, which is not in Mathlib. A standard reference is Hardy and Wright, *An Introduction to the Theory of Numbers*, Chapters X and XI.

### Reference

<?reference?>
