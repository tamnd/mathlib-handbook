---
title: Dirichlet's approximation theorem
kind: theory
modules:
  - Mathlib.NumberTheory.DiophantineApproximation.Basic
explains:
  E3: [Real.exists_int_int_abs_mul_sub_le, Real.exists_nat_abs_mul_sub_round_le, Real.exists_rat_abs_sub_le_and_den_le]
  E2: [Real.infinite_rat_abs_sub_lt_one_div_den_sq_iff_irrational, Rat.finite_rat_abs_sub_lt_one_div_den_sq, Real.exists_pi_nat_abs_mul_sub_lt]
  E1: auto
lower:
  Real.infinite_rat_abs_sub_lt_one_div_den_sq_iff_irrational: "the combination of Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational, a corollary of Real.exists_rat_abs_sub_le_and_den_le, with its converse Rat.finite_rat_abs_sub_lt_one_div_den_sq"
  Rat.finite_rat_abs_sub_lt_one_div_den_sq: "the converse half of Real.infinite_rat_abs_sub_lt_one_div_den_sq_iff_irrational, for a rational number"
  Real.exists_pi_nat_abs_mul_sub_lt: "the simultaneous form of Real.exists_int_int_abs_mul_sub_le for d real numbers, by the same pigeonhole argument"
families: []
requires: [V02.C04, V02.C07]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Dirichlet's approximation theorem

### Overview

Each real number $\xi$ is a limit of rational numbers. The question of Diophantine approximation is how good an approximation $p/q$ can be for a given size of the denominator $q$. For an arbitrary denominator $q$, the nearest fraction with denominator $q$ is within $\frac{1}{2q}$ of $\xi$. Dirichlet's theorem says that a good choice of $q$ gives much more: for each $n \ge 1$ there is a denominator $q \le n$ with $|\xi - p/q| \le \frac{1}{q(n+1)}$, and so $|\xi - p/q| < \frac{1}{q^2}$. The proof is the pigeonhole principle.

Section 3 of this chapter used the theorem to find solutions of Pell's equation. This section proves it in the three forms that Mathlib states: with two integers, with the nearest integer, and with a rational number in lowest terms. Then it gives the characterization of irrational numbers by their approximations.

### Definitions

**Definition (Distance to the nearest integer).** For a real number $x$, let $\operatorname{round}(x)$ be the integer nearest to $x$, with $\operatorname{round}(x) = \lfloor x + \frac12 \rfloor$ in the case of a tie. The distance of $x$ to the nearest integer is $\| x \| = |x - \operatorname{round}(x)|$.

The motivation is that $\| q\xi \|$ measures how well the fractions with denominator $q$ approximate $\xi$: $\| q \xi \| = q \cdot \min_p |\xi - p/q|$. First properties:

1. $|x - \operatorname{round}(x)| \le |x - j|$ for every integer $j$.
2. $0 \le \| x \| \le \frac12$, and $\| x \| = 0$ if and only if $x$ is an integer.
3. $\| x + j \| = \| x \|$ for every integer $j$, and $\| -x \| = \| x \|$.

*Proof.* Let $j_0 = \lfloor x \rfloor$. Then $x \in [j_0, j_0 + 1)$, and the integers nearest to $x$ are $j_0$ and $j_0 + 1$; every other integer $j$ has $|x - j| \ge 1$. The number $\lfloor x + \frac12 \rfloor$ is $j_0$ if $x - j_0 < \frac12$ and $j_0 + 1$ otherwise, and in both cases it is the nearer of the two. This gives 1 and the bound $\| x \| \le \frac12$. The rest of 2 is clear. For 3, the integers near $x + j$ are the integers near $x$ shifted by $j$, and the integers near $-x$ are the negatives of those near $x$; by 1 the distance is the least distance to an integer. $\square$

**Example.** $\| 2.7 \| = 0.3$, $\| -2.7 \| = 0.3$, and $\| 0.5 \| = 0.5$. For $\xi = \sqrt 2$, $\| 5 \sqrt 2 \| = 7.0710\ldots - 7 = 0.0710\ldots$, so $7/5$ is within $0.0142$ of $\sqrt 2$.

**Example.** For $\xi = \pi$, $\| 7 \pi \| = |21.9911\ldots - 22| = 0.0088\ldots$, so $\pi \approx 22/7$, and $\| 113 \pi \| = 0.00003\ldots$, so $\pi \approx 355/113$ with an error less than $3 \cdot 10^{-7}$.

### Theorems and proofs

**Theorem (Dirichlet, form with two integers).** Let $\xi$ be real and $n \ge 1$ an integer. There are integers $j$ and $k$ with $1 \le k \le n$ and
$$|k\xi - j| \le \frac{1}{n + 1}.$$

*Proof.* Let $f_k = k\xi - \lfloor k\xi \rfloor \in [0, 1)$ for $k = 0, 1, \dots, n$. These are $n + 1$ points of $[0, 1)$. Add the point $1$. Now there are $n + 2$ points in $[0, 1]$. Sort them: $0 = t_0 \le t_1 \le \dots \le t_{n+1} = 1$, where $t_0 = f_0 = 0$. The $n + 1$ gaps $t_{i+1} - t_i$ have the sum $1$, so one gap is at most $\frac{1}{n+1}$. So there are two points $s \le t$ among them with $t - s \le \frac{1}{n+1}$, and they are not both equal to the extra point $1$.

Each point has the form $a\xi - b$ with integers $a \in \{0, \dots, n\}$ and $b$: the point $f_k$ is $k\xi - \lfloor k\xi \rfloor$, and the point $1$ is $0 \cdot \xi - (-1)$. Let $s = a\xi - b$ and $t = a'\xi - b'$. If $a = a'$, then both points come from $a = 0$, so they are $0$ and $1$, and $t - s = 1 > \frac{1}{n+1}$, which is false. So $a \ne a'$. Put $k = |a' - a|$, so that $1 \le k \le n$, and $j = \pm(b' - b)$ with the sign of $a' - a$. Then $|k\xi - j| = |t - s| \le \frac{1}{n+1}$. $\square$

::: mathlib
`Real.exists_int_int_abs_mul_sub_le` · `Mathlib.NumberTheory.DiophantineApproximation.Basic`

The theorem: for `0 < n`, `∃ j k : ℤ, 0 < k ∧ k ≤ n ∧ |k * ξ - j| ≤ 1 / (n + 1)`. Mathlib puts the $n + 1$ points $f_k$ into the boxes $\lfloor (n + 1) f_k \rfloor$. If some $f_k$ lies in the last box $[\frac{n}{n+1}, 1)$, it is near $1$ and gives the result. Otherwise $n + 1$ points lie in $n$ boxes.

<?decl Real.exists_int_int_abs_mul_sub_le?>
:::

**Corollary (Form with the nearest integer).** Let $\xi$ be real and $n \ge 1$. There is a natural number $k$ with $1 \le k \le n$ and $\| k\xi \| \le \frac{1}{n+1}$.

*Proof.* Take $j, k$ from the theorem. Then $k \ge 1$ is a natural number, and $\| k\xi \| = |k\xi - \operatorname{round}(k\xi)| \le |k\xi - j| \le \frac{1}{n+1}$ by property 1 of the definition. $\square$

::: mathlib
`Real.exists_nat_abs_mul_sub_round_le` · `Mathlib.NumberTheory.DiophantineApproximation.Basic`

The corollary with `k : ℕ` and `|k * ξ - round (k * ξ)| ≤ 1 / (n + 1)`. Property 1 is `round_le`.

<?decl Real.exists_nat_abs_mul_sub_round_le?>
:::

**Corollary (Form with a rational number).** Let $\xi$ be real and $n \ge 1$. There is a rational number $q$ whose denominator $\operatorname{den}(q)$ in lowest terms is at most $n$, with
$$|\xi - q| \le \frac{1}{(n + 1)\operatorname{den}(q)}.$$

*Proof.* Take $j, k$ from the theorem and put $q = j/k$. In lowest terms $q = j'/k'$ with $k' = k / \gcd(j, k)$, so $\operatorname{den}(q) = k' \le k \le n$. Divide the inequality of the theorem by $k$:
$$|\xi - q| = \frac{|k\xi - j|}{k} \le \frac{1}{(n+1)k} \le \frac{1}{(n+1)\operatorname{den}(q)}. \qquad \square$$

::: mathlib
`Real.exists_rat_abs_sub_le_and_den_le` · `Mathlib.NumberTheory.DiophantineApproximation.Basic`

The corollary: `∃ q : ℚ, |ξ - q| ≤ 1 / ((n + 1) * q.den) ∧ q.den ≤ n`. The denominator `q.den` is always in lowest terms in Mathlib, since `ℚ` stores reduced fractions.

<?decl Real.exists_rat_abs_sub_le_and_den_le?>
:::

**Theorem (Irrationality and approximation).** A real number $\xi$ is irrational if and only if there are infinitely many rational numbers $q$ with $|\xi - q| < \frac{1}{\operatorname{den}(q)^2}$.

*Proof.* Let $\xi$ be irrational. The last corollary gives for each $n$ a rational $q_n$ with $\operatorname{den}(q_n) \le n$ and $|\xi - q_n| \le \frac{1}{(n+1)\operatorname{den}(q_n)} < \frac{1}{\operatorname{den}(q_n)^2}$. Suppose that only finitely many rationals satisfy the inequality. Each of them differs from $\xi$, so $\delta = \min |\xi - q| > 0$ over them. Choose $n$ with $\frac{1}{n+1} < \delta$. Then $|\xi - q_n| \le \frac{1}{n+1} < \delta$, so $q_n$ is not in the finite list, a contradiction.

Conversely, let $\xi = a/b$ with $b \ge 1$. Let $q = c/d$ in lowest terms with $q \ne \xi$ and $|\xi - q| < \frac1{d^2}$. Then $|ad - bc| \ge 1$, so $\frac{1}{bd} \le |\xi - q| < \frac{1}{d^2}$, and $d < b$. For each of the finitely many $d < b$, the inequality $|\xi - c/d| < 1/d^2$ allows only finitely many $c$. With $q = \xi$ this gives finitely many $q$. $\square$

::: mathlib
`Real.infinite_rat_abs_sub_lt_one_div_den_sq_iff_irrational` · `Mathlib.NumberTheory.DiophantineApproximation.Basic`

The theorem: `{q : ℚ | |ξ - q| < 1 / q.den ^ 2}.Infinite ↔ Irrational ξ`.

<?decl Real.infinite_rat_abs_sub_lt_one_div_den_sq_iff_irrational?>
:::

### Examples

**Example (The bound $\frac{1}{n+1}$ is best possible).** Let $\xi = \frac{1}{n+1}$. For $1 \le k \le n$ the number $k\xi = \frac{k}{n+1}$ lies strictly between $0$ and $1$, so $\| k\xi \| = \frac{\min(k, \, n + 1 - k)}{n + 1} \ge \frac{1}{n+1}$. So the theorem cannot give a constant smaller than $\frac{1}{n+1}$ for this $n$.

**Example (The golden ratio).** Let $\varphi = \frac{1 + \sqrt 5}{2}$ and let $F_m$ be the Fibonacci numbers. Then $F_{m+1} - F_m\varphi = \bar\varphi^m$ with $\bar\varphi = \frac{1 - \sqrt 5}{2}$, so $\| F_m \varphi \| = |\bar\varphi|^m = \varphi^{-m}$. For $n = 8$ the theorem asks for $k \le 8$ with $\| k\varphi \| \le \frac19$. The choice $k = F_6 = 8$ gives $\varphi^{-6} = 0.0557\ldots$, and the smaller Fibonacci number $k = 5$ gives $\varphi^{-5} = 0.0901\ldots$, which also works.

**Example ($\sqrt 2$ and Pell's equation).** If $x^2 - 2y^2 = 1$ with $x, y > 0$, then $|y\sqrt 2 - x| = \frac{1}{y\sqrt 2 + x} < \frac{1}{2y}$. For $(x, y) = (17, 12)$ this is $|12\sqrt 2 - 17| = 0.0294\ldots$. So the solutions of Pell's equation of Section 3 of this chapter give the good approximations that the theorem promises.

**Counterexample (A rational number).** Let $\xi = \frac12$. The rational numbers $q$ with $|\frac12 - q| < \frac{1}{\operatorname{den}(q)^2}$ are $\frac12$ and those with denominator $1$ and $|\frac12 - c| < 1$, that is $0$ and $1$. So there are only three, as the second half of the last theorem says.

### The library around it

The module `Mathlib.NumberTheory.DiophantineApproximation.Basic` also proves Legendre's theorem `Real.exists_rat_eq_convergent`: if $|\xi - q| < \frac{1}{2\operatorname{den}(q)^2}$, then $q$ is a convergent of the continued fraction of $\xi$. The convergents are `Real.convergent ξ n`. Section 3 of this chapter uses this result for Pell's equation. Hurwitz's theorem, with the constant $\frac{1}{\sqrt 5 \, q^2}$, is in `Mathlib.NumberTheory.DiophantineApproximation.Hurwitz`. Section 9 of this chapter proves Legendre's theorem and Hurwitz's theorem. Chapter 10 of this volume treats the other direction: numbers that are approximated too well, the Liouville numbers, are transcendental.

**Proposition (Simultaneous approximation).** Let $\xi_1, \dots, \xi_d$ be real and $n \ge 1$. There are a natural number $k$ with $1 \le k \le n^d$ and integers $j_1, \dots, j_d$ with $|k\xi_i - j_i| < \frac1n$ for all $i$.

*Proof idea.* Cut $[0, 1)^d$ into $n^d$ boxes of side $\frac1n$. The $n^d + 1$ points $(\{k\xi_1\}, \dots, \{k\xi_d\})$ for $k = 0, \dots, n^d$ give two points $k < k'$ in the same box, by the pigeonhole principle. Then $k' - k$ has the property, as in the proof of the theorem. $\square$

- `Real.exists_pi_nat_abs_mul_sub_lt`: the proposition, `∃ j k, 0 < k ∧ k ≤ n ^ d ∧ ∀ i, |k * ξ i - j i| < 1 / n` for `ξ : Fin d → ℝ` and `0 < n`.
- `Rat.finite_rat_abs_sub_lt_one_div_den_sq`: for `ξ : ℚ`, the set `{q : ℚ | |ξ - q| < 1 / q.den ^ 2}` is finite. This is the second half of the proof of the theorem on irrationality and approximation.
- `Real.infinite_rat_abs_sub_lt_one_div_den_sq_iff_irrational`: the theorem on irrationality and approximation, with its box above.

Common errors of a learner:

- The theorem gives `k ≤ n` with `k : ℤ` in `Real.exists_int_int_abs_mul_sub_le`, but `k : ℕ` in `Real.exists_nat_abs_mul_sub_round_le`. Use the form that matches the type of the denominator in the goal.
- `round` in Mathlib rounds the half integers up: `round (1 / 2 : ℝ) = 1`, and `round (-1 / 2 : ℝ) = 0`.

### Exercises

1. (A) Find for $\xi = \sqrt 3$ and $n = 4$ a pair $(j, k)$ as in the theorem.
2. (A) Show that the theorem for $\xi$ and for $\xi + 1$ give the same values of $k$.
3. (B) Prove a form for several numbers: for $\xi_1, \dots, \xi_d$ real and $N \ge 1$ there is $1 \le k \le N^d$ with $\| k \xi_i \| \le \frac1N$ for all $i$.
4. (A) Show that for each real $\xi$ and each $n \ge 1$ there is $k \le n$ with $\| k\xi \| < \frac{1}{n}$, and give an example where $\| k\xi \| < \frac{1}{n+1}$ is impossible.
5. (B) Show that $\sqrt 2$ has no rational approximation $p/q$ with $|\sqrt 2 - p/q| < \frac{1}{3 q^2}$ and $q \ge 1$. Hint: $|2q^2 - p^2| \ge 1$.
6. (B) Let $\xi$ be irrational. Show that $\| k\xi \| > 0$ for all $k \ge 1$, and that $\inf_{1 \le k \le n} \| k \xi \| \to 0$ as $n \to \infty$.
7. (C) Use the theorem to show that the set $\{ k\xi - \lfloor k \xi \rfloor : k \ge 1 \}$ is dense in $[0, 1]$ for each irrational $\xi$.

### Notes and history

The proof with the pigeonhole principle is the classical one. The theorem is the first result of the metric theory of Diophantine approximation: Khintchine's theorem shows that for almost all $\xi$ the exponent $2$ in $\frac{1}{q^2}$ cannot be improved. A standard reference is Hardy and Wright, *An Introduction to the Theory of Numbers*, Chapter XI.

### Reference

<?reference?>
