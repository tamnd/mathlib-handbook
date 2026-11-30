---
title: Bernoulli numbers, sums of powers and denominators
kind: theory
modules:
  - Mathlib.NumberTheory.Bernoulli
  - Mathlib.NumberTheory.BernoulliPolynomials
explains:
  E3: [bernoulli, sum_range_pow, sum_Ico_pow, Bernoulli.vonStaudt_clausen]
  E2: [sum_bernoulli, Polynomial.sum_bernoulli]
  E1: auto
lower:
  Polynomial.sum_bernoulli: "the form for the polynomials Polynomial.bernoulli of the recursion sum_bernoulli of the Bernoulli numbers"
families: []
requires: [V12.C01, V06.C04]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Bernoulli numbers, sums of powers and denominators

### Overview

The sums $1 + 2 + \cdots + n$, $1^2 + 2^2 + \cdots + n^2$ and $1^3 + 2^3 + \cdots + n^3$ are polynomials in $n$. For each power $p$ the sum $\sum_{k < n}k^p$ is a polynomial in $n$ of degree $p + 1$, and the coefficients of all these polynomials come from one sequence of rational numbers, the Bernoulli numbers $B_0, B_1, B_2, \dots$. This is Faulhaber's formula.

Section 5 described the Bernoulli numbers and polynomials as Mathlib has them, with the statements of Faulhaber's formula and of the theorem of von Staudt and Clausen. This section gives the full proofs. It defines $B_n$, proves its first properties from the generating function $t/(e^t - 1)$, proves both forms of Faulhaber's formula, and proves that $B_{2k} + \sum_{(p - 1) \mid 2k}1/p$ is an integer. The last proof uses Faulhaber's formula with $n = p$ and the sums of powers modulo $p$.

All power series in this section are formal power series over $\mathbb{Q}$. The symbol $e^t$ is the series $\sum_n t^n/n!$, and $e^{nt}$ is $\sum_j n^jt^j/j!$. The ring $\mathbb{Q}[[t]]$ is an integral domain, so a nonzero factor can be cancelled. The $p$-adic valuation $v_p$ is the one of Chapter 1, Section 1.

### Definitions

**Definition (Bernoulli numbers).** The Bernoulli numbers $B_n \in \mathbb{Q}$ are defined by recursion: $B_0 = 1$, and for $n \ge 2$,
$$\sum_{k=0}^{n-1}\binom{n}{k}B_k = 0.$$
The equation for $n$ has $\binom{n}{n-1}B_{n-1} = nB_{n-1}$ as its last term, so it gives $B_{n-1}$ from $B_0, \dots, B_{n-2}$.

The motivation is the sum of powers. Section 5 and Faulhaber's formula below show that $\sum_{k < n}k^p$ is a polynomial in $n$ whose coefficients are $B_i$ times binomial coefficients. The recursion is exactly the condition that this formula is correct for $n = 1$ and all $p$: then the left side is $0^p$.

**Theorem (first properties).** Let $B(t) = \sum_n B_nt^n/n!$.

1. $\sum_{k < n}\binom{n}{k}B_k = 1$ if $n = 1$ and $0$ if $n \ne 1$.
2. $B(t)(e^t - 1) = t$, that is, $B(t)$ is the series of $t/(e^t - 1)$.
3. $B(-t) = B(t) + t$. So $B_1 = -\frac12$, and $B_n = 0$ for odd $n > 1$.

*Proof.* For (1): for $n = 0$ the sum is empty, for $n = 1$ it is $B_0 = 1$, and for $n \ge 2$ it is $0$ by the definition. For (2): the constant term of $e^t - 1$ is $0$. For $n \ge 0$, the coefficient of $t^{n+1}$ in the product is $\sum_{k \le n}\frac{B_k}{k!}\frac{1}{(n + 1 - k)!}$. Multiplied by $(n + 1)!$, this is $\sum_{k < n+1}\binom{n + 1}{k}B_k$, which is $1$ for $n = 0$ and $0$ for $n \ge 1$ by (1). So the product is $t$. For (3): replace $t$ by $-t$ in (2). This gives $B(-t)(e^{-t} - 1) = -t$. Multiply by $-e^t$, using $e^te^{-t} = 1$: $B(-t)(e^t - 1) = te^t = t(e^t - 1) + t$. With (2) this gives $(B(-t) - B(t) - t)(e^t - 1) = 0$, and $e^t - 1 \ne 0$, so $B(-t) = B(t) + t$. The coefficient of $t^n$ gives $(-1)^nB_n = B_n + [n = 1]$. For $n = 1$ this is $-B_1 = B_1 + 1$, so $B_1 = -\frac12$. For odd $n > 1$ it is $-B_n = B_n$. $\square$

::: mathlib
`bernoulli` · `Mathlib.NumberTheory.Bernoulli`

Mathlib first defines `bernoulli'` by the recursion $B'_n = 1 - \sum_{k < n}\binom{n}{k}\frac{B'_k}{n - k + 1}$, and then `bernoulli n` as $(-1)^nB'_n$. Property (1) is `sum_bernoulli`, property (2) is `bernoulliPowerSeries_mul_exp_sub_one`, and the vanishing is `bernoulli_eq_zero_of_odd`.

<?decl bernoulli?>
:::

The sequence $B'_n = (-1)^nB_n$ is the other convention of Section 5. By property (3), $B'_n = B_n + [n = 1]$, so the two sequences differ only at $n = 1$, with $B'_1 = \frac12$.

**Example (the first values).** The definition with $n = 2$ gives $B_0 + 2B_1 = 0$, so $B_1 = -\frac12$. With $n = 3$ it gives $1 - \frac32 + 3B_2 = 0$, so $B_2 = \frac16$. With $n = 4$ it gives $1 - 2 + 1 + 4B_3 = 0$, so $B_3 = 0$. With $n = 5$ it gives $1 - \frac52 + \frac{10}{6} + 0 + 5B_4 = 0$, so $B_4 = -\frac{1}{30}$.

**Example (the generating function).** The series $t/(e^t - 1) + t/2 = \frac{t}{2}\cdot\frac{e^t + 1}{e^t - 1}$ is even in $t$, which is property (3) in another form. Its expansion is $1 + \frac{t^2}{12} - \frac{t^4}{720} + \cdots$, and the coefficients $\frac{1}{12} = B_2/2!$ and $-\frac{1}{720} = B_4/4!$ agree with the first example.

### Theorems and proofs

#### The recursion for the Bernoulli polynomials

The Bernoulli polynomial of Section 5 is $B_n(X) = \sum_{i=0}^{n}\binom{n}{i}B_{n-i}X^i$. Property (1) of the numbers has a form for the polynomials.

**Proposition.** For each $n \ge 0$,
$$\sum_{k=0}^{n}\binom{n + 1}{k}B_k(X) = (n + 1)X^n.$$

*Proof.* The coefficient of $X^i$ on the left is $\sum_{k=i}^{n}\binom{n + 1}{k}\binom{k}{i}B_{k-i}$. Use $\binom{n + 1}{k}\binom{k}{i} = \binom{n + 1}{i}\binom{n + 1 - i}{k - i}$ and put $j = k - i$ and $m = n + 1 - i \ge 1$. Then the coefficient is $\binom{n + 1}{i}\sum_{j < m}\binom{m}{j}B_j$. By property (1), the inner sum is $1$ for $m = 1$, that is $i = n$, and $0$ for $m \ge 2$. So only the coefficient of $X^n$ is nonzero, and it is $\binom{n + 1}{n} = n + 1$. $\square$

For $n = 1$ the proposition is $B_0(X) + 2B_1(X) = 1 + 2(X - \frac12) = 2X$.

::: mathlib
`Polynomial.sum_bernoulli` · `Mathlib.NumberTheory.BernoulliPolynomials`

Mathlib states the identity in `Polynomial ℚ`, with the right side as `monomial n (n + 1)`. The proof uses `Polynomial.bernoulli_def` and the same exchange of binomial coefficients.

<?decl Polynomial.sum_bernoulli?>
:::

#### Faulhaber's formula

**Theorem (Faulhaber).** For $n, p \in \mathbb{N}$,
$$\sum_{k=0}^{n-1}k^p = \frac{1}{p + 1}\sum_{i=0}^{p}\binom{p + 1}{i}B_i\,n^{p+1-i}.$$

*Proof.* In $\mathbb{Q}[[t]]$, the sum $G = \sum_{k < n}e^{kt}$ satisfies $G(e^t - 1) = e^{nt} - 1$, since the sum telescopes. Multiply by $t$ and use property (2):
$$tG(e^t - 1) = t(e^{nt} - 1) = B(t)(e^t - 1)(e^{nt} - 1).$$
Cancel the nonzero factor $e^t - 1$: $tG = B(t)(e^{nt} - 1)$. Compare the coefficients of $t^{p+1}$. On the left, the coefficient of $t^p$ in $G$ is $\sum_{k < n}k^p/p!$. On the right, $e^{nt} - 1 = \sum_{j \ge 1}n^jt^j/j!$, so the coefficient is $\sum_{i + j = p + 1,\ j \ge 1}\frac{B_i}{i!}\frac{n^j}{j!}$. Multiply both sides by $(p + 1)!$:
$$(p + 1)\sum_{k < n}k^p = \sum_{i=0}^{p}\binom{p + 1}{i}B_i\,n^{p+1-i}.$$
Divide by $p + 1$. $\square$

::: mathlib
`sum_range_pow` · `Mathlib.NumberTheory.Bernoulli`

The statement is `∑ k ∈ range n, (k : ℚ) ^ p = ∑ i ∈ range (p + 1), bernoulli i * (p + 1).choose i * n ^ (p + 1 - i) / (p + 1)`. The Lean proof is the one above: it computes the product of two exponential power series and compares coefficients.

<?decl sum_range_pow?>
:::

**Example.** For $p = 2$ the formula gives $\sum_{k < n}k^2 = \frac13\left(n^3 - \frac32n^2 + \frac12n\right) = \frac{(n - 1)n(2n - 1)}{6}$. For $n = 4$, $0 + 1 + 4 + 9 = 14$ and $\frac{3 \cdot 4 \cdot 7}{6} = 14$.

**Theorem (Faulhaber, second form).** For $n, p \in \mathbb{N}$, with $B'_i = (-1)^iB_i$,
$$\sum_{k=1}^{n}k^p = \frac{1}{p + 1}\sum_{i=0}^{p}\binom{p + 1}{i}B'_i\,n^{p+1-i}.$$

*Proof.* For $p = 0$ both sides are $n$: the right side is $B'_0n = n$. Let $p \ge 1$. Then $0^p = 0$, so the left side is $\sum_{k < n}k^p + n^p$. On the right, $B'_i = B_i$ for $i \ne 1$ and $B'_1 = B_1 + 1$, so the right side is the right side of Faulhaber's formula plus $\frac{1}{p + 1}\binom{p + 1}{1}n^p = n^p$. The first form gives the result. $\square$

::: mathlib
`sum_Ico_pow` · `Mathlib.NumberTheory.Bernoulli`

The statement is `∑ k ∈ Ico 1 (n + 1), (k : ℚ) ^ p = ∑ i ∈ range (p + 1), bernoulli' i * (p + 1).choose i * n ^ (p + 1 - i) / (p + 1)`. Mathlib deduces it from `sum_range_pow`, as above.

<?decl sum_Ico_pow?>
:::

**Example.** For $p = 2$ the second form gives $\sum_{k=1}^nk^2 = \frac13\left(n^3 + \frac32n^2 + \frac12n\right) = \frac{n(n + 1)(2n + 1)}{6}$, the usual formula.

#### The theorem of von Staudt and Clausen

A rational number $x$ is $p$-integral if $v_p(x) \ge 0$, that is, if $p$ does not divide the denominator of $x$ in lowest terms. The $p$-integral numbers form a subring $\mathbb{Z}_{(p)}$ of $\mathbb{Q}$. A rational number that is $p$-integral for every prime $p$ is an integer.

**Lemma (sums of powers modulo $p$).** Let $p$ be prime, $m \ge 1$, and $S_m(p) = \sum_{v=1}^{p-1}v^m$. Then $S_m(p) \equiv -1 \pmod p$ if $(p - 1) \mid m$, and $S_m(p) \equiv 0 \pmod p$ otherwise.

*Proof.* Work in the field $\mathbb{Z}/p$, where the classes of $1, \dots, p - 1$ are the units. If $(p - 1) \mid m$, then $v^m = 1$ for each unit by Fermat's little theorem, and the sum is $p - 1 \equiv -1$. Otherwise let $d = \gcd(m, p - 1) < p - 1$. The polynomial $X^d - 1$ has at most $d$ roots, so there is a unit $u$ with $u^d \ne 1$. Then $u^m \ne 1$, because $u^{p-1} = 1$ and $u^m = 1$ would give $u^d = 1$. Multiplication by $u$ permutes the units, so $u^mS = S$ for the sum $S$, and $(u^m - 1)S = 0$ gives $S = 0$. $\square$

**Theorem (von Staudt and Clausen).** For each $k \in \mathbb{N}$,
$$B_{2k} + \sum_{p\ \text{prime},\ (p - 1) \mid 2k}\frac1p \in \mathbb{Z}.$$

*Proof.* For $k = 0$ the condition $(p - 1) \mid 0$ holds for every prime, so the sum is read as in Mathlib, over the primes $p < 2k + 2 = 2$. Then it is empty, and the claim is $B_0 = 1 \in \mathbb{Z}$. Let $k \ge 1$ and $m = 2k$. Then $(p - 1) \mid m$ forces $p \le m + 1$, so the sum is finite.

Fix a prime $p$, and write $\delta_m = 1$ if $(p - 1) \mid m$ and $\delta_m = 0$ otherwise. The main claim is: for each even $m \ge 2$, $B_m + \delta_m/p$ is $p$-integral. It implies $v_p(B_m) \ge -1$. The same bound holds for $B_0 = 1$, $B_1 = -\frac12$ and the odd $B_i = 0$. Prove the claim by strong induction on $m$, so assume $v_p(B_i) \ge -1$ for all $i < m$.

Faulhaber's formula with $n = p$ and the power $m$ reads $S_m(p) = \frac{1}{m + 1}\sum_{i=0}^{m}\binom{m + 1}{i}B_ip^{m+1-i}$, since the term $k = 0$ is $0$. The term $i = m$ is $B_mp$. Use $\binom{m + 1}{i}/(m + 1) = \binom{m}{i}/(m + 1 - i)$ and put $j = m - i$. Division by $p$ gives
$$B_m = \frac{S_m(p)}{p} - \sum_{i=0}^{m-1}T_i, \qquad T_i = \binom{m}{i}B_i\frac{p^{j}}{j + 1}.$$
Each $T_i$ is $p$-integral. For $j = 1$, $i = m - 1$ is odd. If $m \ge 4$ then $B_{m-1} = 0$. If $m = 2$ then $T_1 = 2B_1p/2 = -p/2$, which is $p$-integral for $p$ odd and equal to $-1$ for $p = 2$. For $j \ge 2$, $v_p(T_i) \ge -1 + j - v_p(j + 1)$, and $v_p(j + 1) \le j - 1$: if $p^a$ divides $j + 1$, then $2^a \le j + 1$, which gives $a \le 1$ for $j = 2$ and $a \le j - 1$ for $j \ge 3$. So $v_p(T_i) \ge 0$.

By the lemma, $S_m(p) = -\delta_m + pc$ with $c \in \mathbb{Z}$. So $B_m + \delta_m/p = c - \sum_i T_i$ is $p$-integral. This proves the claim.

Now let $x = B_{2k} + \sum_{q}1/q$, with the sum over the primes $q$ with $(q - 1) \mid 2k$. For a prime $p$, write $x = (B_{2k} + \delta_{2k}/p) + \sum_{q \ne p}1/q$. The first part is $p$-integral by the claim, and each $1/q$ with $q \ne p$ is $p$-integral. So $x$ is $p$-integral for every prime $p$, and $x \in \mathbb{Z}$. $\square$

::: mathlib
`Bernoulli.vonStaudt_clausen` · `Mathlib.NumberTheory.Bernoulli`

The statement is `bernoulli (2 * k) + ∑ p ∈ range (2 * k + 2) with p.Prime ∧ (p - 1) ∣ 2 * k, (1 : ℚ) / p ∈ Set.range Int.cast`. The Lean proof follows the same plan, with the subring of $p$-integral numbers and `FiniteField.sum_pow_units` for the lemma.

<?decl Bernoulli.vonStaudt_clausen?>
:::

**Example.** For $k = 1$: $B_2 + \frac12 + \frac13 = \frac16 + \frac56 = 1$. For $k = 2$: the primes with $(p - 1) \mid 4$ are $2, 3, 5$, and $-\frac1{30} + \frac12 + \frac13 + \frac15 = \frac{-1 + 15 + 10 + 6}{30} = 1$.

### Examples

**Example.** $B_{12} = -\frac{691}{2730}$. The primes with $(p - 1) \mid 12$ are $2, 3, 5, 7, 13$, with product $2730$, and $\frac12 + \frac13 + \frac15 + \frac17 + \frac1{13} = \frac{3421}{2730}$. So $B_{12} + \frac{3421}{2730} = \frac{2730}{2730} = 1$. The denominator of $B_{12}$ is the product of these primes, as the theorem predicts.

**Example.** For $p = 3$, Faulhaber's formula gives $\sum_{k < n}k^3 = \frac14(n^4 - 2n^3 + n^2) = \left(\frac{n(n - 1)}{2}\right)^2$. The coefficient of $n$ is $\frac14\binom43B_3 = 0$, because $B_3 = 0$.

**Counterexample.** The two conventions cannot be mixed. With $B'_1 = \frac12$ in place of $B_1$ in the first form, the case $p = 1$ would give $\frac12(n^2 + n)$, but $\sum_{k < n}k = \frac12(n^2 - n)$. The first form needs $B_1 = -\frac12$, and the second form needs $B'_1 = \frac12$.

**Counterexample.** The numerators of the $B_{2k}$ have no such simple description. The numerator $691$ of $B_{12}$ is a prime that does not appear in the denominators, and the theorem says nothing about it.

### The library around it

Section 5 lists the rest of `Mathlib.NumberTheory.Bernoulli`: the named values up to $B_6$, the primed recursion `sum_bernoulli'`, the antidiagonal form `bernoulli_spec'`, and the valuation results that follow from the theorem of von Staudt and Clausen, such as `Bernoulli.padicValRat_bernoulli` and `Bernoulli.dvd_den_bernoulli`. The polynomial form of Faulhaber's formula is `Polynomial.sum_range_pow_eq_bernoulli_sub`, with the Bernoulli polynomials of `Mathlib.NumberTheory.BernoulliPolynomials`. Section 4 uses the Bernoulli numbers for the values of $\zeta$ at the even positive integers and at the negative integers.

### Exercises

1. (A) Compute $B_6$ from the definition and the values up to $B_5$, and check that $B_6 + \frac12 + \frac13 + \frac17$ is an integer.
2. (A) Use the first form of Faulhaber's formula to compute $\sum_{k < n}k^4$ as a polynomial in $n$.
3. (A) Check the lemma on sums of powers for $p = 5$ and $m = 1, 2, 3, 4$.
4. (B) Show that $\binom{m + 1}{i}/(m + 1) = \binom{m}{i}/(m + 1 - i)$ for $0 \le i \le m$.
5. (B) Show that the polynomial $\frac{1}{p + 1}\sum_{i \le p}\binom{p + 1}{i}B_in^{p+1-i}$ is the only polynomial $F$ of degree at most $p + 1$ with $F(0) = 0$ and $F(n + 1) - F(n) = n^p$ for all $n$.
6. (B) Show that the denominator of $B_{2k}$ is divisible by $6$ for each $k \ge 1$.
7. (C) Show that $2B_{2k} \equiv 1 \pmod 2$ in the sense that $2B_{2k}$ is $2$-integral and odd, for $k \ge 1$.
8. (C) Show that $v_p(B_{2k}) \ge 0$ when $(p - 1) \nmid 2k$, and deduce that the denominator of $B_{2k}$ is exactly the product of the primes $p$ with $(p - 1) \mid 2k$.

### Notes and history

The proof of the theorem of von Staudt and Clausen in this section, and in Mathlib, is a short proof by strong induction from Faulhaber's formula with $n = p$. The Bernoulli numbers also give the values $\zeta(2k)$, which are rational multiples of $\pi^{2k}$, and the values $\zeta(1 - 2k) = -B_{2k}/(2k)$. The prime $691$ in the numerator of $B_{12}$ appears again in the congruences of the Ramanujan function $\tau(n)$.

### Reference

<?reference?>
